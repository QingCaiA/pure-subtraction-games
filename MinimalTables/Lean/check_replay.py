"""Cross-check the independent Lean 4.36.0 replay in the current clean build.

Argument 1 is the actual top module. The remaining arguments enumerate exactly
the mathematical modules in its import closure (including that top module).
The caller runs the original source checks, public #check/#print axioms and
official leanchecker independently. No mathematical source is modified here.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from collections import Counter

ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def named(mod):
    """The projects use named namespace/end pairs and one-line headers."""
    path = Path(*mod.split(".")).with_suffix(".lean")
    stack = []
    depth = 0
    for raw in path.read_text(encoding="utf-8-sig").splitlines():
        line = ""
        for part in re.split(r"(/-|-/|--)", raw):
            if part == "/-":
                depth += 1
            elif part == "-/" and depth:
                depth -= 1
            elif part == "--" and not depth:
                break
            elif not depth:
                line += part
        ns = re.match(r"^\s*namespace\s+(\S+)", line)
        end = re.match(r"^\s*end\s+(\S+)", line)
        if ns:
            stack.append(ns[1])
        if end:
            require(stack and stack.pop() == end[1], f"unbalanced namespace {path} {line}")
        t = re.match(r"^\s*(?:@\[[^\]]+\]\s*)?(private\s+)?(?:theorem|lemma)\s+(\S+)", line)
        if t:
            yield mod, bool(t[1]), ".".join([*stack, t[2]])
    require(not stack and not depth, f"unclosed namespace or comment in {path}")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    entry, *mods = sys.argv[1:]
    require(entry in mods and len(set(mods)) == len(mods), "bad module list")
    for m in mods:
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", m), m)
    expected = [t for m in mods for t in named(m)]
    require(expected and len(expected) == len(set(expected)), "source theorem list")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(Path.cwd()),
               LEAN_SRC_PATH=str(Path.cwd()))
    cmd = ["lean", "-j1", "-DwarningAsError=true", "--run", "Replay.lean", entry, *mods]
    print("$", *cmd, flush=True)
    p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       encoding="utf-8")
    print(p.stdout, end="", flush=True)
    if p.stderr:
        print(p.stderr,file=sys.stderr)
        raise RuntimeError("stderr from Lean replay")
    print("internal stderr_bytes=0",flush=True)
    print("replay exit", p.returncode, flush=True)
    require(p.returncode == 0, "Lean replay failed")
    sizes, axioms, seen, primaries, copies, union = {}, {}, set(), {}, {}, set()
    companions = {}
    delta, summary, graph = None, None, None
    for line in p.stdout.splitlines():
        tag, *items = line.split("\t")
        if tag == "MODULE":
            m, k = items
            require(m in mods and m not in sizes, line)
            sizes[m] = int(k)
        elif tag == "AX":
            m, n, kind, text = items
            require(m in sizes and (m, n) not in axioms, line)
            require(text.startswith("#[") and text.endswith("]"), line)
            deps = [d.strip() for d in text[2:-1].split(",") if d.strip()]
            require(set(deps) <= ALLOW and len(deps) == len(set(deps)), line)
            require(kind in {"theorem", "definition", "generated-rec", "inductive", "constructor",
                             "recursor", "opaque"}, line)
            union.update(deps)
            axioms[m, n] = kind, ",".join(sorted(deps))
            seen.add(n)
        elif tag == "REPLAY":
            m, n = items
            require((m, n) in axioms and n not in primaries, line)
            primaries[n] = m
        elif tag == "RECHECK":
            m, n, k = items
            require((m, n) in axioms and n in primaries and primaries[n] != m, line)
            require((m, n) not in copies and int(k) > 0, line)
            require(axioms[m, n] == axioms[primaries[n], n], line)
            copies[m, n] = int(k)
        elif tag == "COMPANION":
            n, parent = items
            require(n not in companions and n == parent + "._unsafe_rec", line)
            companions[n] = parent
        elif tag == "DELTA":
            require(len(items) == 1 and delta is None, line)
            delta = int(items[0])
        elif tag.startswith("GRAPH "):
            require(graph is None, line)
            graph = re.fullmatch(r"GRAPH nodes=(\d+) axioms=#\[([^\]]*)\]", line)
            require(graph, line)
        elif tag.startswith("PASS "):
            require(summary is None, line)
            summary = line
        elif line.strip():
            raise RuntimeError(f"unexpected diagnostic: {line}")
    require(set(sizes) == set(mods), "module coverage")
    require(Counter(m for m, n in axioms) == Counter(sizes), "physical slots per module")
    require(graph and int(graph[1]) >= len(seen) and
            {d.strip() for d in graph[2].split(",") if d.strip()} == union, "graph audit")
    require(set(primaries) == seen and len(seen) == delta, "kernel delta coverage")
    require(set(companions) == {n for (m, n), (k, _) in axioms.items() if k == "generated-rec"},
            "generated recursion coverage")
    for n, parent in companions.items():
        require(axioms[primaries[n], parent][0] == "definition", f"missing parent {parent}")
    require({(m, n) for n, m in primaries.items()} | set(copies) == set(axioms),
            "physical replay coverage")
    require(summary == f"PASS modules={len(mods)} entries={len(axioms)} "
                       f"unique={delta} copies={len(copies)}", "replay totals")
    source = {}
    for m, private, n in expected:
        ident = (r"_private\." + re.escape(m) + r"\.\d+\." if private else "") + re.escape(n)
        hits = [(mod, k) for (mod, k), (kind, _) in axioms.items()
                if kind == "theorem" and mod == m and re.fullmatch(ident, k)]
        require(len(hits) == 1 and hits[0] not in source, f"named theorem {m} {n}: {hits}")
        src = "private" if private else "public"
        key = hits[0]
        source[key] = src
        print(f"SOURCE\t{src}\t{m}\t{key[1]}\t[{axioms[key][1]}]")
    out = ["module\tname\tkind\taxioms\tsourceTheorem\treplay\n"]
    for key, (kind, deps) in sorted(axioms.items()):
        tag = "copy" if key in copies else "primary"
        out.append("\t".join([*key, kind, deps, source.get(key, ""), tag]) + "\n")
    inv = "".join(out).encode("utf-8")
    path = Path("inventory.tsv")
    if path.exists():
        require(path.read_bytes() == inv, "inventory drift")
    else:
        path.write_bytes(inv)
    print("inventory.tsv sha256", hashlib.sha256(inv).hexdigest())
    private = sum(p for m, p, n in expected)
    print(f"REPLAY PASS modules={len(mods)} entries={len(axioms)} unique={delta} "
          f"copies={len(copies)} public={len(expected)-private} private={private} "
          f"theorem_slots={sum(k == 'theorem' for k, d in axioms.values())} "
          f"generated_rec={len(companions)} "
          f"axioms={','.join(sorted(union))}")


if __name__ == "__main__":
    main()
