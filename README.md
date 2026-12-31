# Pure periods and minimal move sets in subtraction games

[中文](CHINESE.md)

The outcome sequence records wins and losses. The Sprague–Grundy sequence records the full game values. Pure periodicity means repetition starts at heap zero. The two results impose purity on different sequences.

| Study | Result and scope |
| --- | --- |
| [Pure outcomes](#base-results) | 13 is the least pure outcome period that can hide a longer Grundy period. |
| [Pure Grundy sequence](MinimalTables/README.md) | For a purely periodic Grundy sequence in a normal-play one-heap subtraction game, if the shortest representation uses three moves, every inclusion-minimal representation has at most five. The Lean proof of the general bound assumes Manabe’s classification. The sharp examples are formalized independently. |

<details>
<summary>Study notes, verification scope and version history</summary>

## [A sharp five-move bound for inclusion-minimal representations of purely periodic subtraction games with shortest size three](MinimalTables/README.md)

纯周期减法博弈中最短表示恰有三步时，包含极小表示至多五步

In normal-play one-heap subtraction, suppose the full Sprague-Grundy sequence is periodic from heap zero and its shortest move set has size three. Every inclusion-minimal move set giving the same value at every heap has at most five elements, even allowing infinite competitors. The bound is attained for infinitely many distinct least periods. The Lean proof of the general bound assumes the period classification of Manabe (arXiv:2609.05358v3) as an explicit hypothesis. The sharp examples are formalized independently. This addresses Liu’s question (arXiv:2612.40476, p. 4).

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

[Report and source](MinimalTables/README.md) · [Previous snapshot](https://github.com/QingCaiA/pure-subtraction-games/tree/ee22996d4d2c5efa6ed26b24b8861ca049959b54)

</details>

## Base results

**Pure outcome periods in subtraction games**

**Literature update · 24 December 2026.** [Low, Theorem 1.1](https://arxiv.org/abs/2612.36820v1), subsequently proved equality of eventual outcome and Grundy periods for ordinary games with at most three moves, even with a transient. The boundary 13 here concerns the least win/loss period starting at heap zero that can hide a longer Grundy period. The number of moves is a separate parameter.

[中文说明](CHINESE.md) · [Proof and Lean declarations](PROOF.md) · [Origins and priority review](PRIORITY.md) · [Kernel transcript](verification.txt)

**13 is the smallest pure win/loss period that can hide a longer nim-sequence.** For every integer $k\ge 2$, the six moves

$$
\{2,5,6,8,11,13k-6\}
$$

give a win/loss sequence of least period 13 and a Sprague–Grundy (SG) sequence of least period $13k$. Both repeat from heap zero. Six moves and maximum SG value four are simultaneously optimal at this boundary. The [formal statement](PureGame.lean) uses least **eventual** periods even when the constructed sequences are periodic from the start.

## The game and a small example

A move removes an allowed positive number of tokens from one heap, without overshooting. The player with no legal move loses. The SG value $g(n)$ is the smallest nonnegative integer missing from the values reachable in one move. A zero marks a losing position. A *pure period* works from heap zero. An *eventual period* may ignore a finite prefix.

Take $k=2$, so the sixth move is 20. Read the rows in order, then repeat.

~~~text
heap residue     0 1 2 3 4 5 6 7 8 9 10 11 12
SG, first row    0 0 1 1 0 2 1 3 2 2  3  3  2
SG, second row   0 0 1 1 0 4 1 3 2 2  3  3  4
~~~

The losing residues stay at 0, 1 and 4. Column 5 distinguishes the rows. In the general construction its value is 2 exactly in the first row of every group of $k$. See the [complete example](PureGame.lean#L101) and [Other.minimal](PureGame/Other.lean).

## What is classified

* **Rigidity.** For any positive move set, even infinite, every pure outcome period $d\le12$ is a pure SG period. At 13 there is an [if-and-only-if test on the moves](PureGame/Rigidity.lean) for the outcome to repeat every 13 heaps while the SG values fail to do so from zero.
* **Two possible losing sets.** If this failure occurs, the losing residues modulo 13 are exactly $\{0,1,4\}$ or $\{0,1,7\}$. With either entire losing set fixed, all positive multiples of 13 and only those multiples occur as least SG periods of finite games. Every one can be realized with both sequences pure. See [spectra](PureGame.lean) and the [two-parameter construction](PureGame/Paired.lean).
* **Optimality.** If the outcome repeats from zero every 13 heaps and 13 fails even as an eventual SG period, there must be at least six moves. If it fails as a pure SG period, at least one of $g(8),g(18)$ is at least four. [The different hypotheses matter](PureGame/Optimal.lean). A [five-move example](PureGame.lean#L118) has a transient and then repeats every 13 heaps.
* **Encoding.** A [uniform construction](PureGame/Simulation.lean) takes a nonempty source move set $T$ with minimum $m$ to
  $\{2,3,5,8,10\}\cup\{13t-4:t\in T\}$.
  Its losing residues are always $\{0,1,7\}$. The lifted SG value at $13(i+m)+6$ equals 4 exactly when $i$ loses in the source. For finite $T$, the entire set of eventual periods of the source outcomes is multiplied by 13. For arbitrary $T$, pure SG periodicity of the lift is equivalent to every source move being congruent to $m$ modulo $2m$. An explicit infinite example has SG values at most six and no eventual SG period.

## Scope

[Guy and Nowakowski, A1, p. 466](https://library.slmath.org/books/Book56/files/61guy.pdf#page=4) asked which subtraction sets give pure nim-sequences. [Althöfer and Bültermann, 1993, p. 12 (ix)](https://www.math.uni-bielefeld.de/sfb343/preprints/pre93003.ps.gz) asked for extremal period gaps under a different terminal convention. This note settles a boundary case and gives a family-wide criterion under the non-overshooting rule. We leave the general classification unresolved. The sharper questions about fixed pure profiles are refinements studied here. The [priority review](PRIORITY.md) explains which earlier work already obtains unbounded ratios and aperiodic SG sequences.

AI-assisted research note prepared with OpenAI Codex, 12 December 2026. The proofs were checked by Lean. The interpretation and literature review have not been peer reviewed. No worldwide or first-formalization priority is claimed.

## Reproduce

Install Lean 4.36.0 including its bundled `leanchecker` and use Node.js 20 or later. Only the Lean distribution and Node standard library are used.

~~~sh
git clone https://github.com/QingCaiA/pure-subtraction-games.git
cd pure-subtraction-games
node verify.mjs
~~~

The [verifier](verify.mjs) copies only sources to a fresh directory, builds 14 modules with warnings as errors, checks the statement and axiom reports for all 107 public theorems, and runs `leanchecker --fresh -v PureGame`. See [verification.txt](verification.txt) for actual versions, hashes, commands, types, dependencies and return codes. Use `--record` to replace that log after a successful run. Build directories are ignored by Git.
