import Lean
import Lean.Replay

/- Audit program only. It is run in a separate process and is never imported by
   the mathematical entry point. Adapted from the local prior replay utility. -/
open Lean

def requireIO (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

abbrev Table := Std.HashMap Name ConstantInfo
abbrev Reach := Std.HashMap Name (Array Name)

def allow : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Build the entire used-constant graph directly from types and bodies, including
   proof terms. Then propagate each axiom back to exactly the reachable roots.
   The visited set per axiom also handles cycles in inductive declarations. -/
def directAxioms (env : Kernel.Environment) (project : Table) : IO Reach := do
  let mut users : Reach := {}
  let mut done : NameSet := {}
  let mut todo := project.keys
  let mut roots : List Name := []
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if done.contains c then continue
    done := done.insert c
    let some ci := env.find? c | throw <| IO.userError s!"unknown dependency {c}"
    if let .axiomInfo _ := ci then
      requireIO (allow.contains c) s!"forbidden dependency {c}"
      roots := c :: roots
    for n in ci.getUsedConstantsAsSet do
      users := users.insert n ((users.getD n #[]).push c)
      if !done.contains n then todo := n :: todo
  let mut reach : Reach := {}
  for a in roots do
    let mut seen : NameSet := {}
    let mut work := [a]
    while !work.isEmpty do
      let c := work.head!
      work := work.tail!
      if seen.contains c then continue
      seen := seen.insert c
      if project.contains c then
        reach := reach.insert c ((reach.getD c #[]).push a)
      for u in users.getD c #[] do
        if !seen.contains u then work := u :: work
  IO.println s!"GRAPH nodes={done.size} axioms={roots.toArray.qsort Name.lt}"
  return reach

/- A duplicate gets its own base plus the transitive project dependencies of
   that occurrence. The target body comes from this module's physical slot. -/
def verifyCopy (base : Kernel.Environment) (project : Table)
    (ci : ConstantInfo) : IO Nat := do
  let mut localMap : Table := {}
  let mut pending := [ci.name]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if localMap.contains n || (base.find? n).isSome then continue
    let some stored := project[n]? | throw <| IO.userError s!"dependency absent {n}"
    let x := if n == ci.name then ci else stored
    localMap := localMap.insert n x
    for a in x.getUsedConstantsAsSet do pending := a :: pending
    if let .inductInfo info := x then
      for a in info.all do pending := a :: pending
  requireIO (localMap.contains ci.name) s!"missing duplicate {ci.name}"
  let checked ← base.replay localMap
  for (n,x) in localMap do
    requireIO (checked.find? n == some x) s!"copy mismatch {n}"
  return localMap.size

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo v => if v.safety == .partial then "generated-rec" else "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

/- The compiler creates additional singleton partial definitions ending in
   _unsafe_rec for ordinary terminating recursive definitions. The bundled
   replay ignores them. First check *all* logical constants in an environment
   from which these companions are absent. Then send each companion separately
   as its original mutualDefnDecl, the form used by Lean for partial recursion.
   Neither stage runs any companion as executable code. -/
def replayAll (kb : Kernel.Environment) (project : Table) : IO Kernel.Environment := do
  let logical := project.filter fun _ c => !c.isPartial
  let mut checked ← kb.replay logical
  for (n,c) in logical do
    requireIO (checked.find? n == some c) s!"logical mismatch {n}"
  for (n,c) in project do
    if !c.isPartial then continue
    let .defnInfo v := c | throw (IO.userError s!"bad generated slot {n}")
    let .str parent "_unsafe_rec" := n | throw (IO.userError s!"unexpected partial {n}")
    let some (.defnInfo orig) := logical[parent]? | throw (IO.userError s!"no parent {n}")
    requireIO (v.all == [n] && v.type == orig.type && v.levelParams == orig.levelParams)
      s!"unexpected companion type or block {n}"
    requireIO ((checked.find? n).isNone) s!"companion already present {n}"
    match checked.addDeclCore 0 0 (.mutualDefnDecl [v]) (cancelTk? := none) with
    | .ok next => checked := next
    | .error ex => throw <| .userError <| (← ex.toMessageData {} |>.toString)
    requireIO (checked.find? n == some c) s!"companion mismatch {n}"
    IO.println s!"COMPANION\t{n}\t{parent}"
  return checked

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some entry := args.head? | throw <| IO.userError "missing entry"
  let mods := args.tail!.map String.toName
  requireIO (mods.contains entry.toName && mods.eraseDups.length == mods.length)
    "entry omitted or duplicate module"
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let source ← importModules #[{module := entry.toName}] {} 0
  let kb := base.toKernelEnv
  let ks := source.toKernelEnv
  let mut project : Table := {}
  let mut records : Array (Name × ConstantInfo × Bool) := #[]
  let mut seen : NameSet := {}
  requireIO (source.header.moduleNames.size == source.header.moduleData.size) "module table"
  for name in source.header.moduleNames, data in source.header.moduleData do
    if base.header.moduleNames.contains name then continue
    requireIO (mods.contains name && !seen.contains name) s!"unexpected module {name}"
    seen := seen.insert name
    requireIO (data.constNames.size == data.constants.size) s!"table length {name}"
    IO.println s!"MODULE\t{name}\t{data.constants.size}"
    let mut localSeen : NameSet := {}
    for n in data.constNames, ci in data.constants do
      requireIO (n == ci.name && !localSeen.contains n) s!"invalid or repeated local slot {n}"
      localSeen := localSeen.insert n
      requireIO (!ci.isUnsafe) s!"unsafe declaration {n}"
      requireIO (kind ci != "axiom" && kind ci != "quotient") s!"project primitive {n}"
      requireIO ((kb.find? n).isNone) s!"shadowing {n}"
      requireIO (ks.find? n == some ci) s!"module data mismatch {n}"
      let dup := project.contains n
      if dup then
        requireIO (!ci.isPartial) s!"duplicate partial {n}"
        requireIO (project[n]? == some ci) s!"inconsistent copies {n}"
        requireIO (ci.value? (allowOpaque := true) == (project[n]!).value? (allowOpaque := true))
          s!"different proof bodies {n}"
      else
        project := project.insert n ci
      records := records.push (name,ci,dup)
  requireIO (seen.size == mods.length && !project.isEmpty) "module count mismatch"
  let mut delta := 0
  for (n,c) in source.constants do
    if (kb.find? n).isNone then
      requireIO (project[n]? == some c) s!"unlisted {n}"
      delta := delta + 1
  requireIO (delta == project.size) s!"delta mismatch {delta} {project.size}"
  IO.println s!"DELTA\t{delta}"
  let checked ← replayAll kb project
  for (n,ci) in project do
    requireIO (checked.find? n == some ci) s!"post-replay mismatch {n}"
  let direct ← directAxioms checked project
  let mut copies := 0
  for (m,ci,dup) in records do
    let n := ci.name
    let k ← if dup then verifyCopy kb project ci else pure 0
    if dup then copies := copies + 1
    -- The same collector as #print axioms, with the exact private Name.
    let ax ← Core.CoreM.toIO' (collectAxioms n)
      {fileName := "<replay>", fileMap := default} {env := source}
    let ax := ax.qsort Name.lt
    requireIO ((direct.getD n #[]).qsort Name.lt == ax) s!"axiom disagreement {m} {n}"
    IO.println s!"AX\t{m}\t{n}\t{kind ci}\t{ax}"
    if dup then
      IO.println s!"RECHECK\t{m}\t{n}\t{k}"
    else
      IO.println s!"REPLAY\t{m}\t{n}"
  requireIO (project.size + copies == records.size) "replay count mismatch"
  IO.println s!"PASS modules={seen.size} entries={records.size} unique={project.size} copies={copies}"
