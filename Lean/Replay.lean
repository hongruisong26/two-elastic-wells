import Lean.Replay
import Lean.Environment
import Lean.Util.Path

open Lean

/- Replay the project declarations in a fresh kernel environment that
imports just the external dependencies, including the two library adapters.
This is a second pass through Lean's own kernel. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let lines := (← IO.FS.readFile "ElasticAudit.lean").splitOn "\n"
  let names := lines.filterMap fun line =>
    if line.startsWith "import Elastic" then
      some ((line.drop 7).toString.trimAscii.toString.toName)
    else none
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut repeats := 0
  let mut deps : NameSet := {}
  for name in names do
    let mf ← findOLean name
    let parts ← readModuleDataParts #[mf]
    let some (md, _) := parts[0]? | throw <| IO.userError s!"Empty module {name}"
    for dep in md.imports do
      unless names.contains dep.module do deps := deps.insert dep.module
    for ci in md.constants do
      if let some old := decls[ci.name]? then
        unless old.type == ci.type do throw <| IO.userError s!"Inconsistent duplicate {ci.name}"
        IO.println s!"Repeated declaration with equal type: {ci.name}"
        repeats := repeats + 1
        continue
      decls := decls.insert ci.name ci
  let mods := deps.toList.toArray.map fun n => ({module := n} : Import)
  IO.println s!"Modules: {names.length}, repeated names with equal types: {repeats}, external root imports: {mods.size}."
  let safe := decls.toList.filter fun (_,ci) => !ci.isUnsafe && !ci.isPartial
  IO.println s!"Declarations: {decls.size}, eligible for kernel replay: {safe.length}."
  unless safe.length == decls.size do throw <| IO.userError "Some declarations would be skipped"
  let targets := [`Elastic.Verified.full,`Elastic.Verified.lem4_prop5,
    `Elastic.Verified.strict_example,`Elastic.QSingle.full, `Elastic.QSingle.ball_full,
    `Elastic.QSingle.ball_rotation, `Elastic.QSingle.ball_displacement]
  let env ← importModules mods {}
  do
    for n in targets do
      if env.contains n then throw <| IO.userError s!"Target already imported: {n}"
    let checked ← env.toKernelEnv.replay decls
    for n in targets do
      if (checked.find? n).isNone then throw <| IO.userError s!"Missing target: {n}"
      IO.println s!"Replayed {n}"
    IO.println "PASS: project replay in the Lean kernel."
