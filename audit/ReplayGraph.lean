/-
Supplementary verification tool for the non-module build.
Uses the same Lean.Replay interface as the Lean 4.32 leanchecker.
The proof itself imports neither this program nor Lean.Replay.
-/
import Lean.CoreM
import Lean.Replay
open Lean

unsafe def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected the path to the module list"
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile path).splitOn "\n").filter (· != "")
  unless names.length == 330 do throw <| IO.userError "unexpected project dependency count"
  let mut imports : Array Import := #[]
  let mut modules : Array (Name × ModuleData) := #[]
  for line in names ++ ["Audit"] do
    let nm := (line.replace "/" ".").toName
    let file ← findOLean nm
    if (← (OLeanLevel.server.adjustFileName file).pathExists) ||
        (← (OLeanLevel.private.adjustFileName file).pathExists) then
      throw <| IO.userError s!"expected a single non-module object file for {nm}"
    let parts ← readModuleDataParts #[file]
    unless parts.size == 1 do throw <| IO.userError s!"unexpected object file for {nm}"
    let some (data,_) := parts[0]? | throw <| IO.userError "empty module"
    for dep in data.imports do
      unless modules.any (·.1 == dep.module) do
        unless (`Mathlib).isPrefixOf dep.module || dep.module == `Init do
          throw <| IO.userError s!"missing dependency {dep.module} for {nm}"
        unless imports.any (·.module == dep.module) do imports := imports.push dep
    modules := modules.push (nm, data)
  IO.println s!"Loading {imports.size} external imports for {modules.size} modules"
  let (_, state) ← importModulesCore imports |>.run
  let mut env ← finalizeImport state imports {} 0 false false (isModule := true)
  let mut count := 0
  let mut skipped := 0
  for (nm, data) in modules do
    let mut decls := {}
    for name in data.constNames, ci in data.constants do
      if name == `sorryAx || ci.getUsedConstantsAsSet.contains `sorryAx then throw <| IO.userError "unexpected sorryAx declaration"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom declaration {name} in {nm}"
      decls := decls.insert name ci
    env ← env.replay decls
    for name in data.constNames, ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        IO.println s!"Skipped {nm} {name}, unsafe={ci.isUnsafe}, partial={ci.isPartial}"
        continue
      unless (env.toKernelEnv.find? name).isSome do
        throw <| IO.userError s!"declaration absent after replay {name} in {nm}"
    count := count + data.constNames.size
    IO.println s!"Replayed {nm} ({data.constNames.size})"
  IO.println s!"Completed {modules.size} modules, {count} declaration entries, skipped {skipped} unsafe or partial"
  env.freeRegions
