import Lean

/-! Inspect every model theorem's transitive axioms from private module data. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `NeuraleseVerify }] {} (level := .private)
  let names := env.constants.toList.filterMap fun (name, info) =>
    if (`Neuralese).isPrefixOf name && info.isTheorem &&
        let short := name.toString.splitOn "."
        ((short.length == 3 && short.head? != some "Basic") && !(short.any (·.startsWith "_"))) then some name else none
  let names := names.toArray.qsort Name.lt
  for name in names do
    let action : CoreM CollectedAxioms := collectAxiomsCore name
    let (collected, _) ← Core.CoreM.toIO action
      { fileName := "AuditMain", fileMap := default }
      { env }
    unless collected.unresolved.isEmpty do
      throw <| IO.userError s!"unresolved declarations for {name}: {collected.unresolved}"
    IO.println <| (Json.mkObj [
      ("name", toJson name.toString),
      ("axioms", toJson (collected.axioms.map Name.toString))
    ]).compress
