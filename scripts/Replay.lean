import Lean.Replay

open Lean

private def localModule (n : Name) : Bool :=
  [`Intersective, `Squares, `ExternalPNT, `Extended].any fun root => root.isPrefixOf n

/-- Replay each library module in import order, starting with external dependencies only. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `Intersective}] {}
  let mut imports : Array Import := #[]
  let mut seen : NameSet := {}
  for name in project.header.moduleNames, data in project.header.moduleData do
    if localModule name then
      for dep in data.imports do
        if !localModule dep.module && !seen.contains dep.module then
          seen := seen.insert dep.module
          imports := imports.push {module := dep.module}
  let externalEnv ← importModules imports {}
  for name in externalEnv.header.moduleNames do
    if localModule name then throw <| IO.userError s!"Unexpected local module {name}"
  let mut kernel := externalEnv.toKernelEnv
  let mut checked : NameSet := {}
  for name in project.header.moduleNames, data in project.header.moduleData do
    if localModule name then
      for dep in data.imports do
        if localModule dep.module && !checked.contains dep.module then
          throw <| IO.userError s!"Unchecked import {dep.module} in {name}"
      let mut constants := {}
      for c in data.constants do
        constants := constants.insert c.name c
      kernel ← kernel.replay constants
      checked := checked.insert name
      IO.println s!"replaying {name}"
  unless checked.contains `Intersective do throw <| IO.userError "Missing root module"
