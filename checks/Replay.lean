import Lean.CoreM
import Lean.Replay
open Lean

/-! Replay only declarations used by the independent statement. The traversal
rejects partial and unsafe dependencies before handing the table to the kernel. -/
abbrev Table := Std.HashMap Name ConstantInfo

partial def visit (env : Kernel.Environment) (n : Name) : StateT Table IO Unit := do
  if (← get).contains n then return
  let some c := env.find? n | throw <| IO.userError s!"missing {n}"
  if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe {n}"
  modify (·.insert n c)
  if let .axiomInfo ax := c then
    IO.println s!"axiom {n}"
    unless [`propext, `Quot.sound, `Classical.choice].contains ax.name do
      throw <| IO.userError s!"unexpected axiom {n}"
  if let .inductInfo v := c then
    for m in v.all do visit env m
  for m in c.getUsedConstantsAsSet do visit env m

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let t := `audit
  Lean.withImportModules #[{module := `checks.Audit}] {} fun env => do
    let (_, table) ← (visit env.toKernelEnv t).run {}
    unless table.contains `Beal.Quintic.quintic_classification do
      throw <| IO.userError "audit did not use the classification theorem"
    IO.println s!"{table.size} declarations including target"
    (← IO.getStdout).flush
    let e ← (← mkEmptyEnvironment).toKernelEnv.replay table
    let some (.thmInfo th) := e.find? t | throw <| IO.userError s!"target not found"
    unless th.type == table[t]!.type do throw <| IO.userError "type mismatch"
    IO.println s!"Replayed {t} successfully in empty kernel environment"
