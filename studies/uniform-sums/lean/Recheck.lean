import Lean

open Lean

/-- Load the dependencies, then run Lean's kernel on the compiled declarations
of the proof without importing the proof module into that environment. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the path to UniformSums.olean")
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData path
  let env ← importModules data.imports {}
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"Cannot replay {c.name}")
    if let .axiomInfo _ := c then throw (IO.userError s!"Unexpected axiom {c.name}")
    if env.contains c.name || fresh.contains c.name then
      throw (IO.userError s!"Duplicate declaration {c.name}")
    fresh := fresh.insert c.name c
  let checked ← env.replay fresh
  for n in [`Packing.threshold_bound, `Packing.density_two, `Packing.density_two_iff] do
    unless fresh.contains n && checked.contains n do
      throw (IO.userError s!"Missing theorem {n}")
  IO.println s!"Kernel replay succeeded for {fresh.size} declarations in UniformSums."
