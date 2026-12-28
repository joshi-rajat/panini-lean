import Panini
import Lean

/-!
Walk the kernel dependency graph of every theorem from the imported
Panini modules, including private and generated theorems. Abort if the
proofs rely on anything beyond Lean's three usual foundational axioms.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut seeds : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Panini).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        -- Compiler-generated printer specializations can be opaque. Audit
        -- logical dependencies by following every theorem to its leaves.
        if ci.isTheorem then seeds := seeds.push ci.name
  if seeds.isEmpty then throwError "No Panini theorems found"
  let (_, deps) := ((seeds.forM CollectAxioms.collect).run env).run {}
  for ax in deps.axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "Unapproved proof dependency {ax}"
  logInfo m!"Checked {modules} Panini modules. Theorem dependencies use {deps.axioms}."

#print axioms Panini.forcing_triple_minimal
#print axioms Panini.shortest_layout
#print axioms Panini.reverse_minimum
#print axioms Panini.endpoint_minimum
#print axioms Panini.another_optimum
#print axioms Panini.Conflict.mantra_priority_iff
#print axioms Panini.Conflict.policies_indistinguishable
