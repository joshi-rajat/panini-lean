import Panini
import Lean

/-!
Walk the kernel dependency graph of every theorem from the imported
Panini modules, including private and generated theorems. Abort if the
proofs rely on anything beyond Lean's three usual foundational axioms.
-/

open Lean

/-- Record the dependency graph inside this project. Restricting the graph
to local declarations keeps paths through shared library internals out of
the report. This independent check never replaces the full axiom walk. -/
private def projectEdges (env : Environment) (path : String) : IO Unit := do
  let mut localNames : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Panini).isPrefixOf mod then
      for ci in data.constants do
        localNames := localNames.insert ci.name
  let file ← IO.FS.Handle.mk path .write
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Panini).isPrefixOf mod then
      for ci in data.constants do
        let mut fields := #[toString mod, toString ci.name]
        for n in ci.getUsedConstantsAsSet do
          if localNames.contains n && n != ci.name then
            fields := fields.push (toString n)
        file.putStrLn (String.intercalate "\t" fields.toList)

run_cmd do
  let env ← getEnv
  let report ← IO.getEnv "PANINI_THEOREM_LOG"
  let mut rows : Array String := #[]
  let mut rules : Array String := #[]
  let mut seeds : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Panini).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        -- Compiler-generated printer specializations can be opaque. Audit
        -- logical dependencies by following every theorem to its leaves.
        if ci.isTheorem then
          seeds := seeds.push ci.name
          if report.isSome then rows := rows.push s!"{mod}\t{ci.name}"
          -- Read the actual closed statement. A heading or an auxiliary
          -- theorem with an extra premise is insufficient.
          let ty := ci.type.consumeMData
          if ty.isAppOfArity ``Panini.RuleExact 4 then
            let #[_,ref,_,_] := ty.getAppArgs | throwError "Malformed rule type {ci.name}"
            let .lit (.strVal id) := ref.consumeMData
              | throwError "Need a literal reference in {ci.name}"
            rules := rules.push s!"{mod}\t{ci.name}\t{id}"
  if seeds.isEmpty then throwError "No Panini theorems found"
  let (_, deps) := ((seeds.forM CollectAxioms.collect).run env).run {}
  for ax in deps.axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "Unapproved proof dependency {ax}"
  if let some path := report then
    IO.FS.writeFile path (String.intercalate "\n" rows.toList ++ "\n")
  if let some path ← IO.getEnv "PANINI_EXACT" then
    IO.FS.writeFile path (String.join (rules.toList.map (· ++ "\n")))
  if let some path ← IO.getEnv "PANINI_DEPENDENCIES" then
    projectEdges env path
  if let some path ← IO.getEnv "PANINI_MODULES" then
    let names := env.header.moduleNames.toList.filter ((`Panini).isPrefixOf ·)
    IO.FS.writeFile path (String.intercalate "\n" (names.map toString) ++ "\n")
  logInfo m!"Checked {modules} Panini modules. Theorem dependencies use {deps.axioms}."

#print axioms Panini.forcing_triple_minimal
#print axioms Panini.shortest_layout
#print axioms Panini.reverse_minimum
#print axioms Panini.endpoint_minimum
#print axioms Panini.another_optimum
#print axioms Panini.Conflict.mantra_priority_iff
#print axioms Panini.Conflict.policies_indistinguishable
#print axioms Panini.Conflict.Transfer.two_forms
#print axioms Panini.Conflict.Transfer.new_evidence
#print axioms Panini.Conflict.Transfer.Live.stable
#print axioms Panini.Conflict.Transfer.Trace.path_iff
#print axioms Panini.Conflict.Transfer.Trace.two_readings
#print axioms Panini.GradeResolution.exists_iff
#print axioms Panini.GradeResolution.grade_correct
#print axioms Panini.Catalog.catalog_exact
#print axioms Panini.Catalog.batch_partition
#print axioms Panini.Catalog.batches_flatten
#print axioms Panini.Inheritance.certified
#print axioms Panini.Inheritance.longest_iff
#print axioms Panini.Inheritance.exact_maximum
#print axioms Panini.Tradeoff.eleven_represents
#print axioms Panini.Frontier.total_eq_iff
#print axioms Panini.Frontier.thirteen_minimum
#print axioms Panini.PriorityStudy.minimum_tests
#print axioms Panini.Fruit.phale_iff
#print axioms Panini.Fruit.explanation_matches
#print axioms Panini.FruitAgreement.agreement_iff
#print axioms Panini.GradeAgreement.checked_dual_agreement
#print axioms Panini.PriorityAgreement.register_needed
#print axioms Panini.Integration.Engine.mem_runs
#print axioms Panini.Integration.Execution.sound_complete
#print axioms Panini.Integration.Direct.mem_reconstruct_iff
#print axioms Panini.Words.history_eq
#print axioms Panini.Words.certificate_iff
#print axioms Panini.Words.inverse
#print axioms Panini.Record.final_answer
#print axioms Panini.Record.grounded
#print axioms Panini.Concordance.difference
#print axioms Panini.Concordance.analyzers
#print axioms Panini.Nominal.recover
#print axioms Panini.Nominal.table_inverse
#print axioms Panini.Clause.utter_exact
#print axioms Panini.Clause.size_and_unique
#print axioms Panini.Clause.inverse
#print axioms Panini.Rounds.twelve_iff
#print axioms Panini.Rounds.width_iff
#print axioms Panini.Rounds.two_hundred
#print axioms Panini.ReadingList.least
#print axioms Panini.ReadingList.reference_iff
#print axioms Panini.Orientation.dichotomy
#print axioms Panini.ElevenOrder.dichotomy
#print axioms Panini.TwelveMinimum.exact_minimum
#print axioms Panini.TwelveMinimum.eleven
#print axioms Panini.ElevenMinimum.exact_minimum
#print axioms Panini.Design.efficient_iff
#print axioms Panini.Design.global_minimum
#print axioms Panini.Design.locate_iff
#print axioms Panini.Design.indispensable
#print axioms Panini.Readback.expanded_budget
#print axioms Panini.Readback.identifies_iff
#print axioms Panini.Confluence.criterion
#print axioms Panini.Forks.nine
#print axioms Panini.Forks.determined
#print axioms Panini.Forks.only_fit
#print axioms Panini.Reduction.minimum
#print axioms Panini.Reduction.preserves
#print axioms Panini.Pac.sizes
#print axioms Panini.Pac.number_iff
#print axioms Panini.Pac.sentence
#print axioms Panini.Bhavanti.sound
#print axioms Panini.Bhavanti.predictions
#print axioms Panini.Bhavanti.robust_iff
#print axioms Panini.Bhavanti.separation
#print axioms Panini.Aja.decisions
#print axioms Panini.Aja.panel
#print axioms Panini.Aja.recovery
#print axioms Panini.Aja.ambiguity
#print axioms Panini.Experiments.sufficient
#print axioms Panini.Experiments.identifies_iff
#print axioms Panini.Experiments.minimum
#print axioms Panini.Experiments.sizes
#print axioms Panini.Experiments.fit_iff
#print axioms Panini.Experiments.six
#print axioms Panini.Nagari.read_write
#print axioms Panini.Nagari.parse_iff
#print axioms Panini.Nagari.uniquely_parsed
#print axioms Panini.Nagari.ambiguity
#print axioms Panini.Nagari.readback
#print axioms Panini.Script.lossless
#print axioms Panini.Script.correct
#print axioms Panini.Script.reconstruct
#print axioms Panini.Script.two_spellings
#print axioms Panini.Identification.exactly
#print axioms Panini.Identification.identifies
#print axioms Panini.Identification.numbered
#print axioms Panini.Identification.eleven
#print axioms Panini.Identification.minimum
#print axioms Panini.Starts.lower
#print axioms Panini.Starts.distinct
#print axioms Panini.Starts.fits_iff
#print axioms Panini.Starts.feasible
#print axioms Panini.Starts.two_changes
#print axioms Panini.Starts.optimal
#print axioms Panini.Starts.round_trip
#print axioms Panini.Starts.spelling_unique
#print axioms Panini.Starts.rigid
#print axioms Panini.Forced.aligned
#print axioms Panini.Forced.flanks
#print axioms Panini.Forced.forced_counts
#print axioms Panini.Forced.exact_counts
#print axioms Panini.GradeNames.agreement
#print axioms Panini.GradeNames.scope_iff
#print axioms Panini.GradeNames.sizes
#print axioms Panini.GradeNames.trace_iff
#print axioms Panini.GradeNames.exclusive
#print axioms Panini.GradeNames.controls
#print axioms Panini.Forced.shared
#print axioms Panini.Forced.last_differs
#print axioms Panini.Forced.four_minimum
#print axioms Panini.Recital.distinct
#print axioms Panini.Recital.lower
#print axioms Panini.Recital.fits_iff
#print axioms Panini.Recital.affected_spec
#print axioms Panini.Recital.must_change
#print axioms Panini.Recital.order_minimum
#print axioms Panini.Recital.assignment_iff
#print axioms Panini.Recital.detects
#print axioms Panini.ReadingContrast.disagreement_iff
#print axioms Panini.CertificateIndex.Block.lookup_exact
#print axioms Panini.TextLookup.text_bound
#print axioms Panini.TextLookup.text_optimal
#print axioms Panini.TextLookup.retrieval
