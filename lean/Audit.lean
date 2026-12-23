import Proof

/- Audit every declaration in every project module. This includes
   generated auxiliaries and declarations whose names are private.
   Restrict by defining module, not by namespace. -/
open Lean in
run_elab do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut nmods : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut used : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless m == `PersistentTrace || (`Proof).isPrefixOf m do continue
    nmods := nmods + 1
    for c in env.header.moduleData[i]!.constants do
      decls := decls + 1
      if c.isTheorem then thms := thms + 1
      if c.isAxiom then throwError "Input module {m} adds the axiom {c.name}"
      for a in ← Lean.collectAxioms c.name do
        unless allowed.contains a do
          throwError "Unexpected axiom {a} used by {c.name} in {m}"
        unless used.contains a do used := used.push a
  if nmods == 0 || thms == 0 then throwError "No project theorems found"
  logInfo m!"Checked {nmods} project modules, {decls} declarations, {thms} theorem declarations (including generated auxiliaries)."
  logInfo m!"Transitive axiom dependencies across all project declarations: {(used.qsort Name.lt).toList}"

#print axioms PersistentTrace.kappa_unique
#print axioms PersistentTrace.dimension
#print axioms PersistentTrace.trace_zero
#print axioms PersistentTrace.residue
#print axioms PersistentTrace.Counting.comparison
#print axioms PersistentTrace.Counting.Jordan.diagram
#print axioms PersistentTrace.Counting.Jordan.sharp
#print axioms PersistentTrace.boundary_range
#print axioms PersistentTrace.Presentation.bridge
#print axioms PersistentTrace.Presentation.quotient_dimension
#print axioms PersistentTrace.Radius.transport
#print axioms PersistentTrace.Radius.intrinsic
#print axioms PersistentTrace.eight_persistence
#print axioms PersistentTrace.Family.unbounded
#print axioms PersistentTrace.Logic.stable
#print axioms PersistentTrace.Logic.Formula.preserve
#print axioms PersistentTrace.Logic.polynomial_separation
#print axioms PersistentTrace.Fourier.degree_lower_bound
#print axioms PersistentTrace.Fourier.classTwo_family
#print axioms PersistentTrace.Fourier.joint_unbounded
#print axioms PersistentTrace.Native.tables_exact
#print axioms PersistentTrace.Native.graphs_exact
#print axioms PersistentTrace.Native.table_solutions
#print axioms PersistentTrace.Native.graph_solutions
#print axioms PersistentTrace.Native.Exact.pc
#print axioms PersistentTrace.Native.script_refutes
#print axioms PersistentTrace.Native.matching
#print axioms PersistentTrace.Fourier.PC.compress
#print axioms PersistentTrace.Fourier.PC.toSOS
#print axioms PersistentTrace.Moments.duality
#print axioms PersistentTrace.Moments.geometric_separation
#print axioms PersistentTrace.Moments.real_upper
#print axioms PersistentTrace.Differences.native_pc
#print axioms PersistentTrace.Differences.native_ro
#print axioms PersistentTrace.RO.Tape.Checked.binary_certificate
#print axioms PersistentTrace.RO.Tape.Checked.public_bits
#print axioms PersistentTrace.Native.Scripts.table_bits
#print axioms PersistentTrace.Native.Scripts.graph_bits
#print axioms PersistentTrace.RO.Rational.Program.correct
#print axioms PersistentTrace.Resources.verified
#print axioms PersistentTrace.Results.single
#print axioms PersistentTrace.Results.synchronized
#print axioms PersistentTrace.class_family
#print axioms PersistentTrace.solvable_family
#print axioms PersistentTrace.Counting.Jordan.comparison
#print axioms PersistentTrace.Logic.joint_separation
#print axioms PersistentTrace.Moments.Gram.onto
#print axioms PersistentTrace.Moments.Gram.cone_iff
#print axioms PersistentTrace.Moments.Gram.identity_gram
#print axioms PersistentTrace.Moments.Gram.sym_surjective
#print axioms PersistentTrace.Moments.Gram.interior_quotient
#print axioms PersistentTrace.Moments.geometric_dual
#print axioms PersistentTrace.Moments.compact
#print axioms PersistentTrace.Moments.gram_upper
#print axioms PersistentTrace.Differences.Programs.class_matching
#print axioms PersistentTrace.Differences.Programs.class_scripts
#print axioms PersistentTrace.Differences.Programs.pair_scripts
#print axioms PersistentTrace.Differences.Inputs.collapse_by_degree
#print axioms PersistentTrace.Tests.GramSearch.rows_pc
#print axioms PersistentTrace.Tests.GramSearch.columns_pc
#print axioms PersistentTrace.Tests.GramSearch.attained_leaves
#print axioms PersistentTrace.RO.Bridge.expand_squarefree
#print axioms PersistentTrace.RO.Bridge.binary_sparse
#print axioms PersistentTrace.Native.Bounds.same_file
#print axioms PersistentTrace.Separation.dominates
#print axioms PersistentTrace.Separation.one_prime
#print axioms PersistentTrace.Separation.all_fields
#print axioms PersistentTrace.Tests.GramSearch.source_rank_test
#print axioms PersistentTrace.Tests.GramSearch.target_rank_test
#print axioms PersistentTrace.Tests.GramSearch.unequal_axes
#print axioms PersistentTrace.Counting.homogeneous_restriction
#print axioms PersistentTrace.Counting.survival_bound
#print axioms PersistentTrace.Counting.kill
#print axioms PersistentTrace.Port.iso_iff
#print axioms PersistentTrace.Port.transfer_max
#print axioms PersistentTrace.Fourier.solvable_log
#print axioms PersistentTrace.Family.ClassTwo.ordinary
#print axioms PersistentTrace.Logic.ordinary_separation
#print axioms PersistentTrace.Logic.small_test
#print axioms PersistentTrace.Logic.full_test
#print axioms PersistentTrace.Encoding.Pattern.decideTable_correct
#print axioms PersistentTrace.Fourier.positive_real
#print axioms PersistentTrace.Native.enumeration
#print axioms PersistentTrace.Differences.Relative.after_membership
#print axioms PersistentTrace.Differences.Relative.native_pc
#print axioms PersistentTrace.Radius.full_kernel
#print axioms PersistentTrace.Radius.vanishes
#print axioms PersistentTrace.Radius.conclusion
#print axioms PersistentTrace.Radius.eight
#print axioms PersistentTrace.Radius.examples
#print axioms PersistentTrace.Logic.finite_variable_translation
#print axioms PersistentTrace.Logic.Formula.toCounting_correct
#print axioms PersistentTrace.Logic.no_fpc_via_translation
#print axioms PersistentTrace.Game.WL.round_iff
#print axioms PersistentTrace.Game.WL.indistinguishable_iff
#print axioms PersistentTrace.Game.WL.marked_iff
#print axioms PersistentTrace.Game.WL.witness_iff
#print axioms PersistentTrace.Game.WL.unbounded
#print axioms PersistentTrace.Game.WL.synchronized_histograms
#print axioms PersistentTrace.Game.WL.solvable_unbounded
#print axioms PersistentTrace.Game.WL.concrete
#print axioms PersistentTrace.RO.Pivot.cachedRows_spec
#print axioms PersistentTrace.RO.Tape.Pack.tag_eq
#print axioms PersistentTrace.RO.Tape.Inputs.same_answer
#print axioms PersistentTrace.RO.Tape.Public.invariant
#print axioms PersistentTrace.Native.reject_graph
#print axioms PersistentTrace.Native.reject_table
#print axioms PersistentTrace.RO.Tape.Heights.binary_heights
#print axioms PersistentTrace.RO.Tape.Heights.bitBound_formula
#print axioms PersistentTrace.Resources.Verified.heights
#print axioms PersistentTrace.Resources.verified_heights
#print axioms PersistentTrace.Resources.scalarPolynomial_eval
#print axioms PersistentTrace.Resources.Verified.direct
#print axioms PersistentTrace.Resources.tables
#print axioms PersistentTrace.Resources.graphs
#print axioms PersistentTrace.Paper.class_two
#print axioms PersistentTrace.Paper.all_fields
