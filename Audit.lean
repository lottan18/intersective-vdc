import Intersective
import Lean.Util.CollectAxioms

set_option maxHeartbeats 0

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`Intersective, `Squares, `ExternalPNT, `Extended]
  let mut checked : Nat := 0
  let mut checkedThms : Nat := 0
  let mut files : NameSet := {}
  let mut loaded : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (fun n => n.isPrefixOf modName) then
      loaded := loaded + 1
      for name in data.constNames, info in data.constants do
        files := files.insert modName
        let unexpected := (← collectAxioms name).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "Unexpected axiom dependencies in {name} ({modName}) {unexpected}"
        checked := checked + 1
        if info.isTheorem then checkedThms := checkedThms + 1
  logInfo m!"Imported {loaded} project modules."
  if checkedThms == 0 then throwError "No project theorems found"
  logInfo m!"Passed. Audited {checked} declarations, including {checkedThms} theorem declarations, in {files.toList.length} modules with declarations."

/- The statements and their input predicates. -/
#print Intersective.Counting.IsIntersective
#print Intersective.values
#print Intersective.freqs
#print Intersective.Witness
#print Intersective.delta
#print Intersective.D
#print Intersective.QuasiBound
#print Intersective.quasiX
#print Intersective.quasiH
#print Intersective.quasiV
#print Intersective.quasiMajorArc
#print Intersective.quasiQ
#check Intersective.quasi_witnesses
#check Intersective.quasi_upper
#check Intersective.quasi_differences
#print TauCeti.GRH
#print TauCeti.DirichletGRH
#print Intersective.Shifted.primes
#print Intersective.Shifted.height
#print Intersective.Shifted.limit
#print Intersective.Shifted.Major
#check Intersective.Shifted.witnesses_of_grh
#check Intersective.shifted_primes
#check Intersective.shifted_prime_differences

/- Section 5. -/
#print axioms Intersective.critical_vmvt
#print axioms Intersective.bourgainWeyl
#print axioms Intersective.chenNechaev
#print axioms Intersective.quasi_major
#print axioms Intersective.quasi_minor
#print axioms Intersective.QuasiRange.complete_cut
#print axioms Intersective.quasi_inputs
#print axioms Intersective.quasi_witnesses
#print axioms Intersective.quasi_upper
#print axioms Intersective.quasi_differences
#print axioms Intersective.theorem1_i_of_bad_primes

/- Section 11. -/
#print axioms Intersective.Shifted.mem_R_iff_conjugate
#print axioms Intersective.Shifted.twoWeights_fourier
#print axioms Intersective.Shifted.solve_weights
#print axioms Intersective.Shifted.wPair_sum
#print axioms Intersective.Shifted.witnessSum_eq_pairs
#print axioms Intersective.Shifted.C_eq_pairs
#print axioms Intersective.Shifted.progressionT_of_dvd
#print axioms Intersective.Shifted.progressionT_of_coprime
#print axioms Intersective.Shifted.T_of_coprime
#print axioms Intersective.Shifted.T_eq_residues
#print axioms Intersective.Shifted.group_at_prime
#print axioms Intersective.Shifted.C_prime
#print axioms Intersective.Shifted.forced_zero
#print axioms Intersective.Shifted.complete
#print axioms Intersective.Shifted.explicit_of_grh
#print axioms Intersective.Shifted.bakerHarman_of_grh
#print axioms Intersective.Shifted.smoothed_of_grh
#print axioms Intersective.Shifted.arcs_of_grh
#print axioms Intersective.Shifted.asymptotic_zero
#print axioms Intersective.Shifted.witnesses_of_grh
#print axioms Intersective.shifted_primes
#print axioms Intersective.shifted_prime_differences

/- Current introduction and the supporting proofs. -/
#print Intersective.OppositeSeries
#print Intersective.SeriesSymmetricAt
#print Intersective.SeriesSymmetry
#print Intersective.SeriesStrongSymmetry
#print Intersective.PowerBound
#print Intersective.StrongVdC
#print Intersective.DiffBound
#print Intersective.Counting.HeightLE
#print Intersective.Counting.IsSimple
#print Intersective.Counting.family
#print Intersective.Counting.simpleFamily
#print Intersective.Shifted.wPair
#print Intersective.Shifted.total

#check Intersective.Paper.theorem_1
#check Intersective.Paper.corollary_1_1
#check Intersective.Paper.theorem_2
#check Intersective.Paper.corollary_1_2
#check Intersective.Paper.theorem_3
#check Intersective.Paper.theorem_4
#check Intersective.Paper.theorem_5
#check Intersective.Paper.corollary_1_3
#check Intersective.Paper.corollary_1_3_iv
#check Intersective.strong_vdc_characterization
#check Intersective.strong_vdc_characterization_all
#check Intersective.van_der_corput_iff
#check Intersective.van_der_corput_iff_all
#check Intersective.almost_all_savings

#print axioms Intersective.Paper.theorem_1
#print axioms Intersective.Paper.corollary_1_1
#print axioms Intersective.Paper.theorem_2
#print axioms Intersective.Paper.corollary_1_2
#print axioms Intersective.Paper.theorem_3
#print axioms Intersective.Paper.theorem_4
#print axioms Intersective.Paper.theorem_5
#print axioms Intersective.Paper.corollary_1_3
#print axioms Intersective.Paper.corollary_1_3_iv
#print axioms Intersective.strong_vdc_characterization
#print axioms Intersective.strong_vdc_characterization_all
#print axioms Intersective.van_der_corput_iff
#print axioms Intersective.van_der_corput_iff_all
#print axioms Intersective.almost_all_savings
#print axioms Intersective.vdc_bound
#check Intersective.good_prime_characterization
#check Intersective.GoodPrime.nonzero_pair
#print axioms Intersective.good_prime_characterization
#print axioms Intersective.GoodPrime.nonzero_pair
#print axioms Intersective.four_formulations_precise
#print axioms Intersective.Galois.common_detector
#print axioms Intersective.Galois.bad_prime_input
#print axioms Intersective.Galois.bad_density
#print axioms Intersective.cubic_three_example
#print axioms Intersective.CubePairs.count
#print axioms Intersective.Examples.square_no_symmetry
#print axioms Intersective.SeriesSymmetricAt.oppositeValues
#print axioms Intersective.SquareDilation.upper
#print axioms Intersective.SquareDilation.five_le_V_iff
#print axioms Intersective.DirectCube.upper
#print axioms Intersective.SectionFour.proposition_4_3
#print axioms Intersective.SectionFour.prime_expansion
#print axioms Intersective.SectionFour.star_finite
#print axioms Intersective.SectionFour.lemma_4_5
#print axioms Intersective.CompleteProduct.prime_completeproduct
#print axioms Intersective.WeightedProgressions.Classes.multiplicative_periodic
#print axioms Intersective.quasiT_single_factorization
#print axioms Intersective.schmidt_bound
#print axioms Intersective.series_pair_count
#print axioms Intersective.pair_average_estimate
#print axioms Intersective.power_arc_inputs
#print axioms Intersective.symmetry_bounds
#print axioms Intersective.sharp_lower
#print axioms Intersective.shifted_lower_explicit
#print axioms Intersective.failure_bounds
#print axioms Intersective.strong_vdc_iff
#print axioms Intersective.failure_delta_exponent
#print axioms Intersective.Shifted.S1_three
#print axioms Intersective.Shifted.T_prod_progressions
#print axioms Intersective.Shifted.forced_totals
#print axioms Intersective.Shifted.forced_weights
#print axioms Intersective.Shifted.T_eq_zero
#print axioms Intersective.Shifted.C_expansion
#print axioms Intersective.Shifted.C_eq_Cstar
#print axioms Intersective.Shifted.lemma_11_2
#print axioms Intersective.Shifted.B_divisors
#print axioms Intersective.Shifted.C_divisors
#print axioms Intersective.Shifted.principal_divisor_estimate
#print axioms Intersective.Shifted.residue_error_sq
#print axioms Intersective.Shifted.class_error_sq
#print axioms Intersective.Shifted.reduction
#print axioms Intersective.Shifted.least_normalized_sum
#print axioms Intersective.Shifted.minimum_witnesses_of_grh
#print axioms Intersective.Paired.ordered_construction
#print axioms Intersective.Paired.RowPairs.conjugate
#print axioms Intersective.Paired.RowPairs.BH_eq_pairs
#print axioms Intersective.Paired.RowPairs.C_eq_pairs
#print axioms Intersective.Comparison.cubic_comparison

/- Check the actual paths through the local proof terms. A theorem imported
   elsewhere but unused in the proof does not pass this test. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let roots : Array Name := #[`Intersective, `Squares, `ExternalPNT, `Extended]
  let mut graph : NameMap (Array Name) := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (fun n => n.isPrefixOf modName) then
      for name in data.constNames, info in data.constants do
        let deps := match info with
        | .thmInfo t => t.value.getUsedConstants
        | .defnInfo d => d.value.getUsedConstants
        | .opaqueInfo d => d.value.getUsedConstants
        | _ => #[]
        graph := graph.insert name deps
  let tests : List (Name × List Name) := [
    (`Intersective.Paper.theorem_1, [
      `Intersective.quasi_upper, `Intersective.quasiT_single_factorization,
      `Intersective.critical_vmvt, `Intersective.chenNechaev,
      `Intersective.Galois.bad_density, `Intersective.sharp_lower,
      `Intersective.Sharp.total_loss, `Intersective.Sharp.global_atom,
      `Intersective.symmetry_bounds, `Intersective.pair_average_estimate]),
    (`Intersective.Paper.corollary_1_1, [`Intersective.cubic_upper, `Intersective.squarefree_series_strong,
      `Intersective.intersective_cubic_paths, `Intersective.theorem1_ii]),
    (`Intersective.Paper.theorem_2, [
      `Intersective.schmidt_bound, `Intersective.pair_average_estimate,
      `MvPolynomial.norm_sum_phase_of_isAbsolutelyIrreducible]),
    (`Intersective.Paper.corollary_1_2, [
      `Intersective.Paper.theorem_2, `Intersective.squarefree_series_strong]),
    (`Intersective.Paper.theorem_3, [`Intersective.Counting.theorem3_real]),
    (`Intersective.Paper.theorem_4, [
      `Intersective.Shifted.bakerHarman_of_grh, `Intersective.Shifted.residue_error_sq,
      `Intersective.Shifted.class_error_sq, `Intersective.Shifted.principal_divisor_estimate,
      `Intersective.Shifted.T_prod_progressions, `Intersective.Shifted.least_normalized_sum]),
    (`Intersective.Paper.theorem_5, [
      `Intersective.shifted_lower_explicit, `Intersective.Shifted.shifted_arithmetic,
      `Intersective.Shifted.farey_sep, `Intersective.Shifted.sfDenoms_card,
      `Intersective.WitnessFourier.convolution, `Intersective.sharp_coefficient,
      `Intersective.shiftKernel_sum_le, `Intersective.shift_numeric]),
    (`Intersective.Paper.corollary_1_3, [
      `Intersective.polynomial_differences, `Intersective.vdc_bound]),
    (`Intersective.Paper.corollary_1_3_iv, [
      `Intersective.shifted_prime_differences, `Intersective.vdc_bound])]
  for (target, required) in tests do
    let mut seen : NameSet := {}
    let mut stack := [target]
    while !stack.isEmpty do
      let name := stack.head!
      stack := stack.drop 1
      if seen.contains name then continue
      seen := seen.insert name
      if let some deps := graph.find? name then
        for dep in deps do
          if graph.contains dep then stack := dep :: stack
    let missing := required.filter fun n => !seen.contains n
    unless missing.isEmpty do
      throwError "Missing proof dependencies for {target}: {missing}"
    logInfo m!"{target} uses {required}"
