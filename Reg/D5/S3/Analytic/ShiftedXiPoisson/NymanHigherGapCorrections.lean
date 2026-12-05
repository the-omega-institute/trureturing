import D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
import D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
import Reg.Support.SingleDependentReadout

/-! Dependent readouts for the higher-gap corrections. -/

set_option autoImplicit false

open LeanInformationAudit
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRemainder depthRemainderMass depthWeightedMass depthQuadraticDefect)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect (cubicGapMass)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison (depthRemainderMass_compare)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (normalizedGamma_integral)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  renaming boundFamily → quadraticBoundFamily

private abbrev remainderSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℕ → ℝ → ℝ)

private def remainderMass : Realization remainderSignature :=
  realize remainderSignature (fun _ _ m => depthRemainderMass m) (fun e => nomatch e)

private def negativeRemainderMass : Realization remainderSignature :=
  realize remainderSignature (fun _ _ _ _ _ => -1) (fun e => nomatch e)

private theorem unitGapMoment (k : ℕ) : gapMoment k 0 (fun _ => 1) = 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hp : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (gapLaw 0) (expMeasure 1) :=
    measurePreserving_eval (μ := fun _ : Fin 1 => expMeasure 1) 0
  change (∫ x : Fin 1 → ℝ, gapVariable (fun _ => 1) x ^ k / (k.factorial : ℝ)
      ∂gapLaw 0) = 1
  have hs (x : Fin 1 → ℝ) : (∑ i, x i) = x 0 := by
    rw [Finset.sum_eq_single (0 : Fin 1)]
    · intro i _ hi
      exact (hi (Subsingleton.elim i 0)).elim
    · simp
  simp only [gapVariable, one_pow, one_mul, hs]
  have hm : Measurable (fun x : ℝ => x ^ k / (k.factorial : ℝ)) := by fun_prop
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq,
    show expMeasure 1 = gammaMeasure ((0 : ℕ) + 1) 1 by simp [expMeasure],
    normalizedGamma_integral]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
  have hg := Real.Gamma_eq_integral (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at hg
  simp_rw [Real.rpow_natCast] at hg
  have hf : (fun t : ℝ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) =
      fun t => (Real.exp (-t) * t ^ k) / (k.factorial : ℝ) := by
    funext t
    ring
  rw [hf, integral_div, ← hg, div_self (by positivity)]

private def recurrenceArena : Arena where
  signature := remainderSignature
  Law R := ∀ m : ℕ,
    let J := R.readout () () m
    ∀ (n : ℕ) {a : ℝ}, 0 < a → ∀ p : Fin (n + 1) → ℝ,
    higherRemainderMass m 0 n a p = depthWeightedMass m (n + 1) a p ∧
    ∀ k : ℕ,
      higherRemainderMass m k n a p =
        gapMoment k n p * J (n + k + 1) a -
          depthRemainder m (n + k + 1) a 0 *
            ((2 / Real.Gamma ((k : ℝ) + 3 / 2)) *
              ∫ x, gapVariable p x ^ ((k : ℝ) + 1 / 2) ∂gapLaw n) +
          higherRemainderMass m (k + 1) n a p ∧
      0 ≤ higherRemainderMass m (k + 1) n a p ∧
      higherRemainderMass m (k + 1) n a p ≤
        gapMoment (k + 1) n p * J (n + (k + 1) + 1) a

private theorem recurrenceNegativeRejected : ¬ recurrenceArena.Law negativeRemainderMass := by
  intro h
  obtain ⟨hlo, hhi⟩ := ((h 0 0 (a := 1) (by norm_num) (fun _ => 1)).2 0).2
  change 0 ≤ higherRemainderMass 0 1 0 1 (fun _ => 1) at hlo
  change higherRemainderMass 0 1 0 1 (fun _ => 1) ≤ gapMoment 1 0 (fun _ => 1) * (-1) at hhi
  rw [unitGapMoment, one_mul] at hhi
  linarith only [hlo, hhi]

private def adjacentArena : Arena where
  signature := remainderSignature
  Law R := ∀ (m k n : ℕ) {a : ℝ}, 0 < a → ∀ p : Fin (n + 1) → ℝ,
    higherRemainderMass m k n a p =
      gapMoment k n p * R.readout () () m (n + k + 1) a -
        depthRemainder m (n + k + 1) a 0 * gapHalfIntegerMass k n p +
        higherRemainderMass m (k + 1) n a p

private theorem adjacentNegativeRejected : ¬ adjacentArena.Law negativeRemainderMass := by
  intro h
  have actual := higherRemainderMass_recurrence 0 0 0 (a := 1) one_pos (fun _ => 1)
  have altered := h 0 0 0 (a := 1) one_pos (fun _ => 1)
  change higherRemainderMass 0 0 0 1 (fun _ => 1) =
    gapMoment 0 0 (fun _ => 1) * (-1) -
      depthRemainder 0 1 1 0 * gapHalfIntegerMass 0 0 (fun _ => 1) +
      higherRemainderMass 0 1 0 1 (fun _ => 1) at altered
  rw [unitGapMoment, one_mul] at actual altered
  have nonnegative := (depthRemainderMass_compare (a := 1) one_pos le_rfl 0 0).1
  linarith only [actual, altered, nonnegative]

def adjacentFamily : Registration adjacentArena (type_of% @higherRemainderMass_recurrence) where
  actual := remainderMass
  bridge := Iff.rfl
  variation := ⟨@higherRemainderMass_recurrence, negativeRemainderMass, adjacentNegativeRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity adjacentArena.Law
    remainderMass negativeRemainderMass adjacentNegativeRejected
  dependence := quadraticBoundFamily.dependence

def adjacentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@higherRemainderMass_recurrence) (Realization remainderSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.adjacentAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.adjacentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨adjacentArena⟩
  objectArena := .source ⟨adjacentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source adjacentArena ⟨adjacentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize remainderSignature remainderMass.readout remainderMass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def recurrenceFamily : Registration recurrenceArena (type_of% @higher_gap_recurrence) where
  actual := remainderMass
  bridge := Iff.rfl
  variation := ⟨@higher_gap_recurrence, negativeRemainderMass, recurrenceNegativeRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity recurrenceArena.Law
    remainderMass negativeRemainderMass recurrenceNegativeRejected
  dependence := quadraticBoundFamily.dependence


def recurrenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@higher_gap_recurrence) (Realization (remainderSignature)) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.recurrenceAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.recurrenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨recurrenceArena⟩
  objectArena := .source ⟨recurrenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recurrenceArena ⟨recurrenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (remainderSignature) (remainderMass).readout (remainderMass).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def expansionArena : Arena where
  signature := remainderSignature
  Law R := ∀ m : ℕ,
    let J := R.readout () () m
    ∀ (n : ℕ) {a : ℝ}, 0 < a → ∀ p : Fin (n + 1) → ℝ,
    let S := ∑ i, (p i) ^ 2
    let E := depthRemainder m (n + 2) a 0 * cubicGapMass p -
      (J (n + 2) a * S - depthQuadraticDefect m a p)
    let Q := ((S ^ 2 + ∑ i, (p i) ^ 4) / 2) * J (n + 3) a -
      depthRemainder m (n + 3) a 0 *
        ((16 / (15 * √Real.pi)) * ∫ x, gapVariable p x ^ (5 / 2 : ℝ) ∂gapLaw n)
    0 ≤ E - Q ∧ E - Q ≤ gapMoment 3 n p * J (n + 4) a

private theorem expansionNegativeRejected : ¬ expansionArena.Law negativeRemainderMass := by
  intro h
  obtain ⟨hlo, hhi⟩ := h 0 0 (a := 1) (by norm_num) (fun _ => 1)
  have hb : gapMoment 3 0 (fun _ => 1) = 1 := unitGapMoment 3
  dsimp [negativeRemainderMass, realize] at hlo hhi
  rw [hb, one_mul] at hhi
  linarith only [hlo, hhi]

def expansionFamily : Registration expansionArena (type_of% @quartic_quintic_correction) where
  actual := remainderMass
  bridge := Iff.rfl
  variation := ⟨@quartic_quintic_correction, negativeRemainderMass, expansionNegativeRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity expansionArena.Law
    remainderMass negativeRemainderMass expansionNegativeRejected
  dependence := quadraticBoundFamily.dependence


def expansionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quartic_quintic_correction) (Realization (remainderSignature)) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.expansionAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.expansionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨expansionArena⟩
  objectArena := .source ⟨expansionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source expansionArena ⟨expansionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (remainderSignature) (remainderMass).readout (remainderMass).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev halfMassSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun input => Fin (input.2 + 1) → ℝ) (fun _ => ℝ)

private def halfMassReadout : Realization halfMassSignature :=
  realize halfMassSignature (fun _ input p => gapHalfIntegerMass input.1 input.2 p)
    (fun e => nomatch e)

private def negativeHalfMass : Realization halfMassSignature :=
  realize halfMassSignature (fun _ _ _ => -1) (fun e => nomatch e)

private def halfMassArena : Arena where
  signature := halfMassSignature
  Law R := ∀ (k n : ℕ) (p : Fin (n + 1) → ℝ),
    R.readout () ⟨k, n⟩ p =
      (2 / Real.Gamma ((k : ℝ) + 3 / 2)) *
        ∫ x, gapVariable p x ^ ((k : ℝ) + 1 / 2) ∂gapLaw n

private theorem halfMassZeroRhs :
    (2 / Real.Gamma ((0 : ℝ) + 3 / 2)) *
      ∫ x, gapVariable (fun _ : Fin 1 => 0) x ^ ((0 : ℝ) + 1 / 2) ∂gapLaw 0 = 0 := by
  simp [gapVariable]

private theorem halfMassUnit :
    gapHalfIntegerMass 0 0 (fun _ : Fin 1 => 1) = 2 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hp : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (gapLaw 0) (expMeasure 1) :=
    measurePreserving_eval (μ := fun _ : Fin 1 => expMeasure 1) 0
  rw [gapHalfIntegerMass_eq_moment]
  have hv (x : Fin 1 → ℝ) : gapVariable (fun _ : Fin 1 => 1) x = x 0 := by
    simp [gapVariable]
  simp_rw [hv, Nat.cast_zero, zero_add]
  have hm := integral_map (μ := gapLaw 0) hp.measurable.aemeasurable
    (f := fun x : ℝ => x ^ (1 / 2 : ℝ))
    ((Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 2 : ℝ))).aestronglyMeasurable)
  rw [hp.map_eq] at hm
  rw [← hm, show expMeasure 1 = gammaMeasure ((0 : ℕ) + 1) 1 by simp [expMeasure],
    normalizedGamma_integral]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
  have hg := Real.Gamma_eq_integral (by norm_num : 0 < (3 / 2 : ℝ))
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hg
  rw [show (∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ (1 / 2 : ℝ)) =
      Real.Gamma (3 / 2) by simpa only [mul_comm] using hg.symm]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : 0 < (3 / 2 : ℝ))).ne']

private theorem negativeHalfMassRejected : ¬ halfMassArena.Law negativeHalfMass := by
  intro law
  have h := law 0 0 (fun _ => 0)
  change (-1 : ℝ) = _ at h
  rw [Nat.cast_zero, halfMassZeroRhs] at h
  norm_num at h

private theorem halfMassDependence : ObservationalDependence halfMassSignature halfMassReadout := by
  intro role
  cases role
  refine ⟨⟨0, 0⟩, (fun _ => 0), (fun _ => 1), fun h => ?_⟩
  change gapHalfIntegerMass 0 0 (fun _ => 0) = gapHalfIntegerMass 0 0 (fun _ => 1) at h
  have hzero : gapHalfIntegerMass 0 0 (fun _ => 0) = 0 := by
    rw [gapHalfIntegerMass_eq_moment]
    simpa only [Nat.cast_zero] using halfMassZeroRhs
  rw [hzero, halfMassUnit] at h
  norm_num at h

def halfMassFamily : Registration halfMassArena (type_of% @gapHalfIntegerMass_eq_moment) where
  actual := halfMassReadout
  bridge := Iff.rfl
  variation := ⟨@gapHalfIntegerMass_eq_moment, negativeHalfMass, negativeHalfMassRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity halfMassArena.Law
    halfMassReadout negativeHalfMass negativeHalfMassRejected
  dependence := halfMassDependence

def halfMassAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gapHalfIntegerMass_eq_moment) (Realization halfMassSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.halfMassAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.halfMassFamily
  realizationSource := none
  generated := false
  arena := .source ⟨halfMassArena⟩
  objectArena := .source ⟨halfMassArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source halfMassArena ⟨halfMassFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize halfMassSignature halfMassReadout.readout halfMassReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem exp_not_integrable : ¬ Integrable Real.exp (expMeasure 1) := by
  intro h
  change Integrable Real.exp (volume.withDensity (gammaPDF 1 1)) at h
  have hd := (integrable_withDensity_iff_integrable_smul' (μ := volume)
    (measurable_gammaPDFReal 1 1).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h
  have hdensity :
      Set.EqOn (fun x : ℝ => (gammaPDF 1 1 x).toReal • Real.exp x) (fun _ => 1) (Ioi 0) := by
    intro x hx
    change (gammaPDF 1 1 x).toReal * Real.exp x = 1
    rw [gammaPDF_of_nonneg (mem_Ioi.mp hx).le]
    simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
      one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero]
  have hconstant := (integrableOn_congr_fun hdensity measurableSet_Ioi).mp hd.integrableOn
  rw [IntegrableOn, integrable_const_iff, isFiniteMeasure_restrict] at hconstant
  simp [Real.volume_Ioi] at hconstant

private abbrev powerSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ)

private def powerReadout : Realization powerSignature :=
  realize powerSignature (fun _ _ r x => x ^ r) (fun e => nomatch e)

private def expReadout : Realization powerSignature :=
  realize powerSignature (fun _ _ _ => Real.exp) (fun e => nomatch e)

private def powerArena : Arena where
  signature := powerSignature
  Law R := ∀ {r : ℝ}, 0 ≤ r → Integrable (R.readout () () r) (expMeasure 1)

private theorem expReadoutRejected : ¬ powerArena.Law expReadout :=
  fun h => exp_not_integrable (h (r := 0) le_rfl)

private theorem powerDependence : ObservationalDependence powerSignature powerReadout := by
  intro role
  cases role
  refine ⟨(), 0, 1, fun h => ?_⟩
  have htwo := congrFun h 2
  change (2 : ℝ) ^ (0 : ℝ) = 2 ^ (1 : ℝ) at htwo
  norm_num at htwo

def powerFamily : Registration powerArena (type_of% @unit_exponential_rpow_integrable) where
  actual := powerReadout
  bridge := Iff.rfl
  variation := ⟨@unit_exponential_rpow_integrable, expReadout, expReadoutRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity powerArena.Law
    powerReadout expReadout expReadoutRejected
  dependence := powerDependence

def powerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unit_exponential_rpow_integrable) (Realization powerSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.powerAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.powerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨powerArena⟩
  objectArena := .source ⟨powerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source powerArena ⟨powerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize powerSignature powerReadout.readout powerReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev weightedPowerSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ n : ℕ, Fin (n + 1) → ℝ)
    (fun _ => ℝ) (fun input => (Fin (input.1 + 1) → ℝ) → ℝ)

private def weightedPowerReadout : Realization weightedPowerSignature :=
  realize weightedPowerSignature (fun _ input r x => (∑ j, input.2 j * x j) ^ r)
    (fun e => nomatch e)

private def weightedExpReadout : Realization weightedPowerSignature :=
  realize weightedPowerSignature (fun _ _ _ x => Real.exp (x 0)) (fun e => nomatch e)

private def weightedPowerArena : Arena where
  signature := weightedPowerSignature
  Law R := ∀ (n : ℕ) (a : Fin (n + 1) → ℝ), (∀ i, 0 ≤ a i) →
    ∀ {r : ℝ}, 0 ≤ r → Integrable (R.readout () ⟨n, a⟩ r) (gapLaw n)

private theorem weightedExpRejected : ¬ weightedPowerArena.Law weightedExpReadout := by
  intro h
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hp : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (gapLaw 0) (expMeasure 1) :=
    measurePreserving_eval (μ := fun _ : Fin 1 => expMeasure 1) 0
  have he : Integrable (Real.exp ∘ fun x : Fin 1 → ℝ => x 0) (gapLaw 0) :=
    h 0 (fun _ => 0) (fun _ => le_rfl) (r := 0) le_rfl
  have hm := (integrable_map_measure Real.continuous_exp.aestronglyMeasurable
    hp.measurable.aemeasurable).mpr he
  rw [hp.map_eq] at hm
  exact exp_not_integrable hm

private theorem weightedPowerDependence :
    ObservationalDependence weightedPowerSignature weightedPowerReadout := by
  intro role
  cases role
  refine ⟨⟨0, fun _ => 1⟩, 0, 1, fun h => ?_⟩
  have hvalue := congrFun h (fun _ => 2)
  change (∑ _ : Fin 1, (1 : ℝ) * 2) ^ (0 : ℝ) =
    (∑ _ : Fin 1, (1 : ℝ) * 2) ^ (1 : ℝ) at hvalue
  norm_num at hvalue

def weightedPowerFamily :
    Registration weightedPowerArena (type_of% @weighted_exponential_rpow_integrable) where
  actual := weightedPowerReadout
  bridge := Iff.rfl
  variation := ⟨@weighted_exponential_rpow_integrable, weightedExpReadout, weightedExpRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity weightedPowerArena.Law
    weightedPowerReadout weightedExpReadout weightedExpRejected
  dependence := weightedPowerDependence

def weightedPowerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_exponential_rpow_integrable) (Realization weightedPowerSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.weightedPowerAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections.weightedPowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨weightedPowerArena⟩
  objectArena := .source ⟨weightedPowerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source weightedPowerArena ⟨weightedPowerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize weightedPowerSignature weightedPowerReadout.readout weightedPowerReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
