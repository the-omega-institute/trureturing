import D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A perturbation preserves the empty-tail law and changes the signed coefficient
when a tail is present. -/

set_option autoImplicit false

open LeanInformationAudit MeasureTheory
open scoped ENNReal

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection
  (fourthGap_bounded_fixed_tail_signed_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (rate)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder reciprocalProduct)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplexCoords)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev gridSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : Fin 3 → ℝ, Σ _ : List ℝ, Σ _ : ℕ, Σ _ : ℕ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actualGrid : Realization gridSignature :=
  realize gridSignature
    (fun _ p r =>
      let k := p.2.2.1
      positiveRemainder
        (p.2.1 ++ [r, rate (p.1 0) k, rate (p.1 1) k, rate (p.1 2) k]) (k - p.2.2.2.1) p.2.2.2.2)
    (fun e => nomatch e)

private def shiftedGrid : Realization gridSignature :=
  realize gridSignature
    (fun role p r => actualGrid.readout role p r -
      (p.2.1.length : ℝ) * (p.2.2.1 : ℝ)^2 / (1+p.2.2.2.2))
    (fun e => nomatch e)

private def gridArena : Arena where
  signature := gridSignature
  Law G := ∀ (a : Fin 3 → ℝ) (cutoff : ℝ), 0 ≤ cutoff →
    ∀ (T : List ℝ), (∀ t ∈ T, 0 ≤ t ∧ t < 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (lam s : ℝ), 0 < k → i ≤ k →
      0 ≤ lam → lam ≤ cutoff → lam ≤ k → 0 ≤ s →
      let r := 1 - lam / (k : ℝ)
      let A := fun t : Fin 3 → ℝ => (∑ j, t j * a j) - lam * (1 - ∑ j, t j)
      let B := fun t : Fin 3 → ℝ => ((∑ j, t j * (a j)^2) - (A t)^2) / 2
      let I := ∫ t in simplexCoords 4, Real.exp (A t)
      let L := ∫ t in simplexCoords 4, Real.exp (A t) * (6 + B t)
      let F := ∫ t : Fin 2 → ℝ in simplexCoords 3,
        Real.exp (a 1 * t 0 + a 2 * t 1 - lam * (1 - (t 0 + t 1)))
      let H := a 0 * I + F
      let q := s / (1 + s)
      let M := (T.map fun t => (1-t)⁻¹).prod
      let μ := (T.map fun t => t/(1-t)).sum
      |(1+s) * G.readout () ⟨a, T, k, i, s⟩ r / (k : ℝ)^3 -
        M * (I + (L - (q + (i : ℝ) + μ) * H) / (k : ℝ))| ≤
        C / (k : ℝ)^2 * (1 + (i : ℝ))^2

private theorem shifted_grid_rejected : ¬ gridArena.Law shiftedGrid := by
  intro h
  have htail : ∀ t ∈ [(0 : ℝ)], 0 ≤ t ∧ t < 1 := by simp
  obtain ⟨C, hC, hActual⟩ := fourthGap_bounded_fixed_tail_signed_correction 0 0 le_rfl [0] htail
  obtain ⟨D, hD, hShift⟩ := h 0 0 le_rfl [0] htail
  obtain ⟨k, hk⟩ := exists_nat_gt (C + D + 1)
  have hkR : (0 : ℝ) < k := by linarith
  have hkN : 0 < k := by exact_mod_cast hkR
  have ht := hActual k 0 0 0 hkN (Nat.zero_le _) le_rfl le_rfl hkR.le le_rfl
  have hs := hShift k 0 0 0 hkN (Nat.zero_le _) le_rfl le_rfl hkR.le le_rfl
  dsimp only at ht hs
  simp only [shiftedGrid, actualGrid, realize] at hs
  have bound_difference {x y T E F : ℝ} (hx : |x - T| ≤ E) (hy : |y - T| ≤ F) :
      |x - y| ≤ E + F := by
    rw [show x - y = (x - T) - (y - T) by ring]
    exact (abs_sub _ _).trans (add_le_add hx hy)
  have hdiff := bound_difference ht hs
  have he : (1 : ℝ) / (k : ℝ) ≤ (C + D) / (k : ℝ)^2 := by
    rw [add_div]
    simp only [Nat.cast_zero, add_zero, one_pow, mul_one] at hdiff
    convert hdiff using 1
    rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))]
    congr 1
    norm_num
    field_simp
    ring
  have hfinal := (le_div_iff₀ (sq_pos_of_pos hkR)).1 he
  have heq : (1 : ℝ) / (k : ℝ) * (k : ℝ)^2 = k := by field_simp
  rw [heq] at hfinal
  linarith

private theorem actual_grid_dependence : ObservationalDependence gridSignature actualGrid := by
  intro role
  cases role
  by_contra! h
  have hsame := h ⟨0, [], 1, 0, 0⟩ (0 : ℝ) (1 / 2)
  simp only [actualGrid, realize, List.nil_append, Nat.sub_zero] at hsame
  change positiveRemainder [0,rate 0 1,rate 0 1,rate 0 1] (Nat.succ 0) 0 =
    positiveRemainder [1/2,rate 0 1,rate 0 1,rate 0 1] (Nat.succ 0) 0 at hsame
  norm_num [rate, positiveRemainder, reciprocalProduct] at hsame

def gridFamily :
    Registration gridArena (type_of% @fourthGap_bounded_fixed_tail_signed_correction) where
  actual := actualGrid
  bridge := Iff.rfl
  variation := ⟨@fourthGap_bounded_fixed_tail_signed_correction, shiftedGrid, shifted_grid_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity gridArena.Law
    actualGrid shiftedGrid shifted_grid_rejected
  dependence := actual_grid_dependence

def gridAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourthGap_bounded_fixed_tail_signed_correction) (Realization gridSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection.gridAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection.gridFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gridArena⟩
  objectArena := .source ⟨gridArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gridArena ⟨gridFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gridSignature actualGrid.readout actualGrid.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection
    definition := none
    coordinates := #[0, 3, 6, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapFixedTailCorrection
