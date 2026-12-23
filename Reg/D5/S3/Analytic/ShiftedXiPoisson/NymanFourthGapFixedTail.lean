import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A cubic perturbation of the remainder fails the normalized error estimate
on the empty tail with zero shift, unit geometric rate and zero spectral argument. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail
  (fourthGap_uniform_fixedTail_error)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail (tetrahedronAverage)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (rate)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder reciprocalProduct)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev Parameters := Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : List ℝ, Σ _ : ℕ, Σ _ : ℕ, ℝ

private abbrev fixedTailSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ) (fun _ => ℝ)

private def actualRemainder : Realization fixedTailSignature :=
  realize fixedTailSignature
    (fun _ ⟨a, b, c, L, k, i, s⟩ r =>
      positiveRemainder (L ++ [r, rate a k, rate b k, rate c k]) (k - i) s)
    (fun e => nomatch e)

private def shiftedRemainder : Realization fixedTailSignature :=
  realize fixedTailSignature
    (fun role p@⟨_, _, _, _, k, _, _⟩ r => actualRemainder.readout role p r + (k : ℝ) ^ 3)
    (fun e => nomatch e)

private def fixedTailArena : Arena where
  signature := fixedTailSignature
  Law R := ∀ (a b c : ℝ) (L : List ℝ), (∀ t ∈ L, 0 ≤ t ∧ t < 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (r s : ℝ), 0 < k → i ≤ k →
      0 ≤ r → r ≤ 1 → 0 ≤ s →
      let lam := (k : ℝ) * (1 - r)
      (1 + lam) * |(1 + s) * R.readout () ⟨a, b, c, L, k, i, s⟩ r / (k : ℝ) ^ 3 -
        tetrahedronAverage a b c (-lam) * (L.map fun t => (1 - t)⁻¹).prod / 6| ≤
        C * (1 + (i : ℝ)) / k

private theorem shifted_remainder_rejected : ¬ fixedTailArena.Law shiftedRemainder := by
  intro h
  obtain ⟨C, hC, hactual⟩ := fourthGap_uniform_fixedTail_error 0 0 0 [] (by simp)
  obtain ⟨D, hD, hshifted⟩ := h 0 0 0 [] (by simp)
  obtain ⟨k, hk⟩ := exists_nat_gt (C + D + 1)
  have hk' : 0 < (k : ℝ) := by linarith
  have hkNat : 0 < k := by exact_mod_cast hk'
  let X := positiveRemainder [1, rate 0 k, rate 0 k, rate 0 k] k 0 / (k : ℝ) ^ 3 -
    tetrahedronAverage 0 0 0 0 / 6
  have hX : |X| ≤ C / (k : ℝ) := by
    simpa [X] using hactual k 0 1 0 hkNat (Nat.zero_le _) zero_le_one le_rfl le_rfl
  have hXs : |X + 1| ≤ D / (k : ℝ) := by
    have hbound := hshifted k 0 1 0 hkNat (Nat.zero_le _) zero_le_one le_rfl le_rfl
    simpa [shiftedRemainder, actualRemainder, realize, X, add_div, div_self (pow_ne_zero _ hk'.ne'),
      add_sub_right_comm] using hbound
  have hdiff : (1 : ℝ) ≤ |X + 1| + |X| := by
    simpa using abs_sub_le (X + 1) 0 X
  have hbound : 1 ≤ (C + D) / (k : ℝ) := by
    rw [add_div]
    linarith
  have hlimit := (le_div_iff₀ hk').mp hbound
  linarith

private theorem actual_remainder_dependence :
    ObservationalDependence fixedTailSignature actualRemainder := by
  intro role
  cases role
  by_contra! h
  have hsame := h ⟨0, 0, 0, [], 1, 1, 1⟩ (0 : ℝ) 1
  norm_num [actualRemainder, realize, rate, positiveRemainder, reciprocalProduct] at hsame

def fixedTailFamily : Registration fixedTailArena (type_of% @fourthGap_uniform_fixedTail_error) where
  actual := actualRemainder
  bridge := Iff.rfl
  variation := ⟨@fourthGap_uniform_fixedTail_error, shiftedRemainder, shifted_remainder_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity fixedTailArena.Law
    actualRemainder shiftedRemainder shifted_remainder_rejected
  dependence := actual_remainder_dependence

def fixedTailAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourthGap_uniform_fixedTail_error) (Realization fixedTailSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail.fixedTailAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail.fixedTailFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fixedTailArena⟩
  objectArena := .source ⟨fixedTailArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedTailArena ⟨fixedTailFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixedTailSignature actualRemainder.readout actualRemainder.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail
    definition := none
    coordinates := #[0, 1, 2, 3, 6, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail
