import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting

/-! The fourth rate changes the fixed-tail remainder. The empty-tail zero-exponent
case excludes the constant zero readout. -/

set_option autoImplicit false

open LeanInformationAudit MeasureTheory

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection
  (fourthGap_fixed_tail_first_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (rate simplexExp triangle)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder reciprocalProduct)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (unitSimplexIntegral)

private abbrev latticeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : List ℝ, Σ _ : ℕ, Σ _ : ℕ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

private def actualLattice : Realization latticeSignature :=
  realize latticeSignature
    (fun _ p r =>
      let ⟨a, b, c, tail, k, i, s⟩ := p
      positiveRemainder (tail ++ [r, rate a k, rate b k, rate c k]) (k-i) s)
    (fun e => nomatch e)

private def zeroLattice : Realization latticeSignature :=
  realize latticeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def latticeArena : Arena where
  signature := latticeSignature
  Law Q := ∀ (a b c : ℝ) (T : List ℝ), (∀ t ∈ T, 0 ≤ t ∧ t < 1) →
    let A := ∫ u in triangle, simplexExp a b c u
    let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x * t + y * (1 - t))
    let S := L a b + L b c + L c a
    let D := L a b + c * A
    let H := a * A + L b c
    let M := (T.map fun t => (1-t)⁻¹).prod
    let μ := (T.map fun t => t/(1-t)).sum
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (r s : ℝ), 0 < k → i ≤ k →
      0 ≤ r → r < 1 → 0 ≤ s →
      let B := S/2-r/(1-r)*D-s/(1+s)*H
      |(1-r)*(1+s)*Q.readout () ⟨a,b,c,T,k,i,s⟩ r/(k:ℝ)^2 -
        M*(A+(B-((i:ℝ)+μ)*H)/k)| ≤ C/((k:ℝ)*(1-r))^2*(1+(i:ℝ))^2

private theorem zero_lattice_rejected : ¬ latticeArena.Law zeroLattice := by
  intro h
  obtain ⟨C, hC, H⟩ := h 0 0 0 [] (by simp)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C + 1)
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hk₁ : 1 ≤ (k : ℝ) := by linarith
  have hk' : 0 < k := by exact_mod_cast hk₀
  have hbound : |-(1 / 2 + (3 / 2 : ℝ) / k)| ≤ C / (k : ℝ)^2 := by
    have h := H k 0 0 0 hk' (Nat.zero_le _) le_rfl zero_lt_one le_rfl
    norm_num [zeroLattice, realize, unitSimplexIntegral] at h
    norm_num at h ⊢
    exact h
  rw [abs_neg, abs_of_nonneg (by positivity)] at hbound
  have hlower : (1 / 2 : ℝ) ≤ 1 / 2 + (3 / 2 : ℝ) / k :=
    le_add_of_nonneg_right (by positivity)
  have hupper : C / (k : ℝ)^2 ≤ C / k := by
    have hh : (k : ℝ) ≤ (k : ℝ)^2 := by
      nlinarith [mul_nonneg hk₀.le (sub_nonneg.mpr hk₁)]
    exact div_le_div_of_nonneg_left hC hk₀ hh
  have hfinal := (le_div_iff₀ hk₀).1 (hlower.trans (hbound.trans hupper))
  linarith

private theorem actual_lattice_dependence : ObservationalDependence latticeSignature actualLattice := by
  intro role
  cases role
  by_contra! h
  have hsame := h ⟨0, 0, 0, [], 1, 1, 1⟩ (0 : ℝ) (1 / 2)
  norm_num [actualLattice, realize, rate] at hsame
  norm_num [positiveRemainder.eq_1, reciprocalProduct] at hsame

def latticeFamily :
    Registration latticeArena (type_of% @fourthGap_fixed_tail_first_correction) where
  actual := actualLattice
  bridge := Iff.rfl
  variation := ⟨@fourthGap_fixed_tail_first_correction, zeroLattice, zero_lattice_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity latticeArena.Law
    actualLattice zeroLattice zero_lattice_rejected
  dependence := actual_lattice_dependence

def latticeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourthGap_fixed_tail_first_correction) (Realization latticeSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection.latticeAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection.latticeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨latticeArena⟩
  objectArena := .source ⟨latticeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source latticeArena ⟨latticeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize latticeSignature actualLattice.readout actualLattice.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection
    definition := none
    coordinates := #[0, 1, 2, 3, 13, 14, 16]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTailCorrection
