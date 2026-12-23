import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting

/-! The fourth rate changes the spectral remainder. A constant zero readout violates the
signed expansion at zero exponents and zero spectral argument. -/

set_option autoImplicit false

open LeanInformationAudit MeasureTheory

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection
  (fourthGap_spectral_first_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (rate simplexExp triangle)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder reciprocalProduct)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (unitSimplexIntegral)

private abbrev latticeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℕ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

private def actualLattice : Realization latticeSignature :=
  realize latticeSignature
    (fun _ p r => positiveRemainder
      [r, rate p.1 p.2.2.2.1, rate p.2.1 p.2.2.2.1, rate p.2.2.1 p.2.2.2.1] p.2.2.2.1 p.2.2.2.2)
    (fun e => nomatch e)

private def zeroLattice : Realization latticeSignature :=
  realize latticeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def latticeArena : Arena where
  signature := latticeSignature
  Law Q := ∀ (α β γ : ℝ),
    let A := ∫ u in triangle, simplexExp α β γ u
    let L := fun a b : ℝ => ∫ x in (0 : ℝ)..1, Real.exp (a * x + b * (1 - x))
    let S := L α β + L β γ + L γ α
    let D := L α β + γ * A
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r s : ℝ), 0 < k → 0 ≤ r → r < 1 → 0 ≤ s →
      |(1 - r) * (1 + s) * Q.readout () ⟨α, β, γ, k, s⟩ r / (k : ℝ)^2 -
        (A + (S / 2 - r / (1 - r) * D - (s / (1 + s)) * (α * A + L β γ)) / k)| ≤
        C / ((k : ℝ) * (1 - r))^2

private theorem zero_lattice_rejected : ¬ latticeArena.Law zeroLattice := by
  intro h
  obtain ⟨C, hC, H⟩ := h 0 0 0
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C + 1)
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hk₁ : 1 ≤ (k : ℝ) := by linarith
  have hk' : 0 < k := by exact_mod_cast hk₀
  have hbound : |-(1 / 2 + (3 / 2 : ℝ) / k)| ≤ C / (k : ℝ)^2 := by
    have h := H k 0 0 hk' le_rfl zero_lt_one le_rfl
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
  have hsame := h ⟨0, 0, 0, 1, 0⟩ (0 : ℝ) (1 / 2)
  norm_num [actualLattice, realize, rate, positiveRemainder, reciprocalProduct] at hsame

def latticeFamily :
    Registration latticeArena (type_of% @fourthGap_spectral_first_correction) where
  actual := actualLattice
  bridge := Iff.rfl
  variation := ⟨@fourthGap_spectral_first_correction, zeroLattice, zero_lattice_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity latticeArena.Law
    actualLattice zeroLattice zero_lattice_rejected
  dependence := actual_lattice_dependence

def latticeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourthGap_spectral_first_correction) (Realization latticeSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection.latticeAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection.latticeFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection
    definition := none
    coordinates := #[0, 1, 2, 8, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection
