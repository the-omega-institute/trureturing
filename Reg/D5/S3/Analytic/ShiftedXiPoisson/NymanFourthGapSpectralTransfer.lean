import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Adding the cubic normalization to the actual readout forces a discrepancy of
one at the unit geometric rate and zero spectral argument before taking the cutoff
to infinity. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer
  (fourthGap_uniform_spectral_error)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail (tetrahedronAverage)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (rate)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder reciprocalProduct)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev spectralSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℕ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actualRemainder : Realization spectralSignature :=
  realize spectralSignature
    (fun _ p r => positiveRemainder
      [r, rate p.1 p.2.2.2.1, rate p.2.1 p.2.2.2.1, rate p.2.2.1 p.2.2.2.1]
      p.2.2.2.1 p.2.2.2.2)
    (fun e => nomatch e)

private def shiftedRemainder : Realization spectralSignature :=
  realize spectralSignature
    (fun role p r => actualRemainder.readout role p r + (p.2.2.2.1 : ℝ) ^ 3)
    (fun e => nomatch e)

private def spectralArena : Arena where
  signature := spectralSignature
  Law R := ∀ α β γ : ℝ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r s : ℝ), 0 < k → 0 ≤ r → r ≤ 1 → 0 ≤ s →
      let lam := (k : ℝ) * (1 - r)
      (1 + lam) * |(1 + s) * (R.readout () ⟨α, β, γ, k, s⟩ r / (k : ℝ) ^ 3) -
        tetrahedronAverage α β γ (-lam) / 6| ≤ C / k

private theorem shifted_remainder_rejected : ¬ spectralArena.Law shiftedRemainder := by
  intro h
  obtain ⟨C, hC, hactual⟩ := fourthGap_uniform_spectral_error 0 0 0
  obtain ⟨D, hD, hshifted⟩ := h 0 0 0
  obtain ⟨k, hk⟩ := exists_nat_gt (C + D + 1)
  have hk' : 0 < (k : ℝ) := by linarith
  have hkNat : 0 < k := by exact_mod_cast hk'
  let X := positiveRemainder [1, rate 0 k, rate 0 k, rate 0 k] k 0 / (k : ℝ) ^ 3 -
    tetrahedronAverage 0 0 0 0 / 6
  have hX : |X| ≤ C / (k : ℝ) := by
    simpa [X] using hactual k 1 0 hkNat zero_le_one le_rfl le_rfl
  have hXs : |X + 1| ≤ D / (k : ℝ) := by
    have hb := hshifted k 1 0 hkNat zero_le_one le_rfl le_rfl
    simpa [shiftedRemainder, actualRemainder, realize, X, add_div, div_self (pow_ne_zero _ hk'.ne'),
      add_sub_right_comm] using hb
  have hdiff : (1 : ℝ) ≤ |X + 1| + |X| := by
    simpa using abs_sub_le (X + 1) 0 X
  have hbound : 1 ≤ (C + D) / (k : ℝ) := by
    rw [add_div]
    linarith
  have hlimit := (le_div_iff₀ hk').mp hbound
  linarith

private theorem actual_remainder_dependence :
    ObservationalDependence spectralSignature actualRemainder := by
  intro role
  cases role
  by_contra! h
  have hsame := h ⟨0, 0, 0, 1, 0⟩ (0 : ℝ) 1
  norm_num [actualRemainder, realize, rate, positiveRemainder, reciprocalProduct] at hsame

def spectralFamily : Registration spectralArena (type_of% @fourthGap_uniform_spectral_error) where
  actual := actualRemainder
  bridge := Iff.rfl
  variation := ⟨@fourthGap_uniform_spectral_error, shiftedRemainder, shifted_remainder_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity spectralArena.Law
    actualRemainder shiftedRemainder shifted_remainder_rejected
  dependence := actual_remainder_dependence


def spectralAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourthGap_uniform_spectral_error) (Realization spectralSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer.spectralAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer.spectralFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spectralArena⟩
  objectArena := .source ⟨spectralArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spectralArena ⟨spectralFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spectralSignature actualRemainder.readout actualRemainder.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer
    definition := none
    coordinates := #[0, 1, 2, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg",
        "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer
