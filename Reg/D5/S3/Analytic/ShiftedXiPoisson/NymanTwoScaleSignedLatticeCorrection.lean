import D5.S3.Analytic.ShiftedXiPoisson.NymanTwoScaleSignedLatticeCorrection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The five-rate lattice readout depends on the second scale. -/

set_option autoImplicit false

open LeanInformationAudit MeasureTheory

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoScaleSignedLatticeCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoScaleSignedLatticeCorrection
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder reciprocalProduct)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplex_volume)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev Parameters := Σ _ : Fin 3 → ℝ, Σ _ : ℕ, ℝ

private abbrev scaleSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ) (fun _ => ℝ)

private def actualRemainder : Realization scaleSignature :=
  realize scaleSignature (fun _ ⟨a, k, lam⟩ rho => zeroSpectrumRemainder a k lam rho)
    (fun e => nomatch e)

private def zeroRemainder : Realization scaleSignature :=
  realize scaleSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def scaleArena : Arena where
  signature := scaleSignature
  Law R := ∀ a : Fin 3 → ℝ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam rho : ℝ), 0 < k →
      0 ≤ lam → lam ≤ k → 0 ≤ rho → rho ≤ k →
      let I := ∫ u in simplexCoords 5, Real.exp (leadingExponent a lam rho u)
      let L := ∫ u in simplexCoords 5,
        Real.exp (leadingExponent a lam rho u) * (10 + quadraticCorrection a lam rho u)
      let absError := ∫ u in simplexCoords 5, |cutoffNormalization k * (affineRate a k lam rho u)^k -
        Real.exp (leadingExponent a lam rho u) * (1+(10+quadraticCorrection a lam rho u)/k)|
      |R.readout () ⟨a, k, lam⟩ rho / (k : ℝ)^4 - I - L/k| ≤ absError ∧
        absError ≤ C/(k : ℝ)^2 * (∫ u in simplexCoords 5, Real.exp (-(lam*u 0+rho*u 1)/2)) ∧
        C/(k : ℝ)^2 * (∫ u in simplexCoords 5, Real.exp (-(lam*u 0+rho*u 1)/2)) ≤
          16*C/((k : ℝ)^2*(1+lam)*(1+rho)) ∧
        ∀ u ∈ simplexCoords 5,
          |cutoffNormalization k * (affineRate a k lam rho u)^k -
            Real.exp (leadingExponent a lam rho u) * (1+(10+quadraticCorrection a lam rho u)/k)| ≤
            C/(k : ℝ)^2 * Real.exp (-(lam*u 0+rho*u 1)/2)

private theorem zero_rejected : ¬ scaleArena.Law zeroRemainder := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 0
  obtain ⟨k, hk⟩ := exists_nat_gt (384 * C)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hkNat : 0 < k := by exact_mod_cast hk0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkNat
  have hvol : volume.real (simplexCoords 5) = 1/24 := by
    change (volume (simplexCoords (4+1))).toReal = _
    rw [simplex_volume]
    norm_num [Nat.factorial]
  obtain ⟨hscalar, hintegral, hdamping, _⟩ := hbound k 0 0 hkNat le_rfl hk0.le le_rfl hk0.le
  have hs := hscalar.trans (hintegral.trans hdamping)
  norm_num [zeroRemainder, realize, leadingExponent, quadraticCorrection, integral_const,
    hvol] at hs
  have hlow : (1/24 : ℝ) ≤ 1/24 + (5/12)/(k : ℝ) :=
    le_add_of_nonneg_right (by positivity)
  have hnonpos : -(1/24 : ℝ) - (5/12)/(k : ℝ) ≤ 0 := by
    have : 0 ≤ (5/12)/(k : ℝ) := by positivity
    linarith
  rw [abs_of_nonpos hnonpos] at hs
  have hs' : (1/24 : ℝ) + (5/12)/(k : ℝ) ≤ 16 * C / (k : ℝ)^2 := by
    linarith
  have hboundC := (le_div_iff₀ (sq_pos_of_pos hk0)).1 (hlow.trans hs')
  have hsquare : (k : ℝ) ≤ (k : ℝ)^2 := by
    nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hk1)]
  nlinarith

private theorem scale_dependence : ObservationalDependence scaleSignature actualRemainder := by
  intro role
  cases role
  by_contra! h
  have he := h ⟨0, 1, 0⟩ (0 : ℝ) 1
  simp only [actualRemainder, realize] at he
  norm_num [zeroSpectrumRemainder, positiveRemainder, reciprocalProduct] at he

def scaleFamily : Registration scaleArena (type_of% @twoScale_signed_lattice_correction) where
  actual := actualRemainder
  bridge := Iff.rfl
  variation := ⟨@twoScale_signed_lattice_correction, zeroRemainder, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity scaleArena.Law
    actualRemainder zeroRemainder zero_rejected
  dependence := scale_dependence

def scaleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoScale_signed_lattice_correction) (Realization scaleSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoScaleSignedLatticeCorrection.scaleAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoScaleSignedLatticeCorrection.scaleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scaleArena⟩
  objectArena := .source ⟨scaleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaleArena ⟨scaleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaleSignature actualRemainder.readout actualRemainder.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoScaleSignedLatticeCorrection
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn", "arg", "fn",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoScaleSignedLatticeCorrection
