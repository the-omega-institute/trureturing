import D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy
import Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
import Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient

/-! The first-order coefficient depends on the sampling measure. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy

open _root_.D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy
open _root_.D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit (deficit)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Scattering.FiniteScatteringCascade
open _root_.D5.S3.Zeros.ActualZeroGeometry
open _root_.D5.S3.Zeros.CompletedZeta
open _root_.D5.S3.Zeros.Resolvent.XiSquareExteriorRemainder (repeatedIndex)
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualData)
open _root_.D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open Complex LeanInformationAudit MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

open ActualShiftedXiEnergy (realReadout badRealReadout realDependence)
open ActualXiInteriorCoefficient (signature actual rejected actual_dependence scattering_at_zero_ordinate)

private abbrev anchorSignature := ActualShiftedXiEnergy.signature

private def anchorArena : Arena where
  signature := anchorSignature
  Law R := ∀ (ε y : ℝ), 0 ≤ ε → 0 ≤ y → 0 < y + ε → ∀ a : NNReal,
    (∫ t : ℝ, ‖1 - shiftedXiScattering (ε : ℂ) ((t : ℂ) + y * I)‖ ^ 2
      ∂cauchyMeasure 0 a) =
      2 * (1 - R.readout () ε (I * (a : ℝ) + y * I)) -
        (∫ t : ℝ, (1 - ∏' k : repeatedIndex zetaZeroData,
          ((t - (zetaZeroData.gamma k.1).re) ^ 2 + (y - ε) ^ 2) /
            ((t - (zetaZeroData.gamma k.1).re) ^ 2 + (y + ε) ^ 2)) ∂cauchyMeasure 0 a)

private theorem rejectedHeight : ¬ anchorArena.Law badRealReadout := by
  intro h
  have hbad := h 1 1 zero_le_one zero_le_one (by norm_num) 1
  have hgood := shifted_xi_height_energy 1 1 zero_le_one zero_le_one (by norm_num) 1
  change _ = 2 * (1 - ((shiftedXiScattering 1 (I * (1 : NNReal) + (1 : ℂ) * I)).re + 1)) - _ at hbad
  norm_num only [Complex.ofReal_one] at hgood hbad
  linarith

def heightRegistration : Registration anchorArena (type_of% @shifted_xi_height_energy) where
  actual := realReadout
  bridge := Iff.rfl
  variation := ⟨@shifted_xi_height_energy, badRealReadout, rejectedHeight⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    anchorArena.Law realReadout badRealReadout rejectedHeight
  dependence := realDependence

def anchorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shifted_xi_height_energy) (Realization anchorSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy.shifted_xi_height_energy.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy.heightRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨anchorArena⟩
  objectArena := .source ⟨anchorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source anchorArena ⟨heightRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize anchorSignature
    (fun _ ε z => (shiftedXiScattering (ε : ℂ) z).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def heightArena : Arena where
  signature := signature
  Law R := ∀ a : ℝ≥0,
    TendstoUniformlyOn
      (fun h ratio : ℝ => h⁻¹ * (∫ t : ℝ, ‖1 - shiftedXiScattering (((1 - ratio) * h : ℝ) : ℂ)
        ((t : ℂ) + ((ratio * h : ℝ) : ℂ) * I)‖ ^ 2 ∂R.readout () () a))
      (fun ratio : ℝ => 4 * Real.pi * (1 - ratio) *
        (∑' n : ℕ, (actualData.multiplicity n : ℝ) * cauchyPDFReal 0 a (actualData.gamma n).re) -
        ∑' n : ℕ, cauchyPDFReal 0 a (actualData.gamma n).re *
          ∫ u : ℝ, deficit (actualData.multiplicity n) (4 * ratio * (1 - ratio)) u)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1)

private theorem height_rejected_fails : ¬ heightArena.Law rejected := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hbad := (h 1).tendsto_at hhalf
  have hshift (h : ℝ) : (1 - (1 / 2 : ℝ)) * h = (1 / 2 : ℝ) * h := by ring
  simp only [rejected, realize, integral_dirac, hshift, scattering_at_zero_ordinate, sub_zero,
    norm_one, one_pow, mul_one] at hbad
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_inv_nhdsGT_zero _ hbad

def heightEvidence : Registration heightArena (type_of% @shifted_xi_height_energy_first_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shifted_xi_height_energy_first_order, rejected, height_rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    heightArena.Law actual rejected height_rejected_fails
  dependence := actual_dependence

def heightAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shifted_xi_height_energy_first_order) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy.shifted_xi_height_energy_first_order.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy.heightEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨heightArena⟩
  objectArena := .source ⟨heightArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source heightArena ⟨heightEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => cauchyMeasure 0 a)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "fn", "fn", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy
