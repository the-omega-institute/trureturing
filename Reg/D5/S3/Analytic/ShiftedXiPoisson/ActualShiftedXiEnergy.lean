import D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The Poisson energies read the shifted quotient at their sampling heights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
open _root_.D5.S3.Weil.Scattering.FiniteScatteringCascade
open _root_.D5.S3.Zeros.CompletedZeta
open _root_.D5.S3.Zeros.ActualZeroGeometry
open _root_.D5.S3.Zeros.Resolvent.XiSquareExteriorRemainder
open _root_.D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open Complex LeanInformationAudit MeasureTheory ProbabilityTheory

noncomputable section

private theorem scattering_one_at_zero : shiftedXiScattering 1 0 = 1 := by
  have hfree := rh_iff_xi_right_half_plane.mp riemannHypothesis ((1 / 2 : ℂ) + 1)
    (by norm_num [Complex.add_re, Complex.div_re])
  rw [shiftedXiScattering, mul_zero, sub_zero, sub_zero,
    show (1 / 2 : ℂ) - 1 = 1 - (1 / 2 + 1) by ring,
    xi_reading_reflection, div_self hfree]

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℂ) (fun _ => ℝ)

private def realReadout : Realization signature :=
  realize signature (fun _ ε z => (shiftedXiScattering (ε : ℂ) z).re) (fun e => nomatch e)

private def badRealReadout : Realization signature :=
  realize signature (fun i ε z => realReadout.readout i ε z + 1) (fun e => nomatch e)

private def boundaryArena : Arena where
  signature := signature
  Law R := ∀ (ε : ℝ), 0 < ε → ∀ a : NNReal, 0 < a →
    (∫ t : ℝ, ‖1 - shiftedXiScattering (ε : ℂ) (t : ℂ)‖ ^ 2 ∂cauchyMeasure 0 a) =
      2 * (1 - R.readout () ε (I * (a : ℝ)))

private def interiorArena : Arena where
  signature := signature
  Law R := ∀ (ε : ℝ), 0 < ε → ∀ a : NNReal, 0 < a →
    (∫ t : ℝ, ‖1 - shiftedXiScattering (ε : ℂ) ((t : ℂ) + ε * I)‖ ^ 2
      ∂cauchyMeasure 0 a) =
      2 * (1 - R.readout () ε (I * (a : ℝ) + ε * I)) -
        (∫ t : ℝ, (1 - ∏' k : repeatedIndex zetaZeroData,
          (t - (zetaZeroData.gamma k.1).re) ^ 2 /
            ((t - (zetaZeroData.gamma k.1).re) ^ 2 + 4 * ε ^ 2)) ∂cauchyMeasure 0 a)

private theorem rejectedBoundary : ¬ boundaryArena.Law badRealReadout := by
  intro h
  have hbad := h 1 one_pos 1 one_pos
  have hgood := shifted_xi_boundary_energy 1 one_pos 1 one_pos
  change _ = 2 * (1 - ((shiftedXiScattering 1 (I * (1 : NNReal))).re + 1)) at hbad
  norm_num only [Complex.ofReal_one] at hgood hbad
  linarith

private theorem rejectedInterior : ¬ interiorArena.Law badRealReadout := by
  intro h
  have hbad := h 1 one_pos 1 one_pos
  have hgood := shifted_xi_interior_energy 1 one_pos 1 one_pos
  change _ = 2 * (1 - ((shiftedXiScattering 1 (I * (1 : NNReal) + (1 : ℂ) * I)).re + 1)) - _ at hbad
  norm_num only [Complex.ofReal_one] at hgood hbad
  linarith

private theorem realDependence : ObservationalDependence signature realReadout := by
  intro i
  refine ⟨1, 0, I, ?_⟩
  have hless := (Complex.re_le_norm (shiftedXiScattering 1 I)).trans_lt
    (shifted_xi_scattering_norm_lt_one 1 I one_pos (by simp))
  simpa [realReadout, realize, scattering_one_at_zero] using hless.ne.symm

private def normReadout : Realization signature :=
  realize signature (fun _ ε z => ‖shiftedXiScattering (ε : ℂ) z‖) (fun e => nomatch e)

private def badNorm : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def normArena : Arena where
  signature := signature
  Law R := ∀ (ε : ℝ) (z : ℂ), 0 < ε → 0 < z.im → R.readout () ε z < 1

private theorem rejectedNorm : ¬ normArena.Law badNorm := by
  intro h
  exact (lt_irrefl (1 : ℝ)) (h 1 I one_pos (by simp))

private theorem normDependence : ObservationalDependence signature normReadout := by
  intro i
  refine ⟨1, 0, I, ?_⟩
  have hless := shifted_xi_scattering_norm_lt_one 1 I one_pos (by simp)
  simpa [normReadout, realize, scattering_one_at_zero] using hless.ne.symm

def normRegistration : Registration normArena (type_of% @shifted_xi_scattering_norm_lt_one) where
  actual := normReadout
  bridge := Iff.rfl
  variation := ⟨@shifted_xi_scattering_norm_lt_one, badNorm, rejectedNorm⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    normArena.Law normReadout badNorm rejectedNorm
  dependence := normDependence

def boundaryRegistration : Registration boundaryArena (type_of% @shifted_xi_boundary_energy) where
  actual := realReadout
  bridge := Iff.rfl
  variation := ⟨@shifted_xi_boundary_energy, badRealReadout, rejectedBoundary⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    boundaryArena.Law realReadout badRealReadout rejectedBoundary
  dependence := realDependence

def interiorRegistration : Registration interiorArena (type_of% @shifted_xi_interior_energy) where
  actual := realReadout
  bridge := Iff.rfl
  variation := ⟨@shifted_xi_interior_energy, badRealReadout, rejectedInterior⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    interiorArena.Law realReadout badRealReadout rejectedInterior
  dependence := realDependence

def boundaryAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shifted_xi_boundary_energy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy.shifted_xi_boundary_energy.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy.boundaryRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryArena⟩
  objectArena := .source ⟨boundaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryArena ⟨boundaryRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ε z => (shiftedXiScattering (ε : ℂ) z).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def interiorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shifted_xi_interior_energy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy.shifted_xi_interior_energy.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy.interiorRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨interiorArena⟩
  objectArena := .source ⟨interiorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source interiorArena ⟨interiorRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ε z => (shiftedXiScattering (ε : ℂ) z).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def normAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shifted_xi_scattering_norm_lt_one) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy.shifted_xi_scattering_norm_lt_one.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy.normRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨normArena⟩
  objectArena := .source ⟨normArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normArena ⟨normRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ε z => ‖shiftedXiScattering (ε : ℂ) z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
