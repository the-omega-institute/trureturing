import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture

open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture
open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews (Cell)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature :=
  SingleDependentReadout.signature (Cell → ℝ) (fun _ => ℝ) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ P ε => meanPhase (fun i => P i + ε * cycleVariation i) - meanPhase P)
    (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (P : Cell → ℝ) (ε : ℝ),
    r.readout () P ε = ((ε * (16/5) : ℝ) : ℂ) * Complex.I

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have hh := congrArg Complex.im (h (fun _ => 0) 1)
  norm_num [constantZero, realize, Complex.mul_im] at hh

private theorem contrast_dependence :
    meanPhase (fun i => 0 + 0 * cycleVariation i) - meanPhase (fun _ => 0) ≠
      meanPhase (fun i => 0 + 1 * cycleVariation i) - meanPhase (fun _ => 0) := by
  rw [spatial_contrast, spatial_contrast]
  intro h
  have hi := congrArg Complex.im h
  norm_num [Complex.mul_im] at hi

noncomputable def source : Registration arena (type_of% @spatial_contrast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨spatial_contrast, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨fun _ => 0, 0, 1, contrast_dependence⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spatial_contrast) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture.spatial_contrast.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockMixture
