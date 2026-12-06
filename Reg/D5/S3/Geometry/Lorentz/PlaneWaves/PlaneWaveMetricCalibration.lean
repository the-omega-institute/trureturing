import D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration
namespace Offset

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Form) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ S => nullMetricOffset S) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (S : Form) (a b c d : ℝ), Sᵀ = S → a * d - b * c ≠ 0 →
    (((nullRotation a b)ᵀ * S * nullRotation a b = S ∧
      (nullRotation c d)ᵀ * S * nullRotation c d = S) ↔
    S = compatibleForm (-(S 0 3)) (R.readout () () S))

private lemma small_symmetric : (compatibleForm 1 1)ᵀ = compatibleForm 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [compatibleForm, Matrix.transpose_apply]

private lemma erased_fails : ¬arena.Law erased := by
  intro h
  have accepts := (invariant_iff (compatibleForm 1 1) 1 0 0 1 small_symmetric (by norm_num)).mpr
    (by simp [nullMetricOffset, compatibleForm])
  have impossible := (h (compatibleForm 1 1) 1 0 0 1 small_symmetric (by norm_num)).mp accepts
  have he := congrArg (fun S : Form => S 3 3) impossible
  norm_num [compatibleForm, erased, realize] at he

private lemma dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), compatibleForm 1 0, compatibleForm 1 1, ?_⟩
  change nullMetricOffset (compatibleForm 1 0) ≠ nullMetricOffset (compatibleForm 1 1)
  norm_num [nullMetricOffset, compatibleForm]

def source : Registration arena (type_of% @invariant_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨invariant_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@invariant_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration.invariant_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration.Offset.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => nullMetricOffset S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Offset

namespace Clocks

private abbrev Tangent := Fin 4 → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Tangent (fun _ => Tangent) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ x y => clockDet x y) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (x y : Tangent), 0 < referenceSensitivity x →
    (Function.Injective (fun p : ℝ × ℝ =>
      (timeSq (compatibleForm p.1 p.2) x, timeSq (compatibleForm p.1 p.2) y)) ↔
    R.readout () x y ≠ 0)

private def x0 : Tangent := ![1, 0, 0, 1]
private def y0 : Tangent := ![2, 0, 0, 1]

private lemma ref_pos : 0 < referenceSensitivity x0 := by norm_num [referenceSensitivity, x0]

private lemma erased_fails : ¬arena.Law erased := by
  intro h
  have hinj := (clock_pair_iff x0 y0 ref_pos).mpr
    (by norm_num [clockDet, referenceSensitivity, nullSensitivity, x0, y0])
  have he := (h x0 y0 ref_pos).mp hinj
  exact he rfl

private lemma dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨x0, x0, y0, ?_⟩
  change clockDet x0 x0 ≠ clockDet x0 y0
  norm_num [clockDet, referenceSensitivity, nullSensitivity, x0, y0]

def source : Registration arena (type_of% @clock_pair_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨clock_pair_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clock_pair_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration.clock_pair_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration.Clocks.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ x y => clockDet x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Clocks
end Reg.D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration
