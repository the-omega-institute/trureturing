import D5.S3.Geometry.Lorentz.QuaternionBlochCenter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration for the ordered normalized center readout. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochCenter
open LeanInformationAudit
open scoped Quaternion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochCenter

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℍ[ℝ] (fun _ => ℍ[ℝ]) (fun _ => BlochVec)

private def actual : Realization signature :=
  realize signature (fun _ w₁ w₂ => blochFilter (spinFilter w₁) (blochFilter (spinFilter w₂) 0))
    (fun e => nomatch e)

/-- Reverse the filters for every parameter and state. -/
private def reversed : Realization signature :=
  realize signature (fun _ w₁ w₂ => blochFilter (spinFilter w₂) (blochFilter (spinFilter w₁) 0))
    (fun e => nomatch e)

private def centerLaw (R : Realization signature) : Prop :=
  ∀ (w₁ w₂ : ℍ[ℝ]), w₁.re = 0 → w₂.re = 0 → 1 - w₁ * w₂ ≠ 0 →
    let m := (w₁ + w₂) * (1 - w₁ * w₂)⁻¹
    R.readout () w₁ w₂ = (2 / (1 + Quaternion.normSq m) : ℝ) • xyz m

private abbrev centerArena : Arena := ⟨signature, centerLaw⟩

private def halfI : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩
private def halfJ : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩

private theorem coefficient_ne (w₁ w₂ : ℍ[ℝ]) (h : (w₁ * w₂).re = 0) :
    1 - w₁ * w₂ ≠ 0 := by
  intro he
  have hr := congrArg (fun q : ℍ[ℝ] => q.re) he
  simp only [Quaternion.re_sub, Quaternion.re_one, Quaternion.re_zero, h, sub_zero,
    one_ne_zero] at hr

private theorem ordered_y : (actual.readout () halfI halfJ) 1 = 12 / 25 := by
  change (blochFilter (spinFilter halfI) (blochFilter (spinFilter halfJ) 0)) 1 = _
  rw [outgoing_center_seq halfI halfJ rfl rfl (coefficient_ne _ _ (by norm_num [halfI, halfJ]))]
  norm_num [xyz, halfI, halfJ, Quaternion.inv_def, Quaternion.normSq_def',
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

private theorem reversed_y : (reversed.readout () halfI halfJ) 1 = 4 / 5 := by
  change (blochFilter (spinFilter halfJ) (blochFilter (spinFilter halfI) 0)) 1 = _
  rw [outgoing_center_seq halfJ halfI rfl rfl (coefficient_ne _ _ (by norm_num [halfI, halfJ]))]
  norm_num [xyz, halfI, halfJ, Quaternion.inv_def, Quaternion.normSq_def',
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

private theorem reversed_fails : ¬ centerArena.Law reversed := by
  intro hlaw
  have hc := coefficient_ne halfI halfJ (by norm_num [halfI, halfJ])
  have hEq : reversed.readout () halfI halfJ = actual.readout () halfI halfJ :=
    (hlaw halfI halfJ rfl rfl hc).trans (outgoing_center_seq halfI halfJ rfl rfl hc).symm
  have hy := congrArg (fun v : BlochVec => v 1) hEq
  rw [reversed_y, ordered_y] at hy
  norm_num at hy

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨halfI, 0, halfJ, ?_⟩
  intro he
  have h0 : (actual.readout () halfI 0) 1 = 0 := by
    change (blochFilter (spinFilter halfI) (blochFilter (spinFilter 0) 0)) 1 = _
    rw [outgoing_center_seq halfI 0 rfl rfl (by simp)]
    norm_num [xyz, halfI]
  have hy := congrArg (fun v : BlochVec => v 1) he
  rw [h0, ordered_y] at hy
  norm_num at hy

def centerSource : Registration centerArena (type_of% outgoing_center_seq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨outgoing_center_seq, reversed, reversed_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    centerLaw actual reversed reversed_fails
  dependence := dependence

def centerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    outgoing_center_seq (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.QuaternionBlochCenter.outgoing_center_seq.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.QuaternionBlochCenter.centerSource
  realizationSource := none
  generated := false
  arena := .source ⟨centerArena⟩
  objectArena := .source ⟨centerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source centerArena ⟨centerSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ w₁ w₂ => blochFilter (spinFilter w₁) (blochFilter (spinFilter w₂) 0))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochCenter
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochCenter
