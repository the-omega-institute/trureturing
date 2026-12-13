import D5.S3.Geometry.Lorentz.QuaternionBlochMobius
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open scoped Quaternion InnerProductSpace

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochMobius

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec xyz)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMobius

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℍ[ℝ])
    (fun _ => BlochVec) (fun _ => BlochVec)

private def actual : Realization signature :=
  realize signature (fun _ w₁ v => mobius (xyz w₁) v) (fun e => nomatch e)

private def reversed : Realization signature :=
  realize signature (fun _ w₁ v => mobius v (xyz w₁)) (fun e => nomatch e)

private abbrev quotientArena : Arena where
  signature := signature
  Law obs := ∀ (w₁ w₂ : ℍ[ℝ]) (_h₁ : w₁.re = 0) (_h₂ : w₂.re = 0)
      (_hn₁ : Quaternion.normSq w₁ < 1) (_hn₂ : Quaternion.normSq w₂ < 1),
    let c := 1 - w₁ * w₂
    let s := w₁ + w₂
    0 < mobiusDen (xyz w₁) (xyz w₂) ∧
      c⁻¹ * s = pure (mobius (xyz w₂) (xyz w₁)) ∧
      s * c⁻¹ = pure (obs.readout () w₁ (xyz w₂))

private abbrev first : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩
private abbrev second : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩

private theorem reversedFails : ¬ quotientArena.Law reversed := by
  intro law
  have hfirst : Quaternion.normSq first < 1 := by norm_num [Quaternion.normSq_def']
  have hsecond : Quaternion.normSq second < 1 := by norm_num [Quaternion.normSq_def']
  have correct := (ordered_quotients first second rfl rfl hfirst hsecond).2.2
  have swapped := (law first second rfl rfl hfirst hsecond).2.2
  have same := congrArg (fun q : ℍ[ℝ] => q.imI) (correct.symm.trans swapped)
  norm_num [reversed, realize, _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMobius.pure, mobius, mobiusDen, xyz,
    EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three] at same

private theorem actualDepends : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨first, xyz (0 : ℍ[ℝ]), xyz second, ?_⟩
  intro equal
  have same := congrArg (fun v : BlochVec => v 1) equal
  norm_num [actual, realize, mobius, mobiusDen, xyz,
    EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three] at same

def quotientSource : Registration quotientArena (type_of% (@ordered_quotients)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ordered_quotients, reversed, reversedFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    quotientArena.Law actual reversed reversedFails
  dependence := actualDepends

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_quotients) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBlochMobius.ordered_quotients.__information_unit
  realizationName :=
    `Reg.D5.S3.Geometry.Lorentz.QuaternionBlochMobius.quotientSource
  realizationSource := none
  generated := false
  arena := .source ⟨quotientArena⟩
  objectArena := .source ⟨quotientArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quotientArena ⟨quotientSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ w₁ v => mobius (xyz w₁) v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochMobius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochMobius
