import D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the isomorphism from quaternion classes to rational rotations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions

namespace Isomorphism

private abbrev sig : Signature :=
  signature Unit (fun _ => ℍ[ℚ]) (fun _ => Matrix (Fin 3) (Fin 3) ℚ)

private def actual : Realization sig :=
  realize sig (fun _ _ q => rotOf q)
    (fun e => nomatch e)

/-- The zero matrix is not a rotation. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    (∀ q : ℍ[ℚ], q ≠ 0 →
        ((rot (clsQ q) : SO3) : Matrix (Fin 3) (Fin 3) ℚ) = r.readout () () q) ∧
      Function.Bijective rot

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : ((rot (clsQ 1) : SO3) : Matrix (Fin 3) (Fin 3) ℚ) = 0 := h.1 1 one_ne_zero
  have h2 := (Matrix.mem_specialOrthogonalGroup_iff.mp (rot (clsQ 1)).2).2
  rw [h1, Matrix.det_zero] at h2
  exact zero_ne_one h2

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun e => ?_⟩
  have e' : rotOf 0 = rotOf 1 := e
  have e2 := congrFun (congrFun e' 0) 0
  norm_num [rotOf, imCoord, axis] at e2

def source : Registration arena (type_of% @rot_isomorphism) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rot_isomorphism, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rot_isomorphism) (Realization sig) Unit Unit where
  unitName := .str ``rot_isomorphism "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ q => rotOf q)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Isomorphism

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
