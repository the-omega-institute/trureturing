import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisSubgroup
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the primitive representatives of quaternion classes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisSubgroup (axisGroup_structure)

namespace Representative

private abbrev sig : Signature :=
  signature Unit (fun _ => ℍ[ℤ]) (fun _ => ProjQuat)

private def actual : Realization sig :=
  realize sig (fun _ _ z => cls z)
    (fun e => nomatch e)

/-- A class map that sends every quaternion to the trivial class. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ x : ProjQuat, ∃ q : ℍ[ℤ], Primitive q ∧ ∀ z : ℍ[ℤ],
      (Primitive z ∧ r.readout () () z = x) ↔ (z = q ∨ z = -q)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hne : (1 : ProjQuat) ≠ cls ⟨1, 0, 1, 0⟩ := fun e =>
    axisGroup_structure.2.2.2.1 (e ▸ (torus 0).one_mem)
  obtain ⟨q, -, hq⟩ := h (cls ⟨1, 0, 1, 0⟩)
  exact hne ((hq q).mpr (Or.inl rfl)).2

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), ⟨1, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩, fun e => ?_⟩
  have e' : cls ⟨1, 0, 0, 0⟩ = cls ⟨1, 0, 1, 0⟩ := e
  have h1 : Primitive ⟨1, 0, 0, 0⟩ := by norm_num [Primitive]
  have h2 : Primitive ⟨1, 0, 1, 0⟩ := by norm_num [Primitive]
  obtain ⟨q, -, hq⟩ := primitive_representative (cls ⟨1, 0, 1, 0⟩)
  have k1 := (hq _).mp ⟨h1, e'⟩
  have k2 := (hq _).mp ⟨h2, rfl⟩
  have j1 : (0 : ℤ) = q.imJ ∨ (0 : ℤ) = -q.imJ :=
    k1.imp (congrArg QuaternionAlgebra.imJ) (congrArg QuaternionAlgebra.imJ)
  have j2 : (1 : ℤ) = q.imJ ∨ (1 : ℤ) = -q.imJ :=
    k2.imp (congrArg QuaternionAlgebra.imJ) (congrArg QuaternionAlgebra.imJ)
  omega

def source : Registration arena (type_of% @primitive_representative) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@primitive_representative, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@primitive_representative) (Realization sig) Unit Unit where
  unitName := .str ``primitive_representative "__information_unit"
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
  readout := some (realize sig (fun _ _ z => cls z)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Representative

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
