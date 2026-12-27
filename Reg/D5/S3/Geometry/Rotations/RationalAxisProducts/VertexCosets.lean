import D5.S3.Geometry.Rotations.RationalAxisProducts.VertexCosets
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the cosets of the axis group as families of lattice classes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.VertexCosets

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.VertexCosets
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration (cls_mem_axisGroup_iff)
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices

namespace Families

private abbrev sig : Signature :=
  signature ProjQuat (fun _ => ProjQuat ⧸ axisGroup) (fun _ => ProjQuat ⧸ axisGroup)

private def actual : Realization sig :=
  realize sig (fun _ g x => g • x)
    (fun e => nomatch e)

/-- A trivial left multiplication does not follow the lattice classes. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    Function.Bijective vertexMap ∧
      ∀ (g : ProjQuat) (x : ProjQuat ⧸ axisGroup) (p : BadPrime),
        vertexMap (r.readout () g x) p = actV p.1 g (vertexMap x p)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hp : Primitive ⟨1, 1, 1, 0⟩ := by norm_num [Primitive]
  have h1 : Primitive ⟨1, 0, 0, 0⟩ := by norm_num [Primitive]
  have hs : actV 3 (cls ⟨1, 0, 0, 0⟩) (stdVertex 3) = stdVertex 3 :=
    (actV_cls_stdVertex_iff h1).mpr (by rw [normSq_def']; norm_num)
  have h2 : actV 3 (cls ⟨1, 0, 0, 0⟩) (stdVertex 3) =
      actV 3 (cls ⟨1, 1, 1, 0⟩) (actV 3 (cls ⟨1, 0, 0, 0⟩) (stdVertex 3)) :=
    h.2 (cls ⟨1, 1, 1, 0⟩) (cls ⟨1, 0, 0, 0⟩) ⟨3, by norm_num, by norm_num⟩
  rw [hs] at h2
  refine (actV_cls_stdVertex_iff hp).mp h2.symm ?_
  rw [normSq_def']; norm_num

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨1, (1 : ProjQuat), (cls ⟨1, 1, 1, 0⟩ : ProjQuat), fun e => ?_⟩
  have e' : (1 : ProjQuat) • ((1 : ProjQuat) : ProjQuat ⧸ axisGroup) =
    (1 : ProjQuat) • ((cls ⟨1, 1, 1, 0⟩ : ProjQuat) : ProjQuat ⧸ axisGroup) := e
  rw [one_smul, one_smul, QuotientGroup.eq, inv_one, one_mul] at e'
  have hp : Primitive ⟨1, 1, 1, 0⟩ := by norm_num [Primitive]
  exact (cls_mem_axisGroup_iff hp).mp e' 3 (by norm_num) (by norm_num)
    (by rw [normSq_def']; norm_num)

def source : Registration arena (type_of% @vertexMap_bijective_equivariant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@vertexMap_bijective_equivariant, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@vertexMap_bijective_equivariant) (Realization sig) Unit Unit where
  unitName := .str ``vertexMap_bijective_equivariant "__information_unit"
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
  readout := some (realize sig (fun _ g x => g • x)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.VertexCosets
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Families

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.VertexCosets
