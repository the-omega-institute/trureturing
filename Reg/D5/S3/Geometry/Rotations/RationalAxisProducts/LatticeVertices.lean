import D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the action of rational quaternions on standard lattice classes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration (cls_mem_axisGroup_iff)

namespace FixedVertex

private abbrev sig : Signature :=
  signature Unit (fun _ => ℍ[ℤ]) (fun _ => ℤ)

private def actual : Realization sig :=
  realize sig (fun _ _ q => normSq q)
    (fun e => nomatch e)

/-- A norm that vanishes identically would move every standard class. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {p : ℕ} [Fact p.Prime] {q : ℍ[ℤ]} (_ : Primitive q),
      actV p (cls q) (stdVertex p) = stdVertex p ↔ ¬ (p : ℤ) ∣ r.readout () () q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h1 : Primitive ⟨1, 0, 0, 0⟩ := by norm_num [Primitive]
  refine (h (p := 3) h1).mp ((actV_cls_stdVertex_iff h1).mpr ?_) (dvd_zero _)
  norm_num [normSq_def']

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change normSq (0 : ℍ[ℤ]) ≠ normSq (1 : ℍ[ℤ])
  rw [map_zero, map_one]
  norm_num

def source : Registration arena (type_of% @actV_cls_stdVertex_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actV_cls_stdVertex_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actV_cls_stdVertex_iff) (Realization sig) Unit Unit where
  unitName := .str ``actV_cls_stdVertex_iff "__information_unit"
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
  readout := some (realize sig (fun _ _ q => normSq q)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedVertex

namespace Stabiliser

private abbrev sig : Signature :=
  signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ p => p % 4)
    (fun e => nomatch e)

/-- Without primes in the residue class three there is no condition. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ x : ProjQuat, x ∈ axisGroup ↔ ∀ (p : ℕ) [Fact p.Prime],
      r.readout () () p = 3 → actV p x (stdVertex p) = stdVertex p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : cls ⟨1, 1, 1, 0⟩ ∈ axisGroup := (h _).mpr fun p _ h0 => absurd h0 (by
    change ¬ (0 : ℕ) = 3; norm_num)
  have h2 : Primitive ⟨1, 1, 1, 0⟩ := by norm_num [Primitive]
  exact (cls_mem_axisGroup_iff h2).mp h1 3 (by norm_num) (by norm_num)
    (by rw [normSq_def']; norm_num)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change 0 % 4 ≠ 1 % 4
  norm_num

def source : Registration arena (type_of% @mem_axisGroup_iff_forall_fix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_axisGroup_iff_forall_fix, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_axisGroup_iff_forall_fix) (Realization sig) Unit Unit where
  unitName := .str ``mem_axisGroup_iff_forall_fix "__information_unit"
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
  readout := some (realize sig (fun _ _ p => p % 4)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Stabiliser

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices
