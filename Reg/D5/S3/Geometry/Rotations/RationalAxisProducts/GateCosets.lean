import D5.S3.Geometry.Rotations.RationalAxisProducts.GateCosets
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the action of the Hurwitz gates on the cosets of the axis group. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.GateCosets

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.GateCosets
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration (cls_mem_axisGroup_iff)
open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateRelation (Gate left rotor action)

private theorem primitive_one : Primitive ⟨1, 0, 0, 0⟩ := by norm_num [Primitive]

private theorem primitive_three : Primitive ⟨1, 1, 1, 0⟩ := by norm_num [Primitive]

private theorem one_mem_axisGroup : cls ⟨1, 0, 0, 0⟩ ∈ axisGroup :=
  (cls_mem_axisGroup_iff primitive_one).mpr fun p hp _ hd => by
    have hN : normSq (⟨1, 0, 0, 0⟩ : ℍ[ℤ]) = 1 := by norm_num [normSq_def']
    rw [hN] at hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast hd))

private theorem not_mem_axisGroup : cls ⟨1, 1, 1, 0⟩ ∉ axisGroup := fun h =>
  (cls_mem_axisGroup_iff primitive_three).mp h 3 (by norm_num) (by norm_num)
    (by rw [normSq_def']; norm_num)

private theorem toQ_ne_zero {q : ℍ[ℤ]} (h : q.re ≠ 0) : toQ q ≠ 0 := fun e => by
  have e1 : ((q.re : ℤ) : ℚ) = 0 := congrArg QuaternionAlgebra.re e
  exact h (by exact_mod_cast e1)

namespace GateAction

private abbrev sig : Signature :=
  signature Gate (fun _ => ℍ[ℚ]) (fun _ => ℍ[ℚ])

private def actual : Realization sig :=
  realize sig (fun _ g q => action g q)
    (fun e => nomatch e)

/-- A gate that forgets its input would identify all cosets. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ (g : Gate) {q : ℍ[ℚ]} (_ : q ≠ 0),
      (clsQ (r.readout () g q) : ProjQuat ⧸ axisGroup) =
        ((clsQ (rotor (left g)) * clsQ q : ProjQuat) : ProjQuat ⧸ axisGroup)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := h 0 (toQ_ne_zero (q := ⟨1, 0, 0, 0⟩) one_ne_zero)
  have h2 := h 0 (toQ_ne_zero (q := ⟨1, 1, 1, 0⟩) one_ne_zero)
  have h3 := h1.symm.trans h2
  rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h3
  have h4 : (cls ⟨1, 0, 0, 0⟩)⁻¹ * cls ⟨1, 1, 1, 0⟩ ∈ axisGroup := h3
  exact not_mem_axisGroup ((Subgroup.mul_mem_cancel_left _
    (axisGroup.inv_mem one_mem_axisGroup)).mp h4)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨0, toQ ⟨1, 0, 0, 0⟩, toQ ⟨1, 1, 1, 0⟩, fun e => ?_⟩
  have e' : action 0 (toQ ⟨1, 0, 0, 0⟩) = action 0 (toQ ⟨1, 1, 1, 0⟩) := e
  have h1 := action_coset 0 (toQ_ne_zero (q := ⟨1, 0, 0, 0⟩) one_ne_zero)
  have h2 := action_coset 0 (toQ_ne_zero (q := ⟨1, 1, 1, 0⟩) one_ne_zero)
  rw [e'] at h1
  have h3 := h1.symm.trans h2
  rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h3
  have h4 : (cls ⟨1, 0, 0, 0⟩)⁻¹ * cls ⟨1, 1, 1, 0⟩ ∈ axisGroup := h3
  exact not_mem_axisGroup ((Subgroup.mul_mem_cancel_left _
    (axisGroup.inv_mem one_mem_axisGroup)).mp h4)

def source : Registration arena (type_of% @action_coset) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@action_coset, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@action_coset) (Realization sig) Unit Unit where
  unitName := .str ``action_coset "__information_unit"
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
  readout := some (realize sig (fun _ g q => action g q)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.GateCosets
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GateAction

namespace LeastRelation

private abbrev sig : Signature :=
  signature Unit (fun _ => Subgroup ProjQuat) (fun _ => Setoid ProjQuat)

private def actual : Realization sig :=
  realize sig (fun _ _ H => QuotientGroup.leftRel H)
    (fun e => nomatch e)

/-- The relation that identifies all classes is not the least invariant one. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    IsLeast {r : Setoid ProjQuat | (∀ x, ∀ u ∈ torus 0, r x (x * u)) ∧
        ∀ g : Gate, ∀ q q' : ℍ[ℚ], q ≠ 0 → q' ≠ 0 → r (clsQ q) (clsQ q') →
          r (clsQ (action g q)) (clsQ (action g q'))}
      (r.readout () () axisGroup)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : (QuotientGroup.leftRel axisGroup) 1 (cls ⟨1, 1, 1, 0⟩) :=
    h.2 isLeast_gate_invariant.1 (trivial : (⊤ : Setoid ProjQuat) 1 (cls ⟨1, 1, 1, 0⟩))
  rw [QuotientGroup.leftRel_apply, inv_one, one_mul] at h1
  exact not_mem_axisGroup h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), axisGroup, ⊤, fun e => ?_⟩
  have e' : QuotientGroup.leftRel axisGroup = QuotientGroup.leftRel ⊤ := e
  have h1 : (QuotientGroup.leftRel axisGroup) 1 (cls ⟨1, 1, 1, 0⟩) := by
    rw [e', QuotientGroup.leftRel_apply]; exact Subgroup.mem_top _
  rw [QuotientGroup.leftRel_apply, inv_one, one_mul] at h1
  exact not_mem_axisGroup h1

def source : Registration arena (type_of% @isLeast_gate_invariant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isLeast_gate_invariant, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isLeast_gate_invariant) (Realization sig) Unit Unit where
  unitName := .str ``isLeast_gate_invariant "__information_unit"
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
  readout := some (realize sig (fun _ _ H => QuotientGroup.leftRel H)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.GateCosets
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeastRelation

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.GateCosets
