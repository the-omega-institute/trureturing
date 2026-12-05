import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe how the feasible cycle lengths depend on the number of cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => threeNodeLengths p) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let lengths := fun p => R.readout () () p
    IsLeast (lengths 1) 12 ∧ IsLeast (lengths 2) 6 ∧ IsLeast (lengths 3) 4

private theorem empty_fails : ¬ arena.Law empty := by
  intro h
  exact h.1.1

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 1, 3, ?_⟩
  change threeNodeLengths 1 ≠ threeNodeLengths 3
  intro heq
  have h : 4 ∈ threeNodeLengths 1 := heq.symm ▸ threeNode_minimum_lengths.2.2.1
  have ile := threeNode_minimum_lengths.1.2 h
  omega

def family : Registration arena (type_of% @threeNode_minimum_lengths) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨threeNode_minimum_lengths, empty, empty_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual empty empty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threeNode_minimum_lengths) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.threeNode_minimum_lengths
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => threeNodeLengths p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


universe u

private abbrev SignParameters := Σ α : Type u, Σ _ : Fintype α, ℕ

private abbrev signSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature SignParameters.{u}
    (fun p => p.1 → ℤ) (fun p => Finset p.1)

namespace SplitGroup

private def actual : Realization signSignature.{u} :=
  realize signSignature.{u} (fun _ p w => @group p.1 p.2.1 w p.2.2) (fun e => nomatch e)

private def bad : Realization signSignature.{u} :=
  realize signSignature.{u} (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signSignature.{u}
  Law R := ∀ {α : Type u} [f : Fintype α] [DecidableEq α] (w : α → ℤ) (k : ℕ),
    positive w k ∪ negative w k = R.readout () ⟨α, f, k⟩ w

private theorem bad_fails : ¬ arena.{u}.Law bad.{u} := by
  intro h
  have eq := h (fun _ : PUnit.{u + 1} => (0 : ℤ)) 0
  change positive (fun _ : PUnit.{u + 1} => (0 : ℤ)) 0 ∪
    negative (fun _ : PUnit.{u + 1} => (0 : ℤ)) 0 = ∅ at eq
  have mem : PUnit.unit ∈ positive (fun _ : PUnit.{u + 1} => (0 : ℤ)) 0 ∪
      negative (fun _ : PUnit.{u + 1} => (0 : ℤ)) 0 := by simp [positive]
  simpa [eq] using mem

private theorem dependence : ObservationalDependence signSignature.{u} actual.{u} := by
  intro role
  cases role
  refine ⟨⟨PUnit, inferInstance, 0⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change group (fun _ : PUnit => (0 : ℤ)) 0 ≠
    group (fun _ : PUnit => (1 : ℤ)) 0
  intro eq
  have h : PUnit.unit ∈ group (fun _ : PUnit => (0 : ℤ)) 0 := by
    simp [group]
  rw [eq] at h
  simp [group] at h

def family : Registration arena.{u} (type_of% @split_group.{u}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@split_group, bad.{u}, bad_fails.{u}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual.{u} bad bad_fails
  dependence := dependence.{u}

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@split_group.{u}) (Realization signSignature.{u}) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.split_group
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.SplitGroup.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signSignature.{u}
    (fun _ p w => @group p.1 p.2.1 w p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
    definition := none
    -- Keep the carrier and magnitude fixed while varying the weight function.
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SplitGroup

namespace DisjointSigns

private def actual : Realization signSignature.{u} :=
  realize signSignature.{u} (fun _ p w => @positive p.1 p.2.1 w p.2.2) (fun e => nomatch e)

private def bad : Realization signSignature.{u} :=
  realize signSignature.{u} (fun _ p _ => @Finset.univ p.1 p.2.1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signSignature.{u}
  Law R := ∀ {α : Type u} [f : Fintype α] (w : α → ℤ) {k : ℕ}, 0 < k →
    Disjoint (R.readout () ⟨α, f, k⟩ w) (negative w k)

private theorem bad_fails : ¬ arena.{u}.Law bad.{u} := by
  intro h
  have hd := h (fun _ : PUnit.{u + 1} => (-1 : ℤ)) (k := 1) (by decide)
  exact (Finset.disjoint_left.mp hd) (Finset.mem_univ PUnit.unit) (by simp [negative])

private theorem dependence : ObservationalDependence signSignature.{u} actual.{u} := by
  intro role
  cases role
  refine ⟨⟨PUnit, inferInstance, 1⟩, (fun _ => 1), (fun _ => 0), ?_⟩
  change positive (fun _ : PUnit => (1 : ℤ)) 1 ≠
    positive (fun _ : PUnit => (0 : ℤ)) 1
  intro eq
  have h : PUnit.unit ∈ positive (fun _ : PUnit => (1 : ℤ)) 1 := by
    simp [positive]
  rw [eq] at h
  simp [positive] at h

def family : Registration arena.{u} (type_of% @disjoint_signs.{u}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@disjoint_signs, bad.{u}, bad_fails.{u}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual.{u} bad bad_fails
  dependence := dependence.{u}

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@disjoint_signs.{u}) (Realization signSignature.{u}) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.disjoint_signs
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.DisjointSigns.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signSignature.{u}
    (fun _ p w => @positive p.1 p.2.1 w p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DisjointSigns

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
