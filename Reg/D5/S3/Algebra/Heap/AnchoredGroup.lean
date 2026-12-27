import D5.S3.Algebra.Heap.AnchoredGroup
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ternary operation in the laws of anchored groups. Each rejected realization
replaces one occurrence of the operation by the projection to its third argument. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.Heap.AnchoredGroup

open _root_.D5.S3.Algebra.Heap.AnchoredGroup
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u

private abbrev Bit : Type u := ULift.{u} Bool

/-- The two-element group, with product `x · y⁻¹ · z` equal to the sum of the three entries. -/
private def bitGroup : Omega.GroupOps Bit.{u} (@Omega.Eq Bit.{u}) :=
  ⟨fun _ => ⟨false⟩, fun a b => ⟨a.down.xor b.down⟩, id⟩

private theorem bit_laws : bitGroup.{u}.Laws := by
  refine ⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h g => h.trans g⟩, ?_, ?_, ?_, ?_⟩
  · rintro a b c d ⟨⟩ ⟨⟩; rfl
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl

private theorem bit_ne : ¬ (⟨false⟩ : Bit.{u}) = ⟨true⟩ := fun h =>
  Bool.noConfusion (congrArg ULift.down h)

private abbrev Params := Σ A : Type u, A → A → Prop

private abbrev sig : Signature :=
  signature Params.{u} (fun p => Omega.Heap p.1 p.2) (fun p => Omega.Heap p.1 p.2)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The ternary operation is replaced by its third argument. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => ⟨fun _ _ z => z⟩) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨Bit, @Omega.Eq Bit⟩, ⟨fun _ _ z => z⟩, ⟨fun x _ _ => x⟩, fun h =>
    bit_ne (congrArg (fun H => H.tri ⟨true⟩ ⟨true⟩ ⟨false⟩) h)⟩

namespace HeapLawsIffGroup

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation) (o : A),
      Omega.Iff (R.readout () ⟨A, relation⟩ H).Laws
        (Omega.Exists fun G : Omega.GroupOps A relation => Omega.And G.Laws
          (Omega.And (G.eqv G.one o) (∀ x y z, H.eqv (H.tri x y z) (G.heap.tri x y z))))

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  bit_ne (((h bitGroup.heap ⟨false⟩).mpr
    ⟨bitGroup, bit_laws, rfl, fun _ _ _ => rfl⟩).tri_self_right ⟨true⟩ ⟨false⟩)

def source : Registration arena.{u} (type_of% @heap_laws_iff_group.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@heap_laws_iff_group, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@heap_laws_iff_group.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``heap_laws_iff_group "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.AnchoredGroup
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HeapLawsIffGroup

namespace AnchoredGroupLaws

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation) (_ : H.Laws)
      (o : A), Omega.And ((R.readout () ⟨A, relation⟩ H).groupAt o).Laws
        (∀ x y z, H.eqv (H.tri x y z)
          ((H.groupAt o).mul ((H.groupAt o).mul x ((H.groupAt o).inv y)) z))

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  bit_ne ((h bitGroup.heap bit_laws.heap_laws ⟨false⟩).1.inv_mul ⟨true⟩).symm

def source : Registration arena.{u} (type_of% @anchored_group_laws.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchored_group_laws, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchored_group_laws.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``anchored_group_laws "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.AnchoredGroup
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AnchoredGroupLaws

namespace RightChangeIsomorphism

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation) (_ : H.Laws)
      (o p : A),
      Omega.And ((H.groupAt o).IsIso (H.groupAt p) (H.baseChange o p) (H.baseChange p o))
        (∀ q x, H.eqv (H.tri ((R.readout () ⟨A, relation⟩ H).tri x o p) p q) (H.tri x o q))

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  bit_ne ((h bitGroup.heap bit_laws.heap_laws ⟨false⟩ ⟨false⟩).2 ⟨false⟩ ⟨true⟩)

def source : Registration arena.{u} (type_of% @right_change_isomorphism.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@right_change_isomorphism, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@right_change_isomorphism.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``right_change_isomorphism "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.AnchoredGroup
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "fn",
        "arg", "fn", "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RightChangeIsomorphism

namespace LeftChangeIsomorphism

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation) (_ : H.Laws)
      (o p : A),
      Omega.And ((H.groupAt o).IsIso (H.groupAt p) (H.leftBaseChange o p) (H.leftBaseChange p o))
        (∀ q x, H.eqv ((R.readout () ⟨A, relation⟩ H).tri q p (H.tri p o x)) (H.tri q o x))

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  bit_ne ((h bitGroup.heap bit_laws.heap_laws ⟨false⟩ ⟨false⟩).2 ⟨true⟩ ⟨false⟩)

def source : Registration arena.{u} (type_of% @left_change_isomorphism.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@left_change_isomorphism, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@left_change_isomorphism.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``left_change_isomorphism "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.AnchoredGroup
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "fn",
        "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeftChangeIsomorphism

namespace OuterOrderMatters

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation) (_ : H.Laws)
      (o : A),
      Omega.Iff (Omega.Exists fun x => Omega.Exists fun y => Omega.Exists fun z =>
          Omega.Not (H.eqv (H.tri x y z) (H.tri z y x)))
        (Omega.Exists fun x => Omega.Exists fun z =>
          Omega.Not (H.eqv ((R.readout () ⟨A, relation⟩ H).tri x o z) (H.tri z o x)))

private theorem bit_comm (x y z : Bit.{u}) :
    bitGroup.heap.eqv (bitGroup.heap.tri x y z) (bitGroup.heap.tri z y x) := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
  cases x <;> cases y <;> cases z <;> rfl

private theorem rejected_law : ¬ arena.Law rejected.{u} := by
  intro h
  obtain ⟨x, y, z, differ⟩ := (h bitGroup.heap bit_laws.heap_laws ⟨false⟩).2
    ⟨⟨true⟩, ⟨false⟩, bit_ne⟩
  exact differ (bit_comm x y z)

def source : Registration arena.{u} (type_of% @outer_order_matters_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outer_order_matters_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_order_matters_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``outer_order_matters_iff "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.AnchoredGroup
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "arg", "body",
        "arg", "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OuterOrderMatters

end

end Reg.D5.S3.Algebra.Heap.AnchoredGroup
