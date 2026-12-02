import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.NormalSubgroupOrders.SimpleProduct
import Reg.Support.DependentFamily
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Algebra.Group.ULift

/-! Dependent-family evidence for the exact subset-order criterion. -/

namespace Reg.D5.S3.FiniteGroups.NormalSubgroupOrders.SimpleProduct

open _root_.D5.S3.FiniteGroups.NormalSubgroupOrders
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false

universe u v

structure Parameters where
  ι : Type u
  S : ι → Type v
  groups : ∀ i, Group (S i)
  simple : ∀ i, @IsSimpleGroup (S i) (groups i)
  finiteIndex : Finite ι
  finiteFactors : ∀ i, Finite (S i)
  nonabelian : ∀ i, @Not (@IsMulCommutative (S i) (groups i).toMul)

abbrev signature : Signature where
  Params := Σ i : Type u, i → Type v
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature.{u, v} :=
  realize signature (fun _ p s => ∏ i ∈ s, Nat.card (p.2 i)) (fun e => e.elim)

def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 1) (fun e => e.elim)

abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {ι : Type u} (S : ι → Type v) [∀ i, Group (S i)]
    [∀ i, IsSimpleGroup (S i)] [Finite ι]
    [∀ i, Finite (S i)] (_ : ∀ i, ¬ IsMulCommutative (S i)),
    PropertyD (∀ i, S i) ↔
      Function.Injective
        (R.readout () ⟨ι, S⟩)

abbrev statement : Prop := type_of% @propertyD_pi_iff_subset_order_injective.{u, v}

theorem bridge : statement.{u, v} ↔ arena.{u, v}.Law actual := Iff.rfl

private abbrev Base := alternatingGroup (Fin 5)

private abbrev witness : Parameters.{u, v} := by
  let I := ULift.{u} Unit
  let S := fun _ : I => ULift.{v} Base
  let : IsSimpleGroup (ULift.{v} Base) :=
    (MulEquiv.ulift : ULift.{v} Base ≃* Base).isSimpleGroup
  refine ⟨I, S, inferInstance, fun _ => inferInstance, inferInstance, fun _ => inferInstance, ?_⟩
  intro _ h
  have hc : IsMulCommutative Base :=
    isMulCommutative_iff.mpr fun x y => congrArg ULift.down (h.is_comm.comm ⟨x⟩ ⟨y⟩)
  have hcard := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc
  norm_num at hcard

private abbrev witnessParams : signature.{u, v}.Params :=
  ⟨witness.{u, v}.ι, witness.{u, v}.S⟩

private theorem witness_ne :
    actual.{u, v}.readout () witnessParams ∅ ≠
      actual.{u, v}.readout () witnessParams {⟨()⟩} := by
  unfold actual
  change (∏ i ∈ (∅ : Finset witness.{u, v}.ι), Nat.card (witness.{u, v}.S i)) ≠
    ∏ i ∈ ({⟨()⟩} : Finset witness.{u, v}.ι), Nat.card (witness.{u, v}.S i)
  rw [Finset.prod_empty, Finset.prod_singleton]
  change 1 ≠ Nat.card (ULift.{v} Base)
  rw [Nat.card_congr (Equiv.ulift : ULift.{v} Base ≃ Base),
    nat_card_alternatingGroup]
  norm_num [Nat.factorial]

private theorem witness_injective :
    Function.Injective (actual.{u, v}.readout () witnessParams) := by
  classical
  intro s t h
  have classify (a : Finset witness.{u, v}.ι) : a = ∅ ∨ a = {⟨()⟩} := by
    by_cases ha : (⟨()⟩ : witness.{u, v}.ι) ∈ a
    · right
      ext i
      have hi : i = ⟨()⟩ := Subsingleton.elim _ _
      subst i
      simp [ha]
    · left
      exact Finset.eq_empty_iff_forall_notMem.mpr fun i => by
        have hi : i = ⟨()⟩ := Subsingleton.elim _ _
        simpa only [hi] using ha
  rcases classify s with rfl | rfl <;> rcases classify t with rfl | rfl
  · rfl
  · exact (witness_ne h).elim
  · exact (witness_ne h.symm).elim
  · rfl

theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  let := witness.{u, v}.groups
  let := witness.{u, v}.simple
  let := witness.{u, v}.finiteIndex
  let := witness.{u, v}.finiteFactors
  have hD := (propertyD_pi_iff_subset_order_injective witness.{u, v}.S
    witness.nonabelian).mpr witness_injective
  have inj := (h witness.{u, v}.S witness.nonabelian).mp hD
  have he : (∅ : Finset witness.{u, v}.ι) = {⟨()⟩} := inj rfl
  exact witness_ne (congrArg (actual.{u, v}.readout () witnessParams) he)

noncomputable def family : Registration arena.{u, v} statement.{u, v} where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp @propertyD_pi_iff_subset_order_injective, rejected, rejected_law⟩
  sensitivity := ⟨fun i => by
    cases i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j ())).elim, rfl, rejected_law⟩,
    fun e => e.elim⟩
  dependence := fun _ => ⟨witnessParams, ∅, {⟨()⟩}, witness_ne⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@propertyD_pi_iff_subset_order_injective.{u, v})
      (Realization signature.{u, v}) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.FiniteGroups.NormalSubgroupOrders.SimpleProduct "subsetOrderInformationUnit"
  realizationName := `Reg.D5.S3.FiniteGroups.NormalSubgroupOrders.SimpleProduct.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p s => ∏ i ∈ s, Nat.card (p.2 i)) (fun e => e.elim))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.NormalSubgroupOrders.SimpleProduct
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev cardArena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {ι : Type u} (S : ι → Type v) [∀ i, Group (S i)]
    [∀ i, Finite (S i)] (s : Finset ι),
    Nat.card (coordinateSubproduct S s) = R.readout () ⟨ι, S⟩ s

abbrev cardStatement : Prop := type_of% @card_coordinateSubproduct.{u, v}

private theorem cardBridge : cardStatement.{u, v} ↔ cardArena.{u, v}.Law actual := Iff.rfl

private theorem rejected_card_law : ¬ cardArena.{u, v}.Law rejected := by
  intro h
  let := witness.{u, v}.groups
  let := witness.{u, v}.finiteFactors
  let s : Finset witness.{u, v}.ι := {⟨()⟩}
  have bad : Nat.card (coordinateSubproduct witness.S s) = 1 := h witness.S s
  apply witness_ne
  change (∏ i ∈ (∅ : Finset witness.{u, v}.ι), Nat.card (witness.{u, v}.S i)) =
    ∏ i ∈ s, Nat.card (witness.{u, v}.S i)
  rw [Finset.prod_empty, ← card_coordinateSubproduct]
  exact bad.symm

noncomputable def cardFamily : Registration cardArena.{u, v} cardStatement.{u, v} where
  actual := actual
  bridge := cardBridge
  variation := ⟨cardBridge.mp @card_coordinateSubproduct, rejected, rejected_card_law⟩
  sensitivity := ⟨fun i => by
    cases i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j ())).elim, rfl, rejected_card_law⟩,
    fun e => e.elim⟩
  dependence := fun _ => ⟨witnessParams, ∅, {⟨()⟩}, witness_ne⟩

noncomputable def cardRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_coordinateSubproduct.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.FiniteGroups.NormalSubgroupOrders.SimpleProduct "cardInformationUnit"
  realizationName := `Reg.D5.S3.FiniteGroups.NormalSubgroupOrders.SimpleProduct.cardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cardArena⟩
  objectArena := .source ⟨cardArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cardArena ⟨cardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p s => ∏ i ∈ s, Nat.card (p.2 i)) (fun e => e.elim))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.NormalSubgroupOrders.SimpleProduct
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.NormalSubgroupOrders.SimpleProduct
