import D5.S3.FiniteGroups.Partitions.MuhieOteraRussoExistence
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! The two group-order observations under the existential binders. -/

set_option autoImplicit false

namespace Reg.D5.S3.FiniteGroups.Partitions.MuhieOteraRussoExistence

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.MuhieOteraRussoBreadth
open _root_.D5.S3.FiniteGroups.MuhieOteraRussoExistence

noncomputable section

abbrev signature : Signature.{0, 1, 0, 0, 0} where
  Params := Unit
  State _ := Type
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena.{0, 1, 0, 0, 0} where
  signature := signature
  Law R :=
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsSimpleGroup G ∧ ¬ Nonempty (NontrivialSubgroupPartition G) ∧
        R.readout false () G ≤ globalBreadth G * (globalBreadth G + 1)) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      ¬ IsSimpleGroup G ∧ ¬ Nonempty (NontrivialSubgroupPartition G) ∧
        R.readout true () G ≤ globalBreadth G * (globalBreadth G + 1))

def actual : Realization signature :=
  realize signature (fun _ _ G => Nat.card G) (fun e => nomatch e)

private def rejected (i : Bool) : Realization signature :=
  realize signature
    (fun j _ G => if j = i then Nat.card G * (Nat.card G + 1) + 1 else Nat.card G)
    (fun e => nomatch e)

private theorem globalBreadth_le_card (G : Type) [Group G] [Finite G] :
    globalBreadth G ≤ Nat.card G := by
  apply Finset.sup_le
  intro d _
  exact (Nat.div_le_self _ _).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

private theorem rejectedBound (G : Type) [Group G] [Finite G] :
    ¬ Nat.card G * (Nat.card G + 1) + 1 ≤ globalBreadth G * (globalBreadth G + 1) := by
  have h := globalBreadth_le_card G
  exact fun hle => Nat.not_succ_le_self _ (hle.trans (Nat.mul_le_mul h (Nat.succ_le_succ h)))

private theorem rejectedLaw (i : Bool) : ¬ arena.Law (rejected i) := by
  intro h
  cases i
  · obtain ⟨G, _, _, _, _, hbound⟩ := h.1
    exact rejectedBound G (by simpa [rejected, realize] using hbound)
  · obtain ⟨G, _, _, _, _, hbound⟩ := h.2
    exact rejectedBound G (by simpa [rejected, realize] using hbound)

def cardinalFamily : Registration arena
    (type_of% exists_simple_and_nonsimple_nonpartitioned) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_simple_and_nonsimple_nonpartitioned, rejected false, rejectedLaw false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejectedLaw i⟩
      intro j hj
      funext p G
      simp [actual, rejected, realize, hj]
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), PUnit, Bool, ?_⟩
    change Nat.card PUnit ≠ Nat.card Bool
    simp [Nat.card_eq_fintype_card]

def cardinalSelection : Contract.SourceSelection where
  owner := `D5.S3.FiniteGroups.Partitions.MuhieOteraRussoExistence
  definition := none
  coordinates := #[]
  readouts := #[
    { path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false },
    { path := #["arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exists_simple_and_nonsimple_nonpartitioned
    (Realization signature) (Type 1) Unit := {
  unitName :=
    Lean.Name.str
      `D5.S3.FiniteGroups.MuhieOteraRussoExistence.exists_simple_and_nonsimple_nonpartitioned
      "__information_unit"
  realizationName := `Reg.D5.S3.FiniteGroups.Partitions.MuhieOteraRussoExistence.cardinalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨cardinalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => Nat.card G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some cardinalSelection
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.FiniteGroups.Partitions.MuhieOteraRussoExistence
