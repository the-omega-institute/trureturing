import D5.S3.Combinatorics.Polycubes.TwoChangeCoverOrder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The natural comparison bounding the number of forced neighbors of a cover row. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.TwoChangeCoverOrder

open _root_.D5.S3.Combinatorics.Polycubes.TwoChangeCoverOrder
open _root_.D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k n : ℕ} (cover : Finset (Finset (Fin k))) (_ : cover.card = n + 3)
    (_ : ∀ g : ↥(groups cover), ∃ b, (membershipSide cover g b).card ≤ 2),
    (∃ order : Fin (n + 3) ≃ ↥cover, ∀ g, (changes (groupMember order) g).card ≤ 2) ↔
      (∀ v, R.readout () () ((forcedNeighbors cover).neighborSet v).ncard 2) ∧
        ((forcedNeighbors cover).IsAcyclic ∨
          ∃ order : Fin (n + 3) ≃ ↥cover,
            (forcedNeighbors cover).comap order = cycleGraph (n + 3))

private def threeRows : Finset (Finset (Fin 2)) := {∅, {0}, {1}}

private theorem reject_false : ¬ arena.Law rejected := by
  intro law
  have size : threeRows.card = 0 + 3 := by decide +kernel
  have small : ∀ g : ↥(groups threeRows), ∃ b, (membershipSide threeRows g b).card ≤ 2 := by
    decide +kernel
  let order : Fin 3 ≃ ↥threeRows := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  have bound (g : ↥(groups threeRows)) : (changes (groupMember order) g).card ≤ 2 := by
    exact (Finset.card_le_univ _).trans (by simp)
  have hDegree := ((law threeRows size small).mp ⟨order, bound⟩).1
  exact hDegree (order 0)

def family : Registration arena (type_of% @grouped_two_change_order_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@grouped_two_change_order_iff, rejected, reject_false⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_false
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro eqn
    have impossible : (1 : ℕ) ≤ 0 := Eq.mp (congrFun eqn 0) le_rfl
    omega

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grouped_two_change_order_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.TwoChangeCoverOrder.grouped_two_change_order_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.TwoChangeCoverOrder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.TwoChangeCoverOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.TwoChangeCoverOrder
