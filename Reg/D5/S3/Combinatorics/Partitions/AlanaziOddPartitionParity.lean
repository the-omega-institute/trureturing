import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Partitions.AlanaziOddPartitionParity
import Reg.Support.DependentFamily

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open AlanaziOdd LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Partitions.AlanaziOddPartitionParity
noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def card (p n : ℕ) : ℕ :=
  Nat.card {q : Nat.Partition n // PublishedFamily p q}

private def parity (role : Bool) : ℕ := if role then 0 else 1

def actual : Realization signature :=
  realize signature
    (fun
      | false, _, n => Nat.card {q : Nat.Partition n // PublishedFamily 1 q}
      | true, _, n => Nat.card {q : Nat.Partition n // PublishedFamily 0 q})
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n : ℕ), Odd n → 15 < n →
    r.readout false () n < r.readout true () n

def collapsed (changed : Bool) : Realization signature :=
  realize signature (fun role _ n => card (parity (if role = changed then !role else role)) n)
    (fun e => nomatch e)

private theorem collapsed_fails (changed : Bool) : ¬ arena.Law (collapsed changed) := by
  intro law
  have h := law 17 (by decide) (by decide)
  cases changed <;> exact lt_irrefl _ h

private theorem card_zero (p : ℕ) : card p 0 = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun q => ?_⟩
  obtain ⟨a, ha, _⟩ := q.property.2.2.1
  have hpos := q.val.parts_pos ha
  have hle : a ≤ 0 := Nat.Partition.le_of_mem_parts ha
  omega

private theorem even_positive : 0 < card 0 2 := by
  refine Nat.card_pos_iff.mpr ⟨?_, inferInstance⟩
  refine ⟨⟨Nat.Partition.indiscrete 2, ?_⟩⟩
  simp [PublishedFamily]
  exact (Multiset.nodup_singleton _).filter _

private theorem odd_positive : 0 < card 1 3 := by
  refine Nat.card_pos_iff.mpr ⟨?_, inferInstance⟩
  refine ⟨⟨Nat.Partition.indiscrete 3, ?_⟩⟩
  simp [PublishedFamily]
  exact (Multiset.nodup_singleton _).filter _

def family : Registration arena (type_of% @published) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨published, collapsed false, collapsed_fails false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨collapsed role, ?_, rfl, collapsed_fails role⟩
      intro other hne
      change Bool at role other
      funext u n
      change _ = card (parity (if other = role then !other else other)) n
      rw [ite_eq_right hne]
      cases other <;> rfl
    · intro anchor
      exact nomatch anchor
  dependence := by
    change ObservationalDependence signature actual
    intro role
    change Bool at role
    cases role
    · exact ⟨(), 3, 0, fun h => odd_positive.ne' (h.trans (card_zero 1))⟩
    · exact ⟨(), 2, 0, fun h => even_positive.ne' (h.trans (card_zero 0))⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@published) (type_of% (realize signature actual.readout actual.anchor))
    Unit Unit where
  unitName := `AlanaziOdd.published.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.AlanaziOddPartitionParity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.AlanaziOddPartitionParity
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := none, booleanPredicate := false },
      { path := #["body", "body", "body", "fn", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Partitions.AlanaziOddPartitionParity
