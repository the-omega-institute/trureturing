import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hypergraphs.SteinerBurningFiveRoundBound
import Reg.Support.DependentFamily

/-! Burned cardinality as a function of the source list. -/

namespace Reg.D5.S3.Combinatorics.Hypergraphs.SteinerBurningFiveRoundBound

open _root_.D5.S3.Combinatorics.Hypergraphs.BoseTriplingBurningRefutation
open _root_.D5.S3.Combinatorics.Hypergraphs.SteinerBurningFiveRoundBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private def singletonSystem : Steiner (Fin 1) where
  complete a _ := a
  comm a b := Subsingleton.elim a b
  idem _ := rfl
  cancel a b := Subsingleton.elim a b

private def roundParameters := Σ A : Type, LinearOrder A × Steiner A

abbrev signature : Signature where
  Params := roundParameters
  State p := List p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p xs => (@burned p.1 p.2.1 p.2.2 ∅ xs).card)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 26) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} [order : LinearOrder A] (H : Steiner A) (xs : List A),
    xs.length ≤ 5 → R.readout () ⟨A, order, H⟩ xs ≤ 25

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ 26 ≤ 25) (h singletonSystem [] (by decide))

def sourceRegistration : Registration arena (type_of% @burned_card_le_twentyfive) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@burned_card_le_twentyfive, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, fun other h => (h (Subsingleton.elim other role)).elim, ?_, rejected_law⟩
      funext anchor
      exact nomatch anchor
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨⟨Fin 1, inferInstance, singletonSystem⟩, [], [0], ?_⟩
    change (burned singletonSystem ∅ []).card ≠ (burned singletonSystem ∅ [0]).card
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@burned_card_le_twentyfive) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hypergraphs.SteinerBurningFiveRoundBound.burned_card_le_twentyfive.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hypergraphs.SteinerBurningFiveRoundBound.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p xs => (@burned p.1 p.2.1 p.2.2 ∅ xs).card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hypergraphs.SteinerBurningFiveRoundBound
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Hypergraphs.SteinerBurningFiveRoundBound
