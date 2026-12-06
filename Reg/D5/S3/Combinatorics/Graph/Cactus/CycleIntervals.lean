import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.Cactus.CycleIntervals

set_option autoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Cactus.CycleIntervals
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Graph.Cactus.CycleIntervals

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ m => 1 + (m + 3).choose 2) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law S := ∀ {m : ℕ} (a : Fin (m + 3)),
    Nat.card (MarkedCycleSets {a}) = S.readout () () m

private theorem zeroFails : ¬ arena.Law zero := by
  intro h
  have hbad := h (m := 0) (0 : Fin 3)
  rw [card_cycle_singleton] at hbad
  change 1 + (0 + 3).choose 2 = 0 at hbad
  omega

def singletonFamily : Registration arena (type_of% @card_cycle_singleton) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨card_cycle_singleton, zero, zeroFails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨zero, fun other h => (h (Subsingleton.elim other role)).elim, rfl, zeroFails⟩
    · exact fun role => nomatch role
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    change 1 + (0 + 3).choose 2 ≠ 1 + (1 + 3).choose 2
    decide

def singletonRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@card_cycle_singleton) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleIntervals.singletonUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleIntervals.singletonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨singletonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => 1 + (m + 3).choose 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Cactus.CycleIntervals
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Cactus.CycleIntervals
