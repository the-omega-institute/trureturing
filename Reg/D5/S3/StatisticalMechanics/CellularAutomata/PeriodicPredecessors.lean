import D5.S3.StatisticalMechanics.CellularAutomata.PeriodicPredecessors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.PeriodicPredecessors

open _root_.D5.S3.StatisticalMechanics.CellularAutomata.PeriodicPredecessors
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Rule110PeriodicColumns (next prev)
open LeanInformationAudit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Nat
    (fun n => Fin (n + 1)) (fun n => Fin (n + 1))

private def actual : Realization signature :=
  realize signature (fun _ _ i => next i) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Alphabet : Type} {n : Nat}
    (rule : Alphabet → Alphabet → Alphabet → Alphabet) (target : Fin (n + 1) → Alphabet),
    let successor := fun (i : Fin (n + 1)) => R.readout () n i
    (∃ source : Fin (n + 1) → Alphabet, ∀ i,
      rule (source (prev i)) (source i) (source (next i)) = target i) ↔
    (∃ vertex : Fin (n + 1) → Alphabet × Alphabet, ∀ i,
      (vertex i).2 = (vertex (successor i)).1 ∧
      rule (vertex i).1 (vertex i).2 (vertex (successor i)).2 = target i)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let target (i : Fin 2) := i == 0
  have hasPredecessor : ∃ source : Fin 2 → Bool, ∀ i, source (next i) = target i := by
    refine ⟨fun i => i == 1, ?_⟩
    decide
  obtain ⟨vertex, edge⟩ := (law (fun _ _ r => r) target).mp hasPredecessor
  have edgeZero := (edge 0).2
  have edgeOne := (edge 1).2
  change (vertex 0).2 = true at edgeZero
  change (vertex 0).2 = false at edgeOne
  exact Bool.false_ne_true (edgeOne.symm.trans edgeZero)

def family : Registration arena (type_of% @predecessor_iff_labeled_closed_walk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@predecessor_iff_labeled_closed_walk, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    exact ⟨1, 0, 1, by decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@predecessor_iff_labeled_closed_walk) (Realization signature) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.CellularAutomata.PeriodicPredecessors.predecessor_iff_labeled_closed_walk.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.PeriodicPredecessors.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => next i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.PeriodicPredecessors
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.PeriodicPredecessors
