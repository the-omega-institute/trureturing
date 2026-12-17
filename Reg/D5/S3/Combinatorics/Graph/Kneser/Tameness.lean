import D5.S3.Combinatorics.Graph.Kneser.Tameness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.Tameness
open _root_.D5.S3.Combinatorics.Graph.Kneser
open _root_.D5.S3.Combinatorics.Graph.Kneser.MatchingLayers
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ k n => width n k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨7, 15, 16, by change width 15 7 ≠ width 16 7; decide⟩

private theorem positive_admissible : 2 * 7 + 1 ≤ 15 ∧ 15 ≤ 3 * 7 - 2 := by decide
private theorem negative_admissible : 2 * 7 + 1 ≤ 16 ∧ 16 ≤ 3 * 7 - 2 := by decide

namespace tame

def arena : Arena where
  signature := signature
  Law R := ∀ {n k : ℕ} (hmin : 2 * k + 1 ≤ n) (hmax : n ≤ 3 * k - 2),
    (∀ A B : Vertex n k, A ≠ B → TameAt (graph (by omega : 0 < k)) A B) ↔
      R.readout () k n = 1 ∨ (width n k = 2 ∧ k % 4 ≠ 3)

private theorem positive :
    ∀ A B : Vertex 15 7, A ≠ B → TameAt (graph (by decide : 0 < 7)) A B :=
  (kneser_tame_iff positive_admissible.1 positive_admissible.2).mpr (by decide)

private theorem negative :
    ¬ (∀ A B : Vertex 16 7, A ≠ B → TameAt (graph (by decide : 0 < 7)) A B) :=
  fun h => (by decide : ¬ (width 16 7 = 1 ∨ (width 16 7 = 2 ∧ 7 % 4 ≠ 3)))
    ((kneser_tame_iff negative_admissible.1 negative_admissible.2).mp h)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact negative ((h negative_admissible.1 negative_admissible.2).mpr (Or.inl rfl))

def family : Registration arena (type_of% (@kneser_tame_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kneser_tame_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@kneser_tame_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Kneser.kneser_tame_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Kneser.Tameness.tame.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k n => width n k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.Tameness
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end tame

namespace strong

def arena : Arena where
  signature := signature
  Law R := ∀ {n k : ℕ} (hmin : 2 * k + 1 ≤ n) (hmax : n ≤ 3 * k - 2),
    (∀ A B : Vertex n k, A ≠ B → StronglyTameAt (graph (by omega : 0 < k)) A B) ↔
      R.readout () k n = 1 ∨ (width n k = 2 ∧ k % 4 ≠ 3)

private theorem positive :
    ∀ A B : Vertex 15 7, A ≠ B → StronglyTameAt (graph (by decide : 0 < 7)) A B :=
  (kneser_stronglyTame_iff positive_admissible.1 positive_admissible.2).mpr (by decide)

private theorem negative :
    ¬ (∀ A B : Vertex 16 7, A ≠ B → StronglyTameAt (graph (by decide : 0 < 7)) A B) :=
  fun h => (by decide : ¬ (width 16 7 = 1 ∨ (width 16 7 = 2 ∧ 7 % 4 ≠ 3)))
    ((kneser_stronglyTame_iff negative_admissible.1 negative_admissible.2).mp h)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact negative ((h negative_admissible.1 negative_admissible.2).mpr (Or.inl rfl))

def family : Registration arena (type_of% (@kneser_stronglyTame_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kneser_stronglyTame_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@kneser_stronglyTame_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Kneser.kneser_stronglyTame_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Kneser.Tameness.strong.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k n => width n k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.Tameness
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end strong

end
end Reg.D5.S3.Combinatorics.Graph.Kneser.Tameness
