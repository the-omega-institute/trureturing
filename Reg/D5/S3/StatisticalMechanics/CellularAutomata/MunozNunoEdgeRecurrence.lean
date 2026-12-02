import LeanInformationAuditInterface.Contract.Registration
import D5.S3.StatisticalMechanics.CellularAutomata.MunozNunoEdgeRecurrence
import Reg.Support.DependentFamily

/-!
# Dependence of the synchronous support rule on the input configuration
-/

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.MunozNunoEdgeRecurrence

open _root_.MunozNuno
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature where
  Params := ℕ
  State := Config
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := Config
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ n _ => consensus n false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law a := ∀ {n : ℕ}, 3 ≤ n + 1 → ∀ {r : ℝ}, 0 < r → r < 1 →
    (∀ x y : Config n, 0 < transition r (a.readout () n x) y ↔ Edge x y) ∧
    (∀ x y : Config n, 0 ≤ transition r x y) ∧
    (∀ x : Config n, (∑ y : Config n, transition r x y) = 1) ∧
    (∀ (b : Bool) (x : Config n), 0 < transition r (consensus n b) x) ∧
    (∀ (x : Config n) (b : Bool), PositiveReach r x (consensus n b) ↔ ¬ Frozen x) ∧
    (∀ x : Config n, Absorbing r x ↔ 4 ∣ n + 1 ∧ ∃! s : Fin 4, x = rotation n s) ∧
    (4 ∣ n + 1 → ∀ C : Set (Config n), ClosedClass r C ↔ ∃! s : Fin 4, C = {rotation n s}) ∧
    (¬ 4 ∣ n + 1 → (∀ x y : Config n, PositiveReach r x y) ∧
      ∀ C : Set (Config n), ClosedClass r C ↔ C = Set.univ)

private theorem erased_law : ¬ arena.Law erased := by
  intro h
  have hL : 3 ≤ 3 + 1 := by decide
  have h₀ : 0 < (1 / 2 : ℝ) := by positivity
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hp := (all_ring_classification hL h₀ h₁).2.2.2.1 false (consensus 3 true)
  have he := (h hL h₀ h₁).1 (rotation 3 0) (consensus 3 true) |>.mp hp
  have ht : rotation 3 0 (prev 0) ≠ rotation 3 0 (next 0) := by decide
  have hne : consensus 3 true 0 ≠ rotation 3 0 0 := by decide
  exact hne (he 0 ht)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨3, consensus 3 false, consensus 3 true, ?_⟩
  intro h
  have h₀ := congrFun h 0
  exact Bool.noConfusion h₀

def source_registration : Registration arena (type_of% @all_ring_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@all_ring_classification, erased, erased_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erased, fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@all_ring_classification) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.MunozNunoEdgeRecurrence.unit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.CellularAutomata.MunozNunoEdgeRecurrence.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.MunozNunoEdgeRecurrence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body",
        "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.MunozNunoEdgeRecurrence
