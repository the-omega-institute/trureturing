import D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The one-omission star forcing set is the threshold in the double-star comparison. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor

open _root_.D5.S3.Combinatorics.Graph.DoubleStars
open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph

private abbrev comparisonSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Set Nat)

private def actual : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ a => {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * a + 2 + 1))) n})
    (fun e => nomatch e)

private def rejected : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def familyArena : Arena where
  signature := comparisonSignature
  Law R := ∀ a : Nat, 4 ≤ a →
    IsLeast (R.readout () () a) (3 * a + 5) ∧
    a + (2 * a + 2) + 2 < 3 * a + 5 ∧
    ∃ χ : TopEdgeLabeling (Fin (3 * a + 5)) (Fin 3),
      ¬ AffinePalette.HasCopy (AffinePalette.doubleStar a (2 * a + 2)) χ

private theorem rejected_fails : ¬ familyArena.Law rejected := by
  intro h
  exact (h 4 le_rfl).1.1

private theorem dependence : ObservationalDependence comparisonSignature actual := by
  intro _
  refine ⟨(), 4, 5, fun h => ?_⟩
  have he : AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin 11)) 17 =
      AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin 13)) 17 := congrFun h 17
  have positive : AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin 11)) 17 := (star_dominant_counterexamples 4 le_rfl).1.1
  have hmem : (17 : Nat) ∈ {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * 5 + 2 + 1))) n} := Eq.mp he positive
  have hmin := (star_dominant_counterexamples 5 (by decide)).1.2 hmem
  omega

def comparisonFamily : Registration familyArena (type_of% star_dominant_counterexamples) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨star_dominant_counterexamples, rejected, rejected_fails⟩
  sensitivity := sensitivity familyArena.Law actual rejected rejected_fails
  dependence := dependence

def comparisonRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    star_dominant_counterexamples (Realization comparisonSignature) Unit Unit where
  unitName := Lean.Name.str ``star_dominant_counterexamples "__information_unit"
  realizationName := ``comparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨familyArena⟩
  objectArena := .source ⟨familyArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source familyArena ⟨comparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature
    (fun _ _ a => {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * a + 2 + 1))) n}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev countSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Nat)

private def countArena : Arena where
  signature := countSignature
  Law R := ∀ (n q : Nat), 16 * q ≤ n →
    ∃ χ : TopEdgeLabeling (Fin n) (Fin 3), ∀ (c : Fin 3) (x y : Fin n),
      (χ.labelGraph c)ᶜ.Adj x y →
      ∃ W : Finset (Fin n), W.card = R.readout () () q ∧
        ∀ z ∈ W, (χ.labelGraph c).Adj x z ∧ (χ.labelGraph c).Adj y z

private def excessiveCount : Realization countSignature :=
  realize countSignature (fun _ _ _ => 17) (fun e => nomatch e)

private theorem excessiveCount_fails : ¬ countArena.Law excessiveCount := by
  intro h
  obtain ⟨χ, hχ⟩ := h 16 1 (by decide)
  have hne : (0 : Fin 16) ≠ 1 := by decide
  have eligible : ∃ c : Fin 3, (χ.labelGraph c)ᶜ.Adj (0 : Fin 16) 1 := by
    by_cases hzero : (χ.labelGraph (0 : Fin 3)).Adj 0 1
    · refine ⟨1, hne, ?_⟩
      intro hone
      obtain ⟨_, e₀⟩ := (TopEdgeLabeling.labelGraph_adj 0 1).mp hzero
      obtain ⟨_, e₁⟩ := (TopEdgeLabeling.labelGraph_adj 0 1).mp hone
      exact (show (0 : Fin 3) ≠ 1 by decide) (e₀.symm.trans e₁)
    · exact ⟨0, hne, hzero⟩
  obtain ⟨c, hc⟩ := eligible
  obtain ⟨W, hcard, _⟩ := hχ c 0 1 hc
  have hle := Finset.card_le_univ (s := W)
  change W.card = 17 at hcard
  simp [hcard] at hle

private def commonNeighborsFamily :
    Registration countArena (type_of% exists_coloring_common_neighbors) where
  actual := realize countSignature (fun _ _ q => 2 * q) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨exists_coloring_common_neighbors, excessiveCount, excessiveCount_fails⟩
  sensitivity := sensitivity countArena.Law _ excessiveCount excessiveCount_fails
  dependence := fun _ => ⟨(), (0 : Nat), (1 : Nat), by
    change 2 * (0 : Nat) ≠ 2 * 1
    decide⟩

def commonNeighborsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    exists_coloring_common_neighbors (Realization countSignature) Unit Unit where
  unitName := Lean.Name.str ``exists_coloring_common_neighbors "__information_unit"
  realizationName := ``commonNeighborsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source countArena ⟨commonNeighborsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ _ q => 2 * q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "body", "body",
        "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
