import D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Available middle vertices and encoded source words in the dual graph reduction. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev GraphParameters :=
  Σ n : ℕ, Σ m : ℕ, Σ F : Formula n m, Σ _ : Vertex F, Vertex F

abbrev graphSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature GraphParameters
    (fun q => Finset (Vertex q.2.2.1)) (fun _ => ℕ)

def graphActual : Realization graphSignature :=
  realize graphSignature (fun _ ⟨_, _, F, a, b⟩ X => (commonOutside (G F) X a b).card)
    (fun i => nomatch i)

private def graphRejected : Realization graphSignature :=
  realize graphSignature (fun _ _ _ => 0) (fun i => nomatch i)

abbrev graphArena : Arena where
  signature := graphSignature
  Law R := ∀ {n m : ℕ} (F : Formula n m), Normalized F → 3 ≤ n →
    (∀ a b (X : Finset (Vertex F)) f, a ≠ b → ¬ (G F).Adj a b →
      (ShortestClear (G F) X f a b ↔ f + 1 ≤ R.readout () ⟨n, m, F, a, b⟩ X)) ∧
    matrixLength F ≤ 36 * (n + m + 20) ^ 6 ∧
    N F ≤ 4 * (n + m + 20) ^ 3 ∧
    N F + 2 * m * u n + 6 * m = 2 * n * d n m + 3 * m * p n m + (D n m + 2) ∧
    (G F).Connected ∧ (G F).ediam = 2 ∧
    k F = N F - 2 * d n m ∧ 1 ≤ k F ∧ k F < maxCodegree F ∧
    CodegreeExtrema F (k F) (maxCodegree F) ∧
    ((∃ s : Fin n → Bool, ∀ c, Satisfies F s c) ↔
      ∃ X : Finset (Vertex F), DualShortest (G F) X (k F))

private theorem nonedge_with_available_neighbor :
    ∃ (F : Formula 3 0) (a b : Vertex F), Normalized F ∧
      a ≠ b ∧ ¬ (G F).Adj a b ∧ 1 ≤ (commonOutside (G F) ∅ a b).card := by
  let F : Formula 3 0 := fun c => Fin.elim0 c
  have hF : Normalized F := fun c => Fin.elim0 c
  obtain ⟨_, _, _, _, _, _, _, hk, _, he, _⟩ := constructor_correct F hF (by decide)
  obtain ⟨a, b, hne, hna, hcard⟩ := he.2.1
  refine ⟨F, a, b, hF, hne, hna, ?_⟩
  change 1 ≤ Codegree F a b
  rw [hcard]
  exact hk

private theorem graphRejected_law : ¬ graphArena.Law graphRejected := by
  intro h
  obtain ⟨F, a, b, hF, hne, hna, hpos⟩ := nonedge_with_available_neighbor
  have hpath := ((constructor_correct F hF le_rfl).1 a b ∅ 0 hne hna).mpr hpos
  exact (by decide : ¬ 0 + 1 ≤ 0) (((h F hF le_rfl).1 a b ∅ 0 hne hna).mp hpath)

private theorem graph_depends : ObservationalDependence graphSignature graphActual := by
  intro role
  cases role
  obtain ⟨F, a, b, _, _, _, hpos⟩ := nonedge_with_available_neighbor
  refine ⟨⟨3, 0, F, a, b⟩, ∅, Finset.univ, ?_⟩
  intro h
  have hzero : (commonOutside (G F) Finset.univ a b).card = 0 := by simp [commonOutside]
  change (commonOutside (G F) ∅ a b).card = _ at h
  exact (by decide : ¬ 1 ≤ 0) (h.trans hzero ▸ hpos)

def graphSource : Registration graphArena (type_of% (@constructor_correct)) where
  actual := graphActual
  bridge := Iff.rfl
  variation := ⟨@constructor_correct, graphRejected, graphRejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity graphArena.Law graphActual
    graphRejected graphRejected_law
  dependence := graph_depends

def graphRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@constructor_correct) (Realization graphSignature) Unit Unit where
  unitName := Lean.Name.str ``constructor_correct "__information_unit"
  realizationName := ``graphSource
  realizationSource := none
  generated := false
  arena := .source ⟨graphArena⟩
  objectArena := .source ⟨graphArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source graphArena ⟨graphSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize graphSignature
    (fun _ ⟨_, _, F, a, b⟩ X => (commonOutside (G F) X a b).card) (fun i => nomatch i))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction
    definition := none
    coordinates := #[0, 1, 2, 5, 6]
    readouts := #[{
      -- Select the available-neighbor count on the right of the path equivalence.
      path := #["body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open ExactThree

abbrev wordSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => CNF) (fun _ => List Bool)

def wordActual : Realization wordSignature :=
  realize wordSignature (fun _ _ f => encode f) (fun i => nomatch i)

private def wordRejected : Realization wordSignature :=
  realize wordSignature (fun _ _ _ => []) (fun i => nomatch i)

abbrev wordArena : Arena where
  signature := wordSignature
  Law R := ∀ w, Language w ↔ ∃ f : CNF, R.readout () () f = w ∧
    ∃ hf : WellFormed f, ∃ X : Finset (Vertex (formula hf)),
      DualShortest (G (formula hf)) X (k (formula hf))

private theorem wordRejected_law : ¬ wordArena.Law wordRejected := by
  intro h
  have hsat : Language (encode []) :=
    ⟨[], rfl, by simp [WellFormed], fun _ => false, by simp⟩
  obtain ⟨_, hword, _⟩ := (h (encode [])).mp hsat
  exact (by decide : ([] : List Bool) ≠ encode []) hword

private theorem word_depends : ObservationalDependence wordSignature wordActual := by
  intro role
  cases role
  exact ⟨(), [], [[(0, false), (1, false), (2, false)]], by decide⟩

def wordSource : Registration wordArena (type_of% (@encoded_exact_three_iff_dual)) where
  actual := wordActual
  bridge := Iff.rfl
  variation := ⟨encoded_exact_three_iff_dual, wordRejected, wordRejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity wordArena.Law wordActual
    wordRejected wordRejected_law
  dependence := word_depends

def wordRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@encoded_exact_three_iff_dual) (Realization wordSignature) Unit Unit where
  unitName := Lean.Name.str ``encoded_exact_three_iff_dual "__information_unit"
  realizationName := ``wordSource
  realizationSource := none
  generated := false
  arena := .source ⟨wordArena⟩
  objectArena := .source ⟨wordArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source wordArena ⟨wordSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize wordSignature (fun _ _ f => encode f) (fun i => nomatch i))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Select the source encoding in the graph side of the word equivalence.
      path := #["body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction
