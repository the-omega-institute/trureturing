/- GID: D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/PrizmicOrder42
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order-42 minimizer existence and the conditional Question 7.1 finite row. -/

import D5.S3.Combinatorics.Graph.Distances.PrizmicOrder42Witness

/-! The order-42 instance of Prizmic's Question 7.1. -/

open SimpleGraph
open scoped Classical

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.PrizmicOrder42

/-- A global Wiener minimizer over connected cubic graphs on forty-two vertices. -/
def IsWienerMinimizer (G : SimpleGraph Vertex) : Prop :=
  InClass G ∧ ∀ H : SimpleGraph Vertex, InClass H → wiener G ≤ wiener H

/-- Every global Wiener minimizer in this class has diameter at most six. -/
theorem diam_le_six_of_isWienerMinimizer {G : SimpleGraph Vertex} (hG : IsWienerMinimizer G) :
    G.diam ≤ 6 := by
  by_contra! h
  have hLower := wiener_ge_2787_of_diam_ge_seven hG.1.2 (by omega)
  have hUpper := hG.2 witness witness_in_class
  rw [witness_wiener] at hUpper
  omega

private theorem exists_wiener_value : ∃ w : ℕ, ∃ G, InClass G ∧ wiener G = w :=
  ⟨wiener witness, witness, witness_in_class, rfl⟩

/-- The registered order-42 event: a global minimum is attained at diameter at most six. -/
theorem exists_wiener_minimizer_diam_le_six :
    ∃ G : SimpleGraph Vertex, IsWienerMinimizer G ∧ G.diam ≤ 6 := by
  obtain ⟨G, hG, hW⟩ := Nat.find_spec exists_wiener_value
  have hmin : IsWienerMinimizer G := ⟨hG, fun H hH => by
    rw [hW]
    exact Nat.find_min' exists_wiener_value ⟨H, hH, rfl⟩⟩
  exact ⟨G, hmin, diam_le_six_of_isWienerMinimizer hmin⟩

private theorem exists_diameter : ∃ d : ℕ, ∃ G, InClass G ∧ G.diam = d :=
  ⟨5, witness, witness_in_class, witness_diam⟩

/-- The minimum possible diameter in the class of connected cubic graphs on forty-two vertices. -/
noncomputable def minimumDiameter : ℕ := Nat.find exists_diameter

/-- If diameter four is excluded in this class, its smallest attainable diameter is five. -/
theorem minimumDiameter_eq_five
    (no_diam_four : ∀ G : SimpleGraph Vertex, InClass G → G.diam ≠ 4) :
    minimumDiameter = 5 := by
  apply le_antisymm
  · exact Nat.find_min' exists_diameter ⟨witness, witness_in_class, witness_diam⟩
  · obtain ⟨G, hG, hD⟩ : ∃ G, InClass G ∧ G.diam = minimumDiameter :=
      Nat.find_spec exists_diameter
    rw [← hD]
    have hLower := four_le_diam hG
    have hNe := no_diam_four G hG
    omega

/-- The order-42 instance of Question 7.1, given the diameter-four exclusion for this class. -/
theorem question_7_1_order42
    (no_diam_four : ∀ G : SimpleGraph Vertex, InClass G → G.diam ≠ 4) :
    ∃ G : SimpleGraph Vertex, IsWienerMinimizer G ∧ G.diam ≤ minimumDiameter + 1 := by
  rw [minimumDiameter_eq_five no_diam_four]
  exact exists_wiener_minimizer_diam_le_six

end D5.S3.Combinatorics.Graph.Distances.PrizmicOrder42
