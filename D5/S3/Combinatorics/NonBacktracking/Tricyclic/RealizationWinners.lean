/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners
   generality: E
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graph attainment of the certified tricyclic maxima. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Realization
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Hub
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.SmallOrders

/-! Attainment of the rational optimization certificates by actual simple subdivisions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

/-- The large-order maximizing graph, with unit bridge lengths and the canonical
balanced triple of cycle lengths. -/
abbrev largeGraph (m : ℕ) (hm : 12 ≤ m) :
    SimpleGraph (RealizedVertex hub (largeWitness m)) :=
  realization hub (largeWitness m) (admissible_of_base_le _ _ (largeWitness_spec m hm).1)

/-- Each large-order certified value is attained by a connected simple tricyclic graph. -/
theorem large_graph_spec (m : ℕ) (hm : 12 ≤ m) :
    (largeGraph m hm).Connected ∧
      (∀ v, 2 ≤ (largeGraph m hm).degree v) ∧
      Fintype.card (RealizedVertex hub (largeWitness m)) + 2 = m ∧
      (largeGraph m hm).edgeFinset.card = m ∧
      ExpandedChain.dartKemeny (largeGraph m hm) =
        ((hubMaximum m / (2 * (m : ℚ)) - 1/2 : ℚ) : ℝ) := by
  obtain ⟨hbase, htotal, hvalue⟩ := largeWitness_spec m hm
  have hx := admissible_of_base_le hub (largeWitness m) hbase
  refine ⟨realization_connected hx, realization_min_degree hx, ?_, ?_, ?_⟩
  · rw [realization_vertex_count hx, htotal]
  · change (realization hub (largeWitness m) hx).edgeFinset.card = m
    rw [realization_edge_count hx, htotal]
  · have h := realization_kemeny hx
    rw [htotal, hvalue] at h
    push_cast
    unfold largeGraph
    linarith

/-- The six small-order maximizing subdivisions, from order four through order nine. -/
abbrev smallGraph (k : Fin 6) :
    SimpleGraph (RealizedVertex (smallCore k) (smallWitness k)) :=
  realization (smallCore k) (smallWitness k)
    (admissible_of_base_le _ _ (smallWitness_spec k).1)

/-- The certified small-order values are attained by the listed simple graphs. -/
theorem small_graph_spec (k : Fin 6) :
    (smallGraph k).Connected ∧
      (∀ v, 2 ≤ (smallGraph k).degree v) ∧
      Fintype.card (RealizedVertex (smallCore k) (smallWitness k)) = k.val + 4 ∧
      (smallGraph k).edgeFinset.card = k.val + 6 ∧
      ExpandedChain.dartKemeny (smallGraph k) = (smallMaximum k : ℝ) := by
  obtain ⟨hbase, htotal, hvalue, _⟩ := smallWitness_spec k
  have hx := admissible_of_base_le (smallCore k) (smallWitness k) hbase
  refine ⟨realization_connected hx, realization_min_degree hx, ?_, ?_, ?_⟩
  · have h := realization_vertex_count hx
    rw [htotal] at h
    omega
  · change (realization (smallCore k) (smallWitness k) hx).edgeFinset.card = k.val + 6
    rw [realization_edge_count hx, htotal]
  · have h := realization_kemeny hx
    rw [htotal, hvalue] at h
    unfold smallMaximum
    push_cast at h ⊢
    unfold smallGraph
    linarith

/-- The exact directed-edge Kemeny constants of the six realizing graphs. -/
theorem small_graph_values (k : Fin 6) :
    ExpandedChain.dartKemeny (smallGraph k) =
      (((![133 / 12, 2741 / 210, 769 / 48, 302 / 15, 1151 / 50, 611 / 22] :
        Fin 6 → ℚ) k) : ℝ) := by
  rw [(small_graph_spec k).2.2.2.2, smallMaximum_table]

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
