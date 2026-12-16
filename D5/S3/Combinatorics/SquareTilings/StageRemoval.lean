/- GID: D5/S3/Combinatorics/SquareTilings/StageRemoval
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage removal for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageBlockers
import D5.S3.Combinatorics.SquareTilings.StageMarkCounts

/-! Develop stage removal for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

def edgeNeighbors (vertices : Fin n → Finset V) (edge : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun f => f ≠ edge ∧ ((vertices edge) ∩ (vertices f)).Nonempty

theorem edgeNeighbors_irrefl (vertices : Fin n → Finset V) (edge : Fin n) :
    edge ∉ edgeNeighbors vertices edge := by
  simp [edgeNeighbors]

theorem edgeNeighbors_symm (vertices : Fin n → Finset V) (edge f : Fin n) :
    f ∈ edgeNeighbors vertices edge ↔ edge ∈ edgeNeighbors vertices f := by
  simp only [edgeNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ne_comm, Finset.inter_comm]

theorem edgeNeighbors_card_le (vertices : Fin n → Finset V) (edge : Fin n)
    (degree : ℕ) (hsize : ∀ f, (vertices f).card = 4)
    (hdegree : ∀ v, (star vertices v).card ≤ degree) :
    (edgeNeighbors vertices edge).card ≤ 4 * degree := by
  have hSub : edgeNeighbors vertices edge ⊆ (vertices edge).biUnion (star vertices) := by
    intro f hf
    obtain ⟨_, _, u, hu⟩ := Finset.mem_filter.mp hf
    obtain ⟨he, huf⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_biUnion.mpr ⟨u, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf⟩⟩
  apply (Finset.card_le_card hSub).trans
  rw [← hsize edge]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun v _ => hdegree v

def markedEdges (marks : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun edge => marks edge = true

noncomputable def isolatedEdges (vertices : Fin n → Finset V) (marks : Fin n → Bool) :
    Finset (Fin n) :=
  open Classical in (markedEdges marks).filter fun edge =>
    ¬ ∃ f ∈ edgeNeighbors vertices edge, marks f = true

theorem isolatedEdges_pairwise (vertices : Fin n → Finset V) (marks : Fin n → Bool) :
    ((isolatedEdges vertices marks : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint vertices := by
  intro edge he f hf hne
  have hOne := (Finset.mem_filter.mp he).2
  have hTwo := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
  apply Finset.disjoint_left.mpr
  intro u hU hV
  exact hOne ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne, u,
    Finset.mem_inter.mpr ⟨hU, hV⟩⟩, hTwo⟩

noncomputable def removedVertices (vertices : Fin n → Finset V) (marks : Fin n → Bool) :
    Finset V :=
  (markedEdges marks).biUnion vertices

theorem removedVertices_card (vertices : Fin n → Finset V) (marks : Fin n → Bool)
    (hsize : ∀ f, (vertices f).card = 4) :
    4 * (isolatedEdges vertices marks).card ≤ (removedVertices vertices marks).card ∧
    (removedVertices vertices marks).card ≤ 4 * (markedEdges marks).card := by
  have hSub : (isolatedEdges vertices marks).biUnion vertices ⊆ removedVertices vertices marks := by
    intro u hu
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨e, (Finset.mem_filter.mp he).1, hve⟩
  have hIso : ((isolatedEdges vertices marks).biUnion vertices).card =
      4 * (isolatedEdges vertices marks).card := by
    rw [Finset.card_biUnion (isolatedEdges_pairwise vertices marks)]
    simp [hsize, Nat.mul_comm]
  exact ⟨hIso ▸ Finset.card_le_card hSub, by
    simpa [removedVertices, Nat.mul_comm] using Finset.card_biUnion_le_card_mul (markedEdges marks) vertices 4
      (fun f _ => (hsize f).le)⟩

private theorem markIndicator_sum_eq_card (event : Fin n → Prop) [DecidablePred event] :
    ∑ edge, markIndicator (event edge) = ((Finset.univ.filter event).card : ℝ) := by
  have hEq : ∑ edge, markIndicator (event edge) =
      ∑ edge, if event edge then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro edge _
    unfold markIndicator
    by_cases h : event edge <;> simp [h]
  rw [hEq, ← Finset.sum_filter]
  simp

theorem markedCount_eq_card (marks : Fin n → Bool) :
    markedCount marks = ((markedEdges marks).card : ℝ) :=
  markIndicator_sum_eq_card (fun edge => marks edge = true)

theorem isolatedEdges_eq_count (vertices : Fin n → Finset V) (marks : Fin n → Bool) :
    ((isolatedEdges vertices marks).card : ℝ) + collisionCount (edgeNeighbors vertices) marks =
      markedCount marks := by
  classical
  unfold collisionCount
  rw [markIndicator_sum_eq_card, markedCount_eq_card, ← Nat.cast_add]
  congr 1
  have hCollisions : Finset.univ.filter (collides (edgeNeighbors vertices) marks) =
      (markedEdges marks).filter (fun edge => ∃ f ∈ edgeNeighbors vertices edge, marks f = true) := by
    ext edge
    simp [collides, markedEdges]
  rw [hCollisions]
  simpa only [isolatedEdges, add_comm] using Finset.card_filter_add_card_filter_not
    (s := markedEdges marks) (fun edge => ∃ f ∈ edgeNeighbors vertices edge, marks f = true)

end GKWSquareStage

end GKW
