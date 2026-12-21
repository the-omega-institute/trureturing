/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construct a graph from nine-point copies and blocks and identify the exact apex-block distinguishers. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

@[expose] public section

set_option autoImplicit false

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
open D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin (completeJoin)

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph

/-- The nine-point basis gadget. -/
abbrev Point := Fin 3 × Fin 3

def basisGraph : SimpleGraph Point where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

instance : DecidableRel basisGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ x.2 ≠ y.2))

variable {ι β : Type*}

abbrev Old (ι : Type*) := ι × Point
abbrev Vertex (ι β : Type*) := Old ι ⊕ β

variable [DecidableEq ι] [DecidableEq β]

def base (blocks : β → Finset (Old ι)) : SimpleGraph (Vertex ι β) where
  Adj x y := match x, y with
    | .inl p, .inl q => p.1 ≠ q.1 ∨ basisGraph.Adj p.2 q.2
    | .inl p, .inr b => p ∉ blocks b
    | .inr b, .inl p => p ∉ blocks b
    | .inr b, .inr c => b ≠ c
  symm := ⟨by
    rintro (p | b) (q | c) h
    · exact h.elim (Or.inl ∘ Ne.symm) (Or.inr ∘ basisGraph.adj_symm)
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (p | b) h
    · exact h.elim (fun hp => hp rfl) basisGraph.irrefl
    · exact h rfl⟩

variable (blocks : β → Finset (Old ι))

instance : DecidableRel (base blocks).Adj
  | .inl p, .inl q => inferInstanceAs (Decidable (p.1 ≠ q.1 ∨ basisGraph.Adj p.2 q.2))
  | .inl p, .inr b => inferInstanceAs (Decidable (p ∉ blocks b))
  | .inr b, .inl p => inferInstanceAs (Decidable (p ∉ blocks b))
  | .inr b, .inr c => inferInstanceAs (Decidable (b ≠ c))

omit [DecidableEq ι] [DecidableEq β] in
@[simp] theorem base_adj_old_old (p q : Old ι) :
    (base blocks).Adj (.inl p) (.inl q) ↔ p.1 ≠ q.1 ∨ basisGraph.Adj p.2 q.2 := Iff.rfl

omit [DecidableEq ι] [DecidableEq β] in
@[simp] theorem base_adj_old_block (p : Old ι) (b : β) :
    (base blocks).Adj (.inl p) (.inr b) ↔ p ∉ blocks b := Iff.rfl

omit [DecidableEq ι] [DecidableEq β] in
@[simp] theorem base_adj_block_old (b : β) (p : Old ι) :
    (base blocks).Adj (.inr b) (.inl p) ↔ p ∉ blocks b := Iff.rfl

omit [DecidableEq ι] [DecidableEq β] in
@[simp] theorem base_adj_block_block (b c : β) :
    (base blocks).Adj (.inr b) (.inr c) ↔ b ≠ c := Iff.rfl

def basisEmbedding : Old ι ↪ Vertex ι β := ⟨Sum.inl, Sum.inl_injective⟩

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp] theorem join_dist_old (z x : V) :
    adjDistance (joinOne G) (some z) (some x) = adjDistance G z x := by
  simp [adjDistance, joinOne, completeJoin, completeBipartiteGraph]

@[simp] private theorem join_dist_apex_old (x : V) :
    adjDistance (joinOne G) none (some x) = 1 := by
  simp [adjDistance, joinOne, completeJoin, completeBipartiteGraph]

@[simp] theorem join_dist_old_apex (x : V) :
    adjDistance (joinOne G) (some x) none = 1 := by
  simp [adjDistance, joinOne, completeJoin, completeBipartiteGraph]

@[simp] private theorem join_dist_apex_apex : adjDistance (joinOne G) none none = 0 := by
  simp [adjDistance]

theorem exact_distinguishers_subset [Fintype V] {x y : V} (hxy : x ≠ y)
    (hsix : (distinguishers G Finset.univ x y).card = 6)
    {T : Finset V} (hT : Generator G 6 T) :
    distinguishers G Finset.univ x y ⊆ T := by
  have hsub : distinguishers G T x y ⊆ distinguishers G Finset.univ x y :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hle := hT x y hxy
  rw [← hsix] at hle
  rw [← Finset.eq_of_subset_of_card_le hsub hle]
  exact Finset.filter_subset _ _

def apexBlockDistinguishers (b : β) : Finset (Option (Vertex ι β)) :=
  insert none (insert (some (.inr b))
    ((blocks b).map (basisEmbedding.trans Function.Embedding.some)))

variable [Fintype ι] [Fintype β]

private theorem apex_block_exact (b : β) :
    distinguishers (joinOne (base blocks)) Finset.univ none (some (.inr b)) =
      apexBlockDistinguishers blocks b := by
  ext z
  rcases z with _ | (p | c)
  · simp [distinguishers, apexBlockDistinguishers]
  · simp only [distinguishers, Finset.mem_filter, Finset.mem_univ, true_and,
      join_dist_old_apex, join_dist_old]
    by_cases hp : p ∈ blocks b <;> simp [apexBlockDistinguishers, basisEmbedding, adjDistance, hp]
  · simp only [distinguishers, Finset.mem_filter, Finset.mem_univ, true_and,
      join_dist_old_apex, join_dist_old]
    by_cases hc : c = b <;> simp [apexBlockDistinguishers, basisEmbedding, adjDistance, hc]

private theorem apex_block_six (blockCard : ∀ b, (blocks b).card = 4) (b : β) :
    (distinguishers (joinOne (base blocks)) Finset.univ none (some (.inr b))).card = 6 := by
  rw [apex_block_exact, apexBlockDistinguishers, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_map, blockCard]
  · simp [basisEmbedding]
  · simp [basisEmbedding]

theorem apex_block_forces_all (blockCard : ∀ b, (blocks b).card = 4) (b : β)
    {T : Finset (Option (Vertex ι β))}
    (hT : Generator (joinOne (base blocks)) 6 T) :
    apexBlockDistinguishers blocks b ⊆ T := by
  rw [← apex_block_exact]
  exact exact_distinguishers_subset _ (by simp) (apex_block_six blocks blockCard b) hT

theorem apex_block_forces_block (blockCard : ∀ b, (blocks b).card = 4) (b : β)
    {T : Finset (Option (Vertex ι β))}
    (hT : Generator (joinOne (base blocks)) 6 T) : some (.inr b) ∈ T :=
  apex_block_forces_all blocks blockCard b hT
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph
