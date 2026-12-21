/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prove that the full join is feasible and its only six-adjacency generator is the full vertex set. -/

module

public import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BaseGenerator

@[expose] public section

set_option autoImplicit false

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem apex_distinguishers_univ (x : V) :
    distinguishers (joinOne G) Finset.univ none (some x) =
      (outside G Finset.univ x).insertNone := by
  ext z
  cases z with
  | none => simp [distinguishers, adjDistance, joinOne,
      D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin.completeJoin,
      completeBipartiteGraph]
  | some z =>
    simp only [distinguishers, Finset.mem_filter, Finset.mem_univ, true_and,
      join_dist_old_apex, join_dist_old, Finset.some_mem_insertNone, outside]
    by_cases heq : z = x
    · subst z
      simp [adjDistance]
    · by_cases hAdj : G.Adj z x <;> simp [adjDistance, heq, hAdj]

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]
variable (blocks : β → Finset (Old ι))

private theorem outside_old_subset (p : Old ι) :
    (copyOutside p).map basisEmbedding ⊆ outside (base blocks) Finset.univ (.inl p) := by
  intro z hz
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (mem_oldOutside_iff blocks q (.inl p)).mp hq⟩

private theorem outside_old_uncovered (p : Old ι) (h : ∀ b, p ∉ blocks b) :
    outside (base blocks) Finset.univ (.inl p) = (copyOutside p).map basisEmbedding := by
  apply Finset.Subset.antisymm _ (outside_old_subset blocks p)
  rintro (q | b) hz
  · refine Finset.mem_map.mpr ⟨q, ?_, rfl⟩
    exact (mem_oldOutside_iff blocks q (.inl p)).mpr (Finset.mem_filter.mp hz).2
  · exact False.elim ((Finset.mem_filter.mp hz).2 ((base_adj_block_old blocks b p).mpr (h b)))

private theorem outside_block (b : β) :
    outside (base blocks) Finset.univ (.inr b) =
      insert (.inr b) ((blocks b).map basisEmbedding) := by
  ext z
  rcases z with p | c
  · simp [outside, basisEmbedding]
  · simp [outside, basisEmbedding]

private theorem full_outside_five (blockCard : ∀ b, (blocks b).card = 4) (x : Vertex ι β) :
    5 ≤ (outside (base blocks) Finset.univ x).card := by
  cases x with
  | inl p =>
    have hle := Finset.card_le_card (outside_old_subset blocks p)
    rwa [Finset.card_map, copyOutside_five] at hle
  | inr b =>
    rw [outside_block, Finset.card_insert_of_notMem, Finset.card_map, blockCard]
    simp [basisEmbedding]

theorem join_univ_generator (blockCard : ∀ b, (blocks b).card = 4)
    (transversal : Transversal blocks) (packing : Packing blocks) :
    Generator (joinOne (base blocks)) 6 Finset.univ := by
  have huniv : (Finset.univ : Finset (Option (Vertex ι β))) =
      (Finset.univ : Finset (Vertex ι β)).insertNone := by
    ext z
    cases z <;> simp
  rw [huniv, generator_join_iff]
  refine ⟨?_, fun x => Nat.succ_le_succ (full_outside_five blocks blockCard x)⟩
  intro x y hxy
  exact (old_vertices_generator blocks blockCard transversal packing x y hxy).trans
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))

private theorem uncovered_apex_six (p : Old ι) (h : ∀ b, p ∉ blocks b) :
    (distinguishers (joinOne (base blocks)) Finset.univ none (some (.inl p))).card = 6 := by
  rw [apex_distinguishers_univ, Finset.card_insertNone, outside_old_uncovered blocks p h,
    Finset.card_map, copyOutside_five]

private theorem old_vertex_forced (blockCard : ∀ b, (blocks b).card = 4) (p : Old ι)
    {T : Finset (Option (Vertex ι β))} (hT : Generator (joinOne (base blocks)) 6 T) :
    some (.inl p) ∈ T := by
  classical
  by_cases h : ∃ b, p ∈ blocks b
  · obtain ⟨b, hp⟩ := h
    exact apex_block_forces_all blocks blockCard b hT
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨p, hp, rfl⟩)))
  · have huncovered : ∀ b, p ∉ blocks b := fun b hp => h ⟨b, hp⟩
    refine exact_distinguishers_subset _ (by simp) (uncovered_apex_six blocks p huncovered) hT ?_
    rw [apex_distinguishers_univ]
    exact Finset.some_mem_insertNone.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (base blocks).irrefl⟩)

private theorem apex_forced [Nonempty (Vertex ι β)] (blockCard : ∀ b, (blocks b).card = 4)
    {T : Finset (Option (Vertex ι β))} (hT : Generator (joinOne (base blocks)) 6 T) :
    none ∈ T := by
  classical
  by_cases h : Nonempty β
  · obtain ⟨b⟩ := h
    exact apex_block_forces_all blocks blockCard b hT (Finset.mem_insert_self _ _)
  · obtain ⟨p | b⟩ := ‹Nonempty (Vertex ι β)›
    · have huncovered : ∀ b, p ∉ blocks b := fun b _ => h ⟨b⟩
      refine exact_distinguishers_subset _ (by simp) (uncovered_apex_six blocks p huncovered) hT ?_
      rw [apex_distinguishers_univ]
      exact Finset.none_mem_insertNone
    · exact (h ⟨b⟩).elim

theorem join_generator_eq_univ [Nonempty (Vertex ι β)] (blockCard : ∀ b, (blocks b).card = 4)
    {T : Finset (Option (Vertex ι β))} (hT : Generator (joinOne (base blocks)) 6 T) :
    T = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro (_ | (p | b))
  · exact apex_forced blocks blockCard hT
  · exact old_vertex_forced blocks blockCard p hT
  · exact apex_block_forces_block blocks blockCard b hT

omit [Fintype β] in
theorem base_adim_le (blockCard : ∀ b, (blocks b).card = 4)
    (transversal : Transversal blocks) (packing : Packing blocks) :
    adim (base blocks) 6 ≤ ((9 * Fintype.card ι : ℕ) : ℕ∞) := by
  simpa [oldVertices, Fintype.card_prod, Nat.mul_comm] using
    adim_le_card _ (old_vertices_generator blocks blockCard transversal packing)

private theorem join_adim_eq [Nonempty (Vertex ι β)] (blockCard : ∀ b, (blocks b).card = 4)
    (transversal : Transversal blocks) (packing : Packing blocks) :
    adim (joinOne (base blocks)) 6 = ((9 * Fintype.card ι + Fintype.card β + 1 : ℕ) : ℕ∞) := by
  rw [adim_eq_card _ (join_univ_generator blocks blockCard transversal packing) (fun T hT => by
    rw [join_generator_eq_univ blocks blockCard hT])]
  simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]

theorem adim_excess_lower_bound [Nonempty (Vertex ι β)] (blockCard : ∀ b, (blocks b).card = 4)
    (transversal : Transversal blocks) (packing : Packing blocks) :
    adim (base blocks) 6 + ((Fintype.card β + 1 : ℕ) : ℕ∞) ≤ adim (joinOne (base blocks)) 6 := by
  rw [join_adim_eq blocks blockCard transversal packing]
  push_cast
  rw [add_assoc]
  exact add_le_add_left (by simpa using base_adim_le blocks blockCard transversal packing) _

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph
