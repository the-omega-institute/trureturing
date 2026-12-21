/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/TransverseBlocks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/TransverseBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the loss from removing blocks with repeated copies and construct feasible graphs from surviving blocks. -/

module

public import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.JoinGenerator
import Mathlib.Data.Finset.Powerset

@[expose] public section

set_option autoImplicit false

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]
variable (blocks : β → Finset (Old ι))

def TransverseBlock (s : Finset (Old ι)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p = q

noncomputable def transverseBlocks : Finset β := by
  classical
  exact Finset.univ.filter fun b => TransverseBlock (blocks b)

noncomputable def restrictBlocks (b : ↥(transverseBlocks blocks)) : Finset (Old ι) := blocks b

omit [DecidableEq ι] [DecidableEq β] [Fintype ι] in
theorem restrictBlocks_transversal : Transversal (restrictBlocks blocks) := by
  classical
  intro b
  change TransverseBlock (blocks b)
  simpa only [transverseBlocks, Finset.mem_filter, Finset.mem_univ, true_and] using b.property

omit [DecidableEq β] [Fintype ι] in
theorem restrictBlocks_packing (h : Packing blocks) : Packing (restrictBlocks blocks) := by
  intro b c hbc
  exact h b c (fun heq => hbc (Subtype.ext heq))

private abbrev WithinCopyPair (ι : Type*) :=
  ι × ↥((Finset.univ : Finset Point).powersetCard 2)

private def WithinCopyPair.points (k : WithinCopyPair ι) : Finset (Old ι) :=
  k.2.val.map (copyEmbedding k.1)

omit [DecidableEq ι] [Fintype ι] in
private theorem WithinCopyPair.points_card (k : WithinCopyPair ι) : k.points.card = 2 := by
  rw [WithinCopyPair.points, Finset.card_map]
  exact (Finset.mem_powersetCard.mp k.2.property).2

omit [DecidableEq ι] [Fintype ι] in
private theorem within_copy_pair_exists {s : Finset (Old ι)} (h : ¬ TransverseBlock s) :
    ∃ k : WithinCopyPair ι, k.points ⊆ s := by
  classical
  unfold TransverseBlock at h
  push Not at h
  obtain ⟨⟨i, p⟩, hp, ⟨j, q⟩, hq, hij, hpq⟩ := h
  change i = j at hij
  subst j
  have hpq' : p ≠ q := fun e => hpq (congrArg (fun r => (i, r)) e)
  let pair : Finset Point := {p, q}
  have hpair : pair ∈ (Finset.univ : Finset Point).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [pair, hpq']⟩
  refine ⟨(i, ⟨pair, hpair⟩), ?_⟩
  intro z hz
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hz
  change r ∈ pair at hr
  rcases (show r = p ∨ r = q from by simpa [pair] using hr) with rfl | rfl
  · exact hp
  · exact hq

theorem discarded_blocks_bound (packing : Packing blocks) :
    Fintype.card β ≤ (transverseBlocks blocks).card + 36 * Fintype.card ι := by
  classical
  let bad := (Finset.univ : Finset β) \ transverseBlocks blocks
  have hwitness (b : ↥bad) : ∃ k : WithinCopyPair ι, k.points ⊆ blocks b := by
    apply within_copy_pair_exists
    intro hb
    exact (Finset.mem_sdiff.mp b.property).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  choose charge hcharge using hwitness
  have hinj : Function.Injective charge := by
    intro b c hbc
    by_contra hne
    have hval : b.val ≠ c.val := fun heq => hne (Subtype.ext heq)
    have hsubset : (charge b).points ⊆ blocks b ∩ blocks c := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hcharge b hx, hcharge c (hbc ▸ hx)⟩
    have hcard := Finset.card_le_card hsubset
    rw [WithinCopyPair.points_card] at hcard
    exact (by decide : ¬ 2 ≤ 1) (hcard.trans (packing _ _ hval))
  have hcount := Fintype.card_le_of_injective charge hinj
  have hpairCount : Fintype.card (WithinCopyPair ι) = 36 * Fintype.card ι := by
    simp [WithinCopyPair, Fintype.card_prod, Nat.mul_comm,
      show Nat.choose 9 2 = 36 from by decide]
  rw [Fintype.card_coe, hpairCount] at hcount
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (transverseBlocks blocks))
  rw [Finset.card_univ] at hsum
  change bad.card + (transverseBlocks blocks).card = _ at hsum
  omega

theorem packed_graph_for_budget [Nonempty ι] (blockCard : ∀ b, (blocks b).card = 4)
    (packing : Packing blocks) {s : ℕ} (budget : 9 * Fintype.card ι ≤ s) :
    ∃ (H : SimpleGraph (Vertex ι ↥(transverseBlocks blocks))) (_ : DecidableRel H.Adj),
      (∃ T, Generator (joinOne H) 6 T) ∧ adim H 6 ≤ (s : ℕ∞) ∧
        adim H 6 + ((Fintype.card β - 36 * Fintype.card ι + 1 : ℕ) : ℕ∞) ≤
          adim (joinOne H) 6 := by
  let kept := restrictBlocks blocks
  have hcard (b : ↥(transverseBlocks blocks)) : (kept b).card = 4 := blockCard b
  have htrans : Transversal kept := restrictBlocks_transversal blocks
  have hpack : Packing kept := restrictBlocks_packing blocks packing
  let : Nonempty (Vertex ι ↥(transverseBlocks blocks)) :=
    ⟨.inl (Classical.choice ‹Nonempty ι›, (0, 0))⟩
  refine ⟨base kept, inferInstance, ⟨Finset.univ, join_univ_generator kept hcard htrans hpack⟩,
    (base_adim_le kept hcard htrans hpack).trans (by exact_mod_cast budget), ?_⟩
  have hkept : Fintype.card β - 36 * Fintype.card ι + 1 ≤
      Fintype.card ↥(transverseBlocks blocks) + 1 := by
    rw [Fintype.card_coe]
    have hloss := discarded_blocks_bound blocks packing
    omega
  calc
    _ ≤ adim (base kept) 6 + ((Fintype.card ↥(transverseBlocks blocks) + 1 : ℕ) : ℕ∞) :=
      add_le_add_right (by exact_mod_cast hkept) _
    _ ≤ _ := adim_excess_lower_bound kept hcard htrans hpack

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph
