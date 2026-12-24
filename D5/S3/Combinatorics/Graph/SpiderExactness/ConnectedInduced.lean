/- GID: D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite connected graphs admit connected induced sets and prefixes. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fintype.EquivFin

namespace D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced

open SimpleGraph

set_option autoImplicit false

variable {V : Type*} {G : SimpleGraph V}

/-- A finite connected graph has a connected induced subgraph of every positive order up to
its own order. -/
theorem exists_finset_card_induce_connected [Fintype V] (hG : G.Connected)
    {k : ℕ} (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    ∃ s : Finset V, s.card = k ∧ (G.induce (s : Set V)).Connected := by
  classical
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ n =>
    clear hk
    induction n with
    | zero =>
      obtain ⟨v⟩ := hG.nonempty
      refine ⟨{v}, Finset.card_singleton v, ?_⟩
      rw [Finset.coe_singleton]
      let : Subsingleton ({v} : Set V) := Set.subsingleton_singleton.coe_sort
      exact (connected_iff _).2 ⟨Preconnected.of_subsingleton, ⟨⟨v, Set.mem_singleton v⟩⟩⟩
    | succ n ih =>
      obtain ⟨s, hs, hsconn⟩ := ih (Nat.le_of_succ_le hcard)
      have hlt : s.card < (Finset.univ : Finset V).card := by
        rw [hs, Finset.card_univ]
        exact hcard
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨v⟩ := hsconn.nonempty
      obtain ⟨walk⟩ := hG v.val w
      obtain ⟨d, _, hd₁, hd₂⟩ := walk.exists_boundary_dart (s : Set V) v.property hw
      refine ⟨insert d.snd s, by rw [Finset.card_insert_of_notMem hd₂, hs], ?_⟩
      rw [Finset.coe_insert, ← Set.singleton_union]
      let : Subsingleton ({d.snd} : Set V) := Set.subsingleton_singleton.coe_sort
      exact G.connected_induce_union Preconnected.of_subsingleton hsconn.preconnected
        (Set.mem_singleton d.snd) hd₁ d.adj.symm

/-- A connected graph of order `n + 1` has a connected induced prefix of length `n`.
The remaining vertex is adjacent to a vertex of the prefix. -/
theorem exists_connected_prefix [Fintype V] (hG : G.Connected)
    {n : ℕ} (hn : 0 < n) (hcard : Fintype.card V = n + 1) :
    ∃ (e : Fin n ↪ V) (v : V),
      (G.comap e).Connected ∧ v ∉ Set.range e ∧
        (∀ x : V, x = v ∨ x ∈ Set.range e) ∧ ∃ i : Fin n, G.Adj v (e i) := by
  classical
  have hnlt : n < Fintype.card V := hcard.symm ▸ Nat.lt_succ_self n
  obtain ⟨s, hs, hsconn⟩ := exists_finset_card_induce_connected hG hn hnlt.le
  have hslt : s.card < (Finset.univ : Finset V).card := by
    simpa [hs] using hnlt
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hslt
  obtain ⟨u⟩ := hsconn.nonempty
  obtain ⟨p⟩ := hG u.val w
  obtain ⟨d, _, hdin, hdout⟩ := p.exists_boundary_dart (s : Set V) u.property hw
  have hcover : insert d.snd s = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Finset.card_insert_of_notMem hdout, hs, hcard]
  let label : Fin n ≃ (s : Set V) := (Finset.equivFinOfCardEq hs).symm
  let e : Fin n ↪ V := label.toEmbedding.trans (Function.Embedding.subtype (· ∈ (s : Set V)))
  have hrange : Set.range e = (s : Set V) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (label i).property
    · intro hx
      obtain ⟨i, hi⟩ := label.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  refine ⟨e, d.snd, ?_, ?_, ?_, ?_⟩
  · change ((G.induce (s : Set V)).comap label).Connected
    exact (SimpleGraph.Iso.comap label _).connected_iff.mpr hsconn
  · rwa [hrange]
  · intro x
    rw [hrange]
    exact Finset.mem_insert.mp (hcover.symm ▸ Finset.mem_univ x)
  · obtain ⟨i, hi⟩ : d.fst ∈ Set.range e := hrange.symm ▸ hdin
    refine ⟨i, ?_⟩
    rw [hi]
    exact d.adj.symm

end D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced
