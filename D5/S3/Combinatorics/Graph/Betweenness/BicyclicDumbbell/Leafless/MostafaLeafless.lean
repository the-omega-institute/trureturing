/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/MostafaLeafless
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Determine the possible degree profiles of a leafless bicyclic graph. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

open SimpleGraph Finset

namespace MostafaLeafless

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Handshaking leaves exactly two units of degree above the minimum of two. -/
private theorem sum_degree_excess (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hd : ∀ v, 2 ≤ G.degree v) :
    (∑ v, (G.degree v - 2)) = 2 := by
  have hsum := Finset.sum_congr (rfl : (univ : Finset V) = univ)
    (fun v _ => Nat.sub_add_cancel (hd v))
  rw [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, G.sum_degrees_eq_twice_card_edges, hm] at hsum
  omega

/-- The exact degree profile of a connected finite simple bicyclic graph with no leaves. -/
theorem degree_profile (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1) (hleafless : ∀ v, G.degree v ≠ 1) :
    (∃ u, G.degree u = 4 ∧ ∀ x, x ≠ u → G.degree x = 2) ∨
      (∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
        ∀ x, x ≠ u → x ≠ v → G.degree x = 2) := by
  classical
  have hone : 1 < Fintype.card V := by
    by_contra! h
    have hmax := G.card_edgeFinset_le_card_choose_two
    have hzero : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hone
  have hd (v : V) : 2 ≤ G.degree v := by
    have := hG.preconnected.degree_pos_of_nontrivial v
    have := hleafless v
    omega
  let excess (v : V) := G.degree v - 2
  have hsum : (∑ v, excess v) = 2 := sum_degree_excess G hm hd
  have hsome : ∃ u, 0 < excess u := by
    by_contra! h
    simp [show ∀ v, excess v = 0 from fun v => Nat.eq_zero_of_le_zero (h v)] at hsum
  obtain ⟨u, hu⟩ := hsome
  have hsplit (s : Finset V) (v : V) (hv : v ∈ s) :
      (∑ x ∈ s.erase v, excess x) + excess v = ∑ x ∈ s, excess x :=
    sum_erase_add _ _ hv
  have huSum := hsplit univ u (mem_univ u)
  rw [hsum] at huSum
  by_cases huFour : G.degree u = 4
  · left
    refine ⟨u, huFour, fun x hxu => ?_⟩
    have hxSum := hsplit (univ.erase u) x (mem_erase.mpr ⟨hxu, mem_univ x⟩)
    have := hd x
    dsimp [excess] at huSum hxSum
    omega
  · right
    have huThree : G.degree u = 3 := by
      have := hd u
      dsimp [excess] at hu huSum
      omega
    have hsome' : ∃ v ∈ univ.erase u, 0 < excess v := by
      by_contra! h
      have hzero : (∑ v ∈ univ.erase u, excess v) = 0 :=
        sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (h v hv)
      rw [hzero] at huSum
      dsimp [excess] at huSum
      omega
    obtain ⟨v, hv, hvpos⟩ := hsome'
    have hvSum := hsplit (univ.erase u) v hv
    have hvThree : G.degree v = 3 := by
      have := hd v
      dsimp [excess] at huSum hvSum hvpos
      omega
    refine ⟨u, v, (mem_erase.mp hv).1.symm, huThree, hvThree, fun x hxu hxv => ?_⟩
    have hxSum := hsplit ((univ.erase u).erase v) x
      (mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, mem_univ x⟩⟩)
    have := hd x
    dsimp [excess] at huSum hvSum hxSum
    omega


open scoped Sym2

omit [Fintype V] [DecidableRel G.Adj] in
private theorem mem_of_adj_closed (hG : G.Connected) {S : Set V} {u : V}
    (hu : u ∈ S) (hclosed : ∀ ⦃a b⦄, a ∈ S → G.Adj a b → b ∈ S) (v : V) :
    v ∈ S := by
  obtain ⟨p⟩ := hG.preconnected u v
  induction p with
  | nil => exact hu
  | cons hab _ ih => exact ih (hclosed hu hab)

private theorem cycle_neighborSet_eq_of_degree_two {u v : V} {p : G.Walk u u}
    (hp : p.IsCycle) (hv : v ∈ p.support) (hd : G.degree v = 2) :
    p.toSubgraph.neighborSet v = G.neighborSet v := by
  apply Set.eq_of_subset_of_ncard_le (fun _ h => h.adj_sub)
  rw [hp.ncard_neighborSet_toSubgraph_eq_two hv, G.ncard_neighborSet, hd]

/-- If a connected finite graph has any vertex of degree at least three, every
cycle passes through a vertex of degree at least three. -/
theorem cycle_meets_branch (hG : G.Connected) (hbranch : ∃ x, 3 ≤ G.degree x)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    ∃ x ∈ p.support, 3 ≤ G.degree x := by
  obtain ⟨branch, hbranch⟩ := hbranch
  by_contra! hlow
  let S := p.toSubgraph.verts
  have hclosed : ∀ ⦃a b⦄, a ∈ S → G.Adj a b → b ∈ S := by
    intro a b ha hab
    have has := p.mem_verts_toSubgraph.mp ha
    have hle := Set.ncard_le_ncard
      (show p.toSubgraph.neighborSet a ⊆ G.neighborSet a from fun _ h => p.toSubgraph.adj_sub h)
    rw [hp.ncard_neighborSet_toSubgraph_eq_two has, G.ncard_neighborSet] at hle
    have hd : G.degree a = 2 := by have := hlow a has; omega
    have hb : b ∈ p.toSubgraph.neighborSet a := by
      rw [cycle_neighborSet_eq_of_degree_two G hp has hd]
      exact hab
    exact Subgraph.Adj.snd_mem (H := p.toSubgraph) hb
  have hmem := mem_of_adj_closed G hG (S := S) p.start_mem_verts_toSubgraph hclosed branch
  exact (Nat.not_lt_of_ge hbranch) (hlow branch (p.mem_verts_toSubgraph.mp hmem))

private theorem hub_mem_cycle (hG : G.Connected) {hub u : V} (hfour : G.degree hub = 4)
    (hd : ∀ x, x ≠ hub → G.degree x = 2) {p : G.Walk u u} (hp : p.IsCycle) :
    hub ∈ p.support := by
  obtain ⟨x, hx, hdeg⟩ := cycle_meets_branch G hG ⟨hub, by omega⟩ hp
  have he : x = hub := by
    by_contra hne
    have := hd x hne
    omega
  exact he ▸ hx

private theorem exists_cycle_of_degrees_zero_or_two {u v : V} (huv : G.Adj u v)
    (hd : ∀ x, G.degree x = 0 ∨ G.degree x = 2) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle := by
  classical
  by_contra! hn
  have hforest : G.IsAcyclic := fun w p hp => hn w p hp
  let C := G.connectedComponentMk u
  have hu : u ∈ C.supp := rfl
  have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huv
  let : Nontrivial C := ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, fun he => huv.ne (congrArg Subtype.val he)⟩⟩
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨x, hx⟩ := (hforest.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  let inc : C.toSimpleGraph ↪g G := Embedding.induce C.supp
  have hnbr : G.neighborSet x.val ⊆ Set.range inc := by
    intro y hxy
    exact ⟨⟨y, C.mem_supp_of_adj_mem_supp x.property hxy⟩, rfl⟩
  have hdeg := inc.degree_eq_of_neighborSet_subset_range (v := x) hnbr
  change G.degree x.val = C.toSimpleGraph.degree x at hdeg
  rw [hx] at hdeg
  have := hd x.val
  omega

omit [Fintype V] [DecidableRel G.Adj] in
private theorem neighborSet_delete_cycle {u x : V} (p : G.Walk u u) :
    (G.deleteEdges p.edgeSet).neighborSet x = G.neighborSet x \ p.toSubgraph.neighborSet x := by
  ext y
  change (G.deleteEdges p.edgeSet).Adj x y ↔ G.Adj x y ∧ ¬ p.toSubgraph.Adj x y
  rw [deleteEdges_adj, ← p.edgeSet_toSubgraph, Subgraph.mem_edgeSet]

/-- With a single degree-four vertex, two cycles through that vertex
partition the edge set and intersect only there. -/
theorem degree_four_cycle_decomposition (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1) {hub : V}
    (hfour : G.degree hub = 4) (htwo : ∀ x, x ≠ hub → G.degree x = 2) :
    ∃ p q : G.Walk hub hub, p.IsCycle ∧ q.IsCycle ∧
      (∀ x, x ∈ p.support → x ∈ q.support → x = hub) ∧
      Disjoint p.edgeSet q.edgeSet ∧ p.edgeSet ∪ q.edgeSet = G.edgeSet := by
  classical
  have hcyclic : ¬ G.IsAcyclic := by
    intro hforest
    have hcard := (isTree_iff_connected_and_card.mp ⟨hG, hforest⟩).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, G.card_edgeSet, hm] at hcard
    omega
  obtain ⟨u, p₀, hp₀⟩ : ∃ (u : V) (p : G.Walk u u), p.IsCycle := by
    simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hcyclic
  let p := p₀.rotate hub (hub_mem_cycle G hG hfour htwo hp₀)
  have hp : p.IsCycle := hp₀.rotate _
  let R := G.deleteEdges p.edgeSet
  have hdegree (x : V) :
      R.degree x + (p.toSubgraph.neighborSet x).ncard = G.degree x := by
    rw [← R.ncard_neighborSet, ← G.ncard_neighborSet, neighborSet_delete_cycle]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => h.adj_sub)
  have hhubR : R.degree hub = 2 := by
    have hdx := hdegree hub
    rw [hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support, hfour] at hdx
    omega
  have htwoR (x : V) : R.degree x = 0 ∨ R.degree x = 2 := by
    by_cases hne : x = hub
    · subst x
      exact Or.inr hhubR
    have hdx := hdegree x
    rw [htwo x hne] at hdx
    by_cases hs : x ∈ p.support
    · rw [hp.ncard_neighborSet_toSubgraph_eq_two hs] at hdx
      exact Or.inl (by omega)
    · have hzero : p.toSubgraph.neighborSet x = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hs (p.mem_verts_toSubgraph.mp (Subgraph.Adj.fst_mem (H := p.toSubgraph) hy))
      rw [hzero, Set.ncard_empty, Nat.add_zero] at hdx
      exact Or.inr hdx
  obtain ⟨v, hv⟩ := (R.degree_pos_iff_exists_adj hub).mp (by omega : 0 < R.degree hub)
  obtain ⟨w, qR, hqR⟩ := exists_cycle_of_degrees_zero_or_two R hv htwoR
  have hle : R ≤ G := deleteEdges_le _
  let q₀ := qR.mapLe hle
  have hq₀ : q₀.IsCycle := hqR.mapLe hle
  let q := q₀.rotate hub (hub_mem_cycle G hG hfour htwo hq₀)
  have hq : q.IsCycle := hq₀.rotate _
  have hqsub : q.edgeSet ⊆ R.edgeSet := by
    have he : q.edgeSet = qR.edgeSet := by
      rw [← q.edgeSet_toSubgraph]
      simp [q, q₀]
    exact he ▸ qR.edges_subset_edgeSet
  have hdisj : Disjoint p.edgeSet q.edgeSet := by
    rw [Set.disjoint_left]
    intro e hp' hq'
    have he := hqsub hq'
    rw [show R = G.deleteEdges p.edgeSet from rfl, edgeSet_deleteEdges] at he
    exact he.2 hp'
  have hqadj : ∀ ⦃x y⦄, q.toSubgraph.Adj x y → R.Adj x y := by
    intro x y hxy
    have he := q.toSubgraph.mem_edgeSet.mpr hxy
    rw [q.edgeSet_toSubgraph] at he
    exact R.mem_edgeSet.mp (hqsub he)
  have hinter (x : V) (hxp : x ∈ p.support) (hxq : x ∈ q.support) : x = hub := by
    by_contra hne
    have hdx := hdegree x
    rw [hp.ncard_neighborSet_toSubgraph_eq_two hxp, htwo x hne] at hdx
    have hpos := Set.ncard_le_ncard (show q.toSubgraph.neighborSet x ⊆ R.neighborSet x from
      fun _ h => hqadj h)
    rw [hq.ncard_neighborSet_toSubgraph_eq_two hxq, R.ncard_neighborSet] at hpos
    omega
  let S := p.toSubgraph ⊔ q.toSubgraph
  have hsub (x : V) : S.neighborSet x ⊆ G.neighborSet x := fun _ h => S.adj_sub h
  have hSneighbors (x : V) (hx : x ∈ S.verts) : S.neighborSet x = G.neighborSet x := by
    by_cases he : x = hub
    · subst x
      have hdisjN : Disjoint (p.toSubgraph.neighborSet hub) (q.toSubgraph.neighborSet hub) := by
        rw [Set.disjoint_left]
        intro y hpy hqy
        have hp' : s(hub, y) ∈ p.toSubgraph.edgeSet := p.toSubgraph.mem_edgeSet.mpr hpy
        have hq' : s(hub, y) ∈ q.toSubgraph.edgeSet := q.toSubgraph.mem_edgeSet.mpr hqy
        rw [p.edgeSet_toSubgraph] at hp'
        rw [q.edgeSet_toSubgraph] at hq'
        exact Set.disjoint_left.mp hdisj hp' hq'
      apply Set.eq_of_subset_of_ncard_le (hsub hub)
      rw [G.ncard_neighborSet, hfour, Subgraph.neighborSet_sup, Set.ncard_union_eq hdisjN,
        hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support,
        hq.ncard_neighborSet_toSubgraph_eq_two q.start_mem_support]
    · rcases (show x ∈ p.toSubgraph.verts ∨ x ∈ q.toSubgraph.verts from hx) with hx | hx
      · have hfull := cycle_neighborSet_eq_of_degree_two G hp (p.mem_verts_toSubgraph.mp hx) (htwo x he)
        apply Set.Subset.antisymm (hsub x)
        rw [Subgraph.neighborSet_sup, ← hfull]
        exact Set.subset_union_left
      · have hfull := cycle_neighborSet_eq_of_degree_two G hq (q.mem_verts_toSubgraph.mp hx) (htwo x he)
        apply Set.Subset.antisymm (hsub x)
        rw [Subgraph.neighborSet_sup, ← hfull]
        exact Set.subset_union_right
  have hspan : S.IsSpanning := mem_of_adj_closed G hG
    (show hub ∈ S.verts from Or.inl p.start_mem_verts_toSubgraph) (by
      intro x y hx hxy
      have hxy' : y ∈ S.neighborSet x := by
        rw [hSneighbors x hx]
        exact hxy
      exact Subgraph.Adj.snd_mem (H := S) hxy')
  refine ⟨p, q, hp, hq, hinter, hdisj, ?_⟩
  rw [← p.edgeSet_toSubgraph, ← q.edgeSet_toSubgraph, ← Subgraph.edgeSet_sup]
  apply Set.Subset.antisymm (Subgraph.edgeSet_subset S)
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    apply S.mem_edgeSet.mpr
    change y ∈ S.neighborSet x
    rw [hSneighbors x (hspan x)]
    exact G.mem_edgeSet.mp he

end MostafaLeafless
