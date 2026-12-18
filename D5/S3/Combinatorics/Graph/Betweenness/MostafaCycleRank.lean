/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Determine the minimum cycle rank at two degree values in Mostafa's Problem 4. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaMinimumOrder
import D5.S3.Combinatorics.Graph.Betweenness.MostafaCutVertex
import D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Find

/-! The degree-two chain obstruction and handshaking give the minimum
cycle rank for simultaneous reversal at degree diversity two. -/

open Finset SimpleGraph MostafaPerfectReversal MostafaMinimumOrder
open scoped Sym2

universe u

namespace MostafaSpearmanGraph

variable {V : Type*} (G : SimpleGraph V)

section Finite
variable [Fintype V] [DecidableRel G.Adj]

private theorem adj_eq_of_degree_two {v l r y : V} (hd : G.degree v = 2)
    (hl : G.Adj v l) (hr : G.Adj v r) (hne : l ≠ r) (hy : G.Adj v y) :
    y = l ∨ y = r := by
  classical
  have hpair : ({l, r} : Finset V) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (G.mem_neighborFinset _ _).mpr hl
      · obtain rfl := Finset.mem_singleton.mp hz
        exact (G.mem_neighborFinset _ _).mpr hr
    · simp [hne, hd]
  have hm : y ∈ ({l, r} : Finset V) := hpair ▸ (G.mem_neighborFinset _ _).mpr hy
  simpa using hm

private theorem exists_adj_outside_finset {v : V} (s : Finset V)
    (h : s.card < G.degree v) : ∃ y, G.Adj v y ∧ y ∉ s := by
  by_contra! hn
  have hsub : G.neighborFinset v ⊆ s := fun y hy => hn y ((G.mem_neighborFinset _ _).mp hy)
  exact (not_lt_of_ge (Finset.card_le_card hsub)) h

private theorem edge_mem_of_adj_at_internal_degree_two
    {a b v y : V} {p : G.Walk a b} (hp : p.IsPath)
    (hv : v ∈ p.support) (ha : v ≠ a) (hb : v ≠ b) (hd : G.degree v = 2)
    (hy : G.Adj v y) : s(v, y) ∈ p.edges := by
  obtain ⟨i, hi, hiL⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hi0 : 0 < i := by
    by_contra! h
    exact ha (by simpa [Nat.eq_zero_of_le_zero h] using hi.symm)
  have hiLt : i < p.length := by
    refine lt_of_le_of_ne hiL fun h => hb ?_
    simpa [h] using hi.symm
  have hstep : i - 1 + 1 = i := by omega
  have hl : G.Adj v (p.getVert (i - 1)) := by
    simpa only [hstep, hi] using (p.adj_getVert_succ (i := i - 1) (by omega)).symm
  have hr : G.Adj v (p.getVert (i + 1)) := by
    simpa only [hi] using p.adj_getVert_succ hiLt
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
    intro he
    have he' := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) he
    omega
  rcases adj_eq_of_degree_two G hd hl hr hne hy with rfl | rfl
  · exact p.mk_mem_edges_iff_exists.mpr ⟨i - 1, by omega, by rw [hstep, hi, Sym2.eq_swap]⟩
  · exact p.mk_mem_edges_iff_exists.mpr ⟨i, hiLt, by rw [hi]⟩

private theorem exists_path_to_first_high {d : ℕ} (hclasses : ∀ v, G.degree v = 2 ∨ G.degree v = d)
    (hG : G.Connected) {x t : V} (ht : G.degree t = d) :
    ∃ a, G.degree a = d ∧ ∃ p : G.Walk x a,
      p.IsPath ∧ ∀ v ∈ p.support, v ≠ a → G.degree v = 2 := by
  classical
  obtain ⟨p, hp⟩ := hG.exists_isPath x t
  have hend : G.degree (p.getVert p.length) = d := by rwa [p.getVert_length]
  have hex : ∃ i, G.degree (p.getVert i) = d := ⟨p.length, hend⟩
  let i := Nat.find hex
  have hi : i ≤ p.length := Nat.find_min' (H := hex) hend
  refine ⟨p.getVert i, Nat.find_spec hex, p.take i, hp.take i, ?_⟩
  intro v hv hne
  obtain ⟨j, hjv, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rw [Walk.take_length, min_eq_left hi] at hj
  rw [Walk.take_getVert, min_eq_right hj] at hjv
  have hjlt : j < i := lt_of_le_of_ne hj (fun he => hne (by simpa [he] using hjv.symm))
  rcases hclasses v with hd | hd
  · exact hd
  · exact (Nat.find_min hex hjlt (hjv ▸ hd)).elim

end Finite

private theorem exists_walk_avoiding_vertex {a z u : V}
    (h : (G.induce ({a}ᶜ : Set V)).Preconnected) (hz : z ≠ a) (hu : u ≠ a) :
    ∃ q : G.Walk z u, a ∉ q.support := by
  let z' : ({a}ᶜ : Set V) := ⟨z, by simpa using hz⟩
  let u' : ({a}ᶜ : Set V) := ⟨u, by simpa using hu⟩
  obtain ⟨q⟩ := h z' u'
  refine ⟨q.map (SimpleGraph.Embedding.induce _).toHom, ?_⟩
  change a ∉ (q.map (SimpleGraph.Embedding.induce ({a}ᶜ : Set V)).toHom).support
  rw [Walk.support_map]
  intro hm
  obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
  exact v.property (Set.mem_singleton_iff.mpr hv)

private theorem exists_walk_to_boundary {S : Set V} {a w z u : V}
    (hbound : ∀ {v y}, v ∈ S → G.Adj v y → y ∈ S ∨ y = a ∨ y = w)
    (q : G.Walk z u) (hu : u ∈ S) (ha : a ∉ q.support) (hz : z ∉ S) :
    w ≠ a ∧ ∃ r : G.Walk z w, ∀ v ∈ r.support, v ∉ S := by
  induction q with
  | nil => exact (hz hu).elim
  | @cons z v u hzv q ih =>
    by_cases hv : v ∈ S
    · rcases hbound hv hzv.symm with h | rfl | rfl
      · exact (hz h).elim
      · exact (ha (Walk.cons hzv q).start_mem_support).elim
      · have hwa : z ≠ a := fun h => ha (h ▸ (Walk.cons hzv q).start_mem_support)
        exact ⟨hwa, Walk.nil, by simpa using hz⟩
    · obtain ⟨hwa, r, hr⟩ := ih hu (fun hm => ha (q.support_subset_support_cons hzv hm)) hv
      refine ⟨hwa, r.cons hzv, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hz
      · exact hr y hy

section Finite
variable [Fintype V] [DecidableRel G.Adj]

/-- Through any degree-two vertex there is a simple chain between distinct vertices of
degree `d`, together with a simple bypass disjoint from the chain interior. -/
private theorem exists_degree_two_chain_with_bypass {d : ℕ} (hd : 2 < d) (hG : G.Connected)
    (hclasses : ∀ v, G.degree v = 2 ∨ G.degree v = d) (hhigh : ∃ v, G.degree v = d)
    (hdelete : ∀ v, G.degree v = d → (G.induce ({v}ᶜ : Set V)).Preconnected)
    {x : V} (hx : G.degree x = 2) :
    ∃ (a b : V) (p q : G.Walk a b),
      G.degree a = d ∧ G.degree b = d ∧ a ≠ b ∧
      p.IsPath ∧ 2 ≤ p.length ∧ x ∈ p.support ∧
      (∀ v ∈ p.support, v ≠ a → v ≠ b → G.degree v = 2) ∧
      q.IsPath ∧ (∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ q.support) := by
  classical
  obtain ⟨t, ht⟩ := hhigh
  obtain ⟨a, ha, p₀, hp₀, hlow₀⟩ := exists_path_to_first_high G hclasses hG (x := x) ht
  -- Maximize the low-degree segment leading to the first high-degree vertex.
  let P (n : ℕ) : Prop := ∃ (u : V) (p : G.Walk u a),
    p.length = n ∧ p.IsPath ∧ x ∈ p.support ∧
      ∀ v ∈ p.support, v ≠ a → G.degree v = 2
  have hP₀ : P p₀.length := ⟨x, p₀, rfl, hp₀, p₀.start_mem_support, hlow₀⟩
  obtain ⟨u, p, hplen, hp, hpx, hlow⟩ :=
    Nat.findGreatest_spec (P := P) hp₀.length_lt.le hP₀
  have hmax (v : V) (r : G.Walk v a) (hr : r.IsPath) (hrx : x ∈ r.support)
      (hrlow : ∀ y ∈ r.support, y ≠ a → G.degree y = 2) : r.length ≤ p.length := by
    rw [hplen]
    exact Nat.le_findGreatest hr.length_lt.le ⟨v, r, rfl, hr, hrx, hrlow⟩
  have hxa : x ≠ a := by
    intro he
    rw [he, ha] at hx
    omega
  have hpn : ¬p.Nil := by
    intro hn
    cases hn
    exact hxa (by simpa using hpx)
  have hua : u ≠ a := fun h => hpn (hp.nil_iff_eq.mpr h)
  have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hpn
  have hdu := hlow u p.start_mem_support hua
  obtain ⟨w, huw, hwne⟩ :=
    exists_adj_outside_finset G ({p.snd} : Finset V) (v := u) (by simp [hdu])
  have hwne' : w ≠ p.snd := by simpa using hwne
  -- The low-degree segment can meet the rest of the graph only through a or w.
  let S : Set V := {v | v ∈ p.support ∧ v ≠ a}
  have hbound : ∀ {v y}, v ∈ S → G.Adj v y → y ∈ S ∨ y = a ∨ y = w := by
    intro v y hv hvy
    change v ∈ p.support ∧ v ≠ a at hv
    have hys : y ∈ p.support → y ∈ S ∨ y = a ∨ y = w := by
      intro hym
      by_cases hya : y = a
      · exact Or.inr (Or.inl hya)
      · exact Or.inl ⟨hym, hya⟩
    by_cases hvu : v = u
    · subst v
      rcases adj_eq_of_degree_two G hdu (p.adj_snd hpn) huw hwne'.symm hvy with rfl | rfl
      · exact hys (p.getVert_mem_support 1)
      · exact Or.inr (Or.inr rfl)
    · apply hys
      exact p.snd_mem_support_of_mem_edges
        (edge_mem_of_adj_at_internal_degree_two G hp hv.1 hvu hv.2 (hlow v hv.1 hv.2) hvy)
  -- At most two neighbors of a lie in the segment.
  have hcard : ({p.penultimate, u} : Finset V).card < G.degree a := by
    rw [ha]
    calc
      _ ≤ 2 := by
        calc
          _ ≤ ({u} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      _ < d := hd
  obtain ⟨z, haz, hzpair⟩ := exists_adj_outside_finset G _ hcard
  have hza : z ≠ a := haz.ne.symm
  have hzS : z ∉ S := by
    rintro ⟨hzp, _⟩
    have hzu : z ≠ u := fun h => hzpair (by simp [h])
    have hedge := edge_mem_of_adj_at_internal_degree_two G hp hzp hzu hza
      (hlow z hzp hza) haz.symm
    have hzpen : z = p.penultimate :=
      hp.eq_penultimate_of_mem_edges (by rwa [Sym2.eq_swap])
    exact hzpair (by simp [hzpen])
  -- Enter the segment from outside in the deletion of a. The entry must use w.
  obtain ⟨q₀, hq₀⟩ := exists_walk_avoiding_vertex G (hdelete a ha) hza hua
  obtain ⟨hwa, r, hr⟩ := exists_walk_to_boundary G hbound q₀ (show u ∈ S from
    ⟨p.start_mem_support, hua⟩) hq₀ hzS
  have hwS : w ∉ S := hr w r.end_mem_support
  have hwp : w ∉ p.support := fun h => hwS ⟨h, hwa⟩
  let chain : G.Walk w a := p.cons huw.symm
  have hc : chain.IsPath := hp.cons hwp
  have hcx : x ∈ chain.support := p.support_subset_support_cons huw.symm hpx
  have hw : G.degree w = d := by
    rcases hclasses w with h | h
    · have hle := hmax w chain hc hcx (by
        intro v hv hva
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h
        · exact hlow v hv hva)
      change p.length + 1 ≤ p.length at hle
      omega
    · exact h
  let bypass : G.Walk a w := (r.cons haz).bypass
  refine ⟨a, w, chain.reverse, bypass, ha, hw, hwa.symm, hc.reverse, ?_, ?_, ?_,
    (r.cons haz).bypass_isPath, ?_⟩
  · simpa [chain] using (show 2 ≤ p.length + 1 by omega)
  · simpa using hcx
  · intro v hv hva hvw
    have hvc : v ∈ chain.support := by simpa using hv
    rcases List.mem_cons.mp hvc with h | h
    · exact (hvw h).elim
    · exact hlow v h hva
  · intro v hv hva hvw hq
    have hvc : v ∈ chain.support := by simpa using hv
    have hvs : v ∈ S := ⟨(List.mem_cons.mp hvc).resolve_left hvw, hva⟩
    have hvr : v ∈ (r.cons haz).support := (r.cons haz).support_bypass_subset_support hq
    exact hr v ((List.mem_cons.mp hvr).resolve_left hva) hvs

end Finite
end MostafaSpearmanGraph

namespace MostafaCycleRank

section Bounds

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem exists_distinct_degrees (hdegrees : (univ.image (fun v => G.degree v)).card = 2) :
    ∃ x y : V, G.degree x ≠ G.degree y := by
  have hcard : 1 < (univ.image (fun v => G.degree v)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hcard
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := mem_image.mp hb
  exact ⟨x, y, hab⟩

/-- Connectedness and two attained degree values exclude degree zero. -/
private theorem degree_pos_of_two_degree_values (hG : G.Connected)
    (hdegrees : (univ.image (fun v => G.degree v)).card = 2) (v : V) : 0 < G.degree v := by
  obtain ⟨x, y, hxy⟩ := exists_distinct_degrees G hdegrees
  have : Nontrivial V := ⟨⟨x, y, fun h => hxy (congrArg (fun v => G.degree v) h)⟩⟩
  exact hG.preconnected.degree_pos_of_nontrivial v

variable [LinearOrder V]

/-- Every vertex in a connected reversal has degree at least two. -/
private theorem degree_ge_two_of_reverses (hG : G.Connected) (hreverse : Reverses G) (v : V) :
    2 ≤ G.degree v := by
  have hpos := degree_pos_of_two_degree_values G hG hreverse.1
  by_contra! hlt
  have hleaf : G.degree v = 1 := by
    have hv := hpos v
    omega
  obtain ⟨x, y, hxy⟩ := exists_distinct_degrees G hreverse.1
  obtain ⟨w, hw⟩ : ∃ w, G.degree v < G.degree w := by
    by_contra! h
    have hx := hpos x
    have hy := hpos y
    have hxle := h x
    have hyle := h y
    exact hxy (by omega : G.degree x = G.degree y)
  have hstrict := strict_cross_class (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G)
    hreverse.2.2.1 hreverse.2.2.2.2.2.1 hw
  rw [MostafaSpearmanGraph.betweenness_eq_ordered G w,
    MostafaSpearmanGraph.betweenness_eq_ordered G v,
    MostafaGeometry.betweenness_eq_zero_of_degree_one hG hleaf] at hstrict
  exact (MostafaGeometry.betweenness_nonneg w).not_gt hstrict

/-- Handshaking gives the bound above order eight. At order eight, a smaller
rank would force equality with the sum of the pointwise lower bounds on degree. -/
private theorem cycle_rank_ge_six_of_min_degree (hG : G.Connected) (hreverse : Reverses G)
    (hdegree : ∀ v, 3 ≤ G.degree v) :
    6 ≤ G.edgeFinset.card + 1 - Fintype.card V := by
  have horder := MostafaMinimumOrder.minimum_order.1 G hG hreverse
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hconst : (∑ _ : V, (3 : ℕ)) = 3 * Fintype.card V := by
    simp [Nat.mul_comm]
  have hpointwise : ∀ v ∈ (univ : Finset V), (3 : ℕ) ≤ G.degree v :=
    fun v _ => hdegree v
  have hbound := sum_le_sum hpointwise
  rw [hconst, hsum] at hbound
  by_contra! hrank
  have horderEight : Fintype.card V = 8 := by omega
  have hequal : (∑ _ : V, (3 : ℕ)) = ∑ v, G.degree v := by
    rw [hconst, hsum]
    omega
  have hregular := (sum_eq_sum_iff_of_le hpointwise).mp hequal
  obtain ⟨x, y, hxy⟩ := exists_distinct_degrees G hreverse.1
  exact hxy ((hregular x (mem_univ x)).symm.trans (hregular y (mem_univ y)))

end Bounds

/-- A connected perfect reversal has no vertex of degree two at any cycle rank. -/
private theorem no_degree_two {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hreverse : Reverses G) (x : V) :
    G.degree x ≠ 2 := by
  intro hx
  have : Nonempty V := ⟨x⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let degrees := univ.image (fun y => G.degree y)
  have hcard : degrees.card = 2 := hreverse.1
  have hmax : 2 < G.maxDegree := by
    by_contra! hle
    have hall (y : V) : G.degree y = 2 :=
      le_antisymm ((G.degree_le_maxDegree y).trans hle) (degree_ge_two_of_reverses G hG hreverse y)
    have hsubset : degrees ⊆ ({2} : Finset ℕ) := by
      intro d hd
      obtain ⟨y, _, rfl⟩ := mem_image.mp hd
      exact mem_singleton.mpr (hall y)
    have h := card_le_card hsubset
    rw [hcard, card_singleton] at h
    omega
  have hpair : ({2, G.maxDegree} : Finset ℕ) ⊆ degrees := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact mem_image.mpr ⟨x, mem_univ x, hx⟩
    · exact mem_image.mpr ⟨v, mem_univ v, hv.symm⟩
  have hdegrees : ({2, G.maxDegree} : Finset ℕ) = degrees :=
    eq_of_subset_of_card_le hpair (by rw [hcard, card_pair_eq_two_iff.mpr hmax.ne])
  have hclasses (y : V) : G.degree y = 2 ∨ G.degree y = G.maxDegree := by
    have hy : G.degree y ∈ degrees := mem_image.mpr ⟨y, mem_univ y, rfl⟩
    simpa only [← hdegrees, mem_insert, mem_singleton] using hy
  have hdelete a (ha : G.degree a = G.maxDegree) :=
    preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one
      G hG hreverse.2.2.1 hreverse.2.2.2.2.2.1 a ha
  obtain ⟨a, b, p, q, ha, hb, _, hp, hlen, _, hlow, _, havoid⟩ :=
    MostafaSpearmanGraph.exists_degree_two_chain_with_bypass
      G hmax hG hclasses ⟨v, hv.symm⟩ hdelete hx
  have hInterior (i : ℕ) (hi : 0 < i) (hiLen : i < p.length) :
      p.getVert i ≠ a ∧ p.getVert i ≠ b :=
    ⟨fun h => hi.ne' ((hp.getVert_eq_start_iff hiLen.le).mp h),
      fun h => hiLen.ne ((hp.getVert_eq_end_iff hiLen.le).mp h)⟩
  exact MostafaSpearmanGraph.not_reverses_of_chain_bypass G hG hp hlen
    (fun i hi hil => hlow _ (p.getVert_mem_support i) (hInterior i hi hil).1 (hInterior i hi hil).2)
    (ha.symm ▸ hmax) (hb.symm ▸ hmax) q
    (fun i hi hil => havoid _ (p.getVert_mem_support i)
      (hInterior i hi hil).1 (hInterior i hi hil).2)
    hreverse

/-- The minimum cycle rank of a connected perfect reversal is six, attained at order eight. -/
theorem minimum_cycle_rank_all_orders :
    (∀ {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected → Reverses G →
      6 ≤ G.edgeFinset.card + 1 - Fintype.card V) ∧
    (∃ G : SimpleGraph (Fin 8), letI := Classical.decRel G.Adj
      G.Connected ∧ Reverses G ∧ G.edgeFinset.card + 1 - Fintype.card (Fin 8) = 6) := by
  constructor
  · intro V _ _ G _ hG hreverse
    have hmin (v : V) : 3 ≤ G.degree v := by
      have htwo := degree_ge_two_of_reverses G hG hreverse v
      have hne := no_degree_two G hG hreverse v
      omega
    exact cycle_rank_ge_six_of_min_degree G hG hreverse hmin
  · obtain ⟨hconn, hreverse⟩ := attainment_graph_connected_reverses
    have hedges : attainmentGraph.edgeFinset.card = 13 := by decide +kernel
    have hvertices : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
    refine ⟨attainmentGraph, ?_⟩
    let witnessProperty (inst : DecidableRel attainmentGraph.Adj) : Prop :=
      letI := inst
      attainmentGraph.Connected ∧ Reverses attainmentGraph ∧
        attainmentGraph.edgeFinset.card + 1 - Fintype.card (Fin 8) = 6
    have hdec : Classical.decRel attainmentGraph.Adj =
        (inferInstance : DecidableRel attainmentGraph.Adj) := Subsingleton.elim _ _
    exact (congrArg witnessProperty hdec).mpr
      ⟨hconn, hreverse, by rw [hedges, hvertices]⟩

end MostafaCycleRank
