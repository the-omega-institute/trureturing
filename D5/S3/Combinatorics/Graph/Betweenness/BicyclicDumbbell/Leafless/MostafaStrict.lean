/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/MostafaStrict
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Establish strict score comparisons in the leafless cases. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Scores
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Separation
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Cycle
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.MostafaLeafless

open SimpleGraph Finset MostafaGeometry MostafaSpearmanGraph
open scoped BigOperators Sym2

namespace MostafaWedge

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private theorem strict_of_separation {S T : G.Subgraph} {hub x y : V}
    (hG : G.Connected) (h : Separates S T hub)
    (hh : hub ∈ S.verts) (hhT : hub ∈ T.verts)
    (hx : x ∈ S.verts) (hxh : x ≠ hub) (hy : y ∈ T.verts) (hyh : y ≠ hub)
    [Fintype S.verts] [DecidableRel S.coe.Adj] (hc : S.coe.Preconnected)
    (e : S.coe ≃g S.coe) (he : e ⟨x, hx⟩ = ⟨hub, hh⟩) :
    betweenness G x < betweenness G hub := by
  classical
  have confined (a b : S.verts) (p : G.Walk a.val b.val)
      (hp : p ∈ geodesics G a.val b.val) : p.toSubgraph ≤ S :=
    h.path_le p (p.isPath_of_length_eq_dist (mem_geodesics.mp hp)) a.prop b.prop
  have hinside := native_iso e ⟨x, hx⟩
  rw [he, native_subgraph_contribution S ⟨x, hx⟩ hc confined,
    native_subgraph_contribution S ⟨hub, hh⟩ hc confined] at hinside
  let P := pairsWithin (Set.univ : Set V)
  let A := pairsWithin S.verts
  have hsub : A ⊆ P := by
    intro p hp
    induction p using Sym2.ind with
    | _ a b => exact mem_pairsWithin.mpr ⟨(mem_pairsWithin.mp hp).1, trivial, trivial⟩
  have hxt : x ∉ T.verts := fun ht => hxh (h.common hx ht)
  have hys : y ∉ S.verts := fun hs => hyh (h.common hs hy)
  have hcross {a b : V} (ha : a ∈ S.verts) (hat : a ∉ T.verts)
      (hb : b ∈ T.verts) (hbs : b ∉ S.verts) :
      weight G hub s(a,b) = 1 :=
    weight_eq_one hG (fun he => hat (he ▸ hhT)) (fun he => hbs (he ▸ hh))
      (fun w => h.hub_mem_cross w ha hb (fun he => hbs (he ▸ hh)))
  have houtside : (∑ p ∈ P \ A, weight G x p) < ∑ p ∈ P \ A, weight G hub p := by
    apply sum_lt_sum
    · intro p hp
      induction p using Sym2.ind with
      | _ a b =>
        obtain ⟨hP, hA⟩ := mem_sdiff.mp hp
        have hne := (mem_pairsWithin.mp hP).1
        have hboth (ha : a ∈ T.verts) (hb : b ∈ T.verts) :
            weight G x s(a,b) ≤ weight G hub s(a,b) := by
          have hz : weight G x s(a,b) = 0 := by
            apply weight_eq_zero_of_avoids
            intro w hw hxw
            have hle := h.swap.path_le w (w.isPath_of_length_eq_dist (mem_geodesics.mp hw)) ha hb
            exact hxt (hle.left (w.mem_verts_toSubgraph.mpr hxw))
          rw [hz]
          exact weight_nonneg hub _
        by_cases ha : a ∈ S.verts
        · have hb : b ∉ S.verts := fun hb => hA (mem_pairsWithin.mpr ⟨hne, ha, hb⟩)
          have hbt := (h.verts_cover hG hh b).resolve_left hb
          by_cases hat : a ∈ T.verts
          · exact hboth hat hbt
          · rw [hcross ha hat hbt hb]
            exact weight_le_one hG x a b
        · have hat := (h.verts_cover hG hh a).resolve_left ha
          by_cases hbt : b ∈ T.verts
          · exact hboth hat hbt
          · have hbs := (h.verts_cover hG hh b).resolve_right hbt
            rw [Sym2.eq_swap, hcross hbs hbt hat ha]
            exact weight_le_one hG x b a
    · refine ⟨s(x,y), mem_sdiff.mpr ⟨mem_pairsWithin.mpr ⟨?_, trivial, trivial⟩, ?_⟩, ?_⟩
      · exact fun he => hxt (he ▸ hy)
      · exact fun hp => hys (mem_pairsWithin.mp hp).2.2
      · rw [hcross hx hxt hy hys, weight_mk, endpointWeight, ite_eq_left (Or.inl rfl)]
        norm_num
  rw [native_eq_sum_weight, native_eq_sum_weight, ← sum_sdiff hsub, ← sum_sdiff hsub]
  exact add_lt_add_of_lt_of_le houtside hinside.le

omit [Fintype V] [DecidableRel G.Adj] in
private theorem cycle_exists_ne_hub {hub : V} {q : G.Walk hub hub} (hq : q.IsCycle) :
    ∃ y ∈ q.toSubgraph.verts, y ≠ hub := by
  have hadj := q.toSubgraph_adj_snd hq.not_nil
  exact ⟨q.snd, hadj.snd_mem, hadj.ne.symm⟩

private theorem strict_on_cycle_side (hG : G.Connected) {hub x : V}
    {p q : G.Walk hub hub} (hp : p.IsCycle) (hq : q.IsCycle)
    (hsep : Separates p.toSubgraph q.toSubgraph hub)
    (hx : x ∈ p.toSubgraph.verts) (hxh : x ≠ hub) :
    betweenness G x < betweenness G hub := by
  classical
  let : Fintype p.toSubgraph.verts := Fintype.ofFinite _
  obtain ⟨y, hy, hyh⟩ := cycle_exists_ne_hub hq
  obtain ⟨e, he⟩ := cycle_subgraph_iso_transitive hp
    ⟨x, hx⟩ ⟨hub, p.start_mem_verts_toSubgraph⟩
  exact strict_of_separation hG hsep p.start_mem_verts_toSubgraph q.start_mem_verts_toSubgraph
    hx hxh hy hyh p.toSubgraph_connected.coe.preconnected e he

/-- Every nonhub in a wedge of two simple cycles has strictly smaller native betweenness. -/
theorem betweenness_lt_hub_of_cycle_wedge (hG : G.Connected) {hub : V}
    (p q : G.Walk hub hub) (hp : p.IsCycle) (hq : q.IsCycle)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = hub)
    (hcover : p.edgeSet ∪ q.edgeSet = G.edgeSet) :
    ∀ x, x ≠ hub → betweenness G x < betweenness G hub := by
  intro x hxh
  have hsep := separates_cycles p q hinter hcover
  rcases hsep.verts_cover hG p.start_mem_verts_toSubgraph x with hx | hx
  · exact strict_on_cycle_side hG hp hq hsep hx hxh
  · exact strict_on_cycle_side hG hq hp hsep.swap hx hxh

/-- Compose the verified native degree-four decomposition with the strict comparison. -/
theorem degree_four_betweenness_strict (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1) {hub : V}
    (hfour : G.degree hub = 4) (htwo : ∀ x, x ≠ hub → G.degree x = 2) :
    ∀ x, x ≠ hub → betweenness G x < betweenness G hub := by
  obtain ⟨p, q, hp, hq, hinter, _, hcover⟩ :=
    MostafaLeafless.degree_four_cycle_decomposition G hG hm hfour htwo
  exact betweenness_lt_hub_of_cycle_wedge hG p q hp hq hinter hcover

end MostafaWedge
