/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/AttachedScores
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compute betweenness on a cycle attached at a branch vertex. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.BarbellScores
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.SmallCycles

open SimpleGraph Finset MostafaGeometry MostafaWedge
open scoped BigOperators Sym2

namespace MostafaBarbell

noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {u v : V} {c : G.Walk u u} {d : G.Walk v v} {T : G.Subgraph}

/-- The complementary subgraph has exactly one available neighbor at the attachment. -/
theorem attachment_neighbor_unique (p : G.Path u v) (hu : u ∉ d.support) :
    ∀ {x y : V}, (p.val.toSubgraph ⊔ d.toSubgraph).Adj u x →
      (p.val.toSubgraph ⊔ d.toSubgraph).Adj u y → x = y := by
  intro x y hx hy
  have hp (z : V) (hz : (p.val.toSubgraph ⊔ d.toSubgraph).Adj u z) : p.val.snd = z := by
    rcases Subgraph.sup_adj.mp hz with hp | hd
    · exact p.property.snd_of_toSubgraph_adj hp
    · exact (hu (d.mem_verts_toSubgraph.mp hd.fst_mem)).elim
  exact (hp x hx).symm.trans (hp y hy)

private theorem within_transport (h : Separates c.toSubgraph T u)
    (e : cycleGraph c.length ≃g c.toSubgraph.coe) (x : c.toSubgraph.verts) :
    (∑ q ∈ pairsWithin c.toSubgraph.verts, weight G x.val q) =
      MostafaSpearmanGraph.betweenness (cycleGraph c.length) (e.symm x) := by
  classical
  rw [native_iso e, e.apply_symm_apply]
  symm
  exact native_subgraph_contribution c.toSubgraph x cycle_preconnected
    (fun a b w hw => h.path_le w (w.isPath_of_length_eq_dist (mem_geodesics.mp hw))
      a.property b.property)

theorem attachment_score_eq (hG : G.Connected) (h : Separates c.toSubgraph T u)
    (hl : ∀ {x y : V}, T.Adj u x → T.Adj u y → x = y) (hc : c.IsCycle)
    (e : cycleGraph c.length ≃g c.toSubgraph.coe) :
    MostafaSpearmanGraph.betweenness G u =
      MostafaSpearmanGraph.betweenness (cycleGraph c.length)
        (e.symm ⟨u,c.start_mem_verts_toSubgraph⟩) +
      (((c.length - 1 : ℕ) : ℚ) * ((Fintype.card V - c.length : ℕ) : ℚ)) := by
  rw [hub_score hG h c.start_mem_verts_toSubgraph hl, side_compl_card, cycle_side_card hc]
  rw [← within_transport h e ⟨u,c.start_mem_verts_toSubgraph⟩]

theorem attachment_score_lower (hG : G.Connected) (h : Separates c.toSubgraph T u)
    (hl : ∀ {x y : V}, T.Adj u x → T.Adj u y → x = y) (hc : c.IsCycle) :
    (((c.length - 1 : ℕ) : ℚ) * ((Fintype.card V - c.length : ℕ) : ℚ)) ≤
      MostafaSpearmanGraph.betweenness G u := by
  rw [hub_score hG h c.start_mem_verts_toSubgraph hl, side_compl_card, cycle_side_card hc]
  exact le_add_of_nonneg_left (sum_nonneg fun q _ => weight_nonneg u q)

theorem attachment_beats_own_cycle (hG : G.Connected) (h : Separates c.toSubgraph T u)
    (ht : u ∈ T.verts) (hl : ∀ {x y : V}, T.Adj u x → T.Adj u y → x = y) (hc : c.IsCycle)
    (hproper : c.length < Fintype.card V) {x : V} (hx : x ∈ c.toSubgraph.verts) (hxu : x ≠ u) :
    MostafaSpearmanGraph.betweenness G x < MostafaSpearmanGraph.betweenness G u := by
  classical
  let A := onSide c.toSubgraph.verts
  let eligible := (A.erase u).erase x
  have hu : u ∈ A := mem_onSide.mpr c.start_mem_verts_toSubgraph
  have hx' : x ∈ A.erase u := mem_erase.mpr ⟨hxu, mem_onSide.mpr hx⟩
  have he : eligible.card = c.length - 2 := by
    dsimp [eligible]
    rw [card_erase_of_mem hx', card_erase_of_mem hu]
    dsimp [A]
    rw [cycle_side_card hc]
    omega
  have hbound := nonhub_score_le hG h c.start_mem_verts_toSubgraph hx hxu eligible (by
    intro a ha b hb han
    by_cases hax : a = x
    · simp [weight_mk, endpointWeight, hax]
    · have hau : a = u := by
        by_contra hn
        exact han (mem_erase.mpr ⟨hax, mem_erase.mpr ⟨hn,mem_onSide.mpr ha⟩⟩)
      apply weight_eq_zero_of_avoids
      intro w hw hxm
      have hp := w.isPath_of_length_eq_dist (mem_geodesics.mp hw)
      have hstay := h.swap.path_le w hp (hau.symm ▸ ht)
        ((h.verts_cover hG c.start_mem_verts_toSubgraph b).resolve_left hb)
      exact hxu (h.common hx (hstay.left (w.mem_verts_toSubgraph.mpr hxm))))
  obtain ⟨e⟩ := cycle_subgraph_iso hc
  have hsame : (∑ q ∈ pairsWithin c.toSubgraph.verts, weight G x q) =
      ∑ q ∈ pairsWithin c.toSubgraph.verts, weight G u q := by
    rw [within_transport h e ⟨x,hx⟩, within_transport h e ⟨u,c.start_mem_verts_toSubgraph⟩]
    obtain ⟨f,hf⟩ := cycleGraph_iso_transitive hc.three_le_length
      (e.symm ⟨x,hx⟩) (e.symm ⟨u,c.start_mem_verts_toSubgraph⟩)
    rw [native_iso f, hf]
  rw [he, side_compl_card, cycle_side_card hc, hsame] at hbound
  rw [hub_score hG h c.start_mem_verts_toSubgraph hl, side_compl_card, cycle_side_card hc]
  refine hbound.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right ?_ ?_) _)
  · exact_mod_cast (show c.length - 2 < c.length - 1 by have := hc.three_le_length; omega)
  · exact_mod_cast Nat.sub_pos_of_lt hproper

private theorem dist_split
    (e : cycleGraph c.length ≃g c.toSubgraph.coe) {a x : c.toSubgraph.verts}
    (r : G.Walk a.val u) (hr : r.toSubgraph ≤ c.toSubgraph) (hlen : r.length = G.dist a.val u)
    (hx : x.val ∈ r.support) :
    let b : c.toSubgraph.verts := ⟨u,c.start_mem_verts_toSubgraph⟩
    (cycleGraph c.length).dist (e.symm a) (e.symm b) =
      (cycleGraph c.length).dist (e.symm a) (e.symm x) +
        (cycleGraph c.length).dist (e.symm x) (e.symm b) := by
  classical
  let b : c.toSubgraph.verts := ⟨u,c.start_mem_verts_toSubgraph⟩
  have lift_dist {y z : c.toSubgraph.verts} (w : G.Walk y.val z.val) (hw : w.toSubgraph ≤ c.toSubgraph)
      (hwlen : w.length = G.dist y.val z.val) : c.toSubgraph.coe.dist y z = w.length := by
    let q : c.toSubgraph.coe.Walk y z := w.mapToSubgraph.map (Subgraph.inclusion hw)
    have hq : q.length = w.length := by
      have hbase := Walk.length_map w.toSubgraph.hom w.mapToSubgraph
      rw [w.map_mapToSubgraph_hom] at hbase
      exact (Walk.length_map (Subgraph.inclusion hw) w.mapToSubgraph).trans hbase.symm
    apply le_antisymm (hq ▸ c.toSubgraph.coe.dist_le q)
    obtain ⟨t,ht⟩ := (cycle_preconnected (c := c) y z).exists_walk_length_eq_dist
    have hle := G.dist_le (t.map c.toSubgraph.hom)
    rw [Walk.length_map, ht] at hle
    exact hwlen ▸ hle
  let l := r.takeUntil x.val hx
  let q := r.dropUntil x.val hx
  have hs : l.append q = r := r.take_spec hx
  have hsub : l.toSubgraph ⊔ q.toSubgraph ≤ c.toSubgraph := by
    rwa [← Walk.toSubgraph_append, hs]
  have hlo : l.length = G.dist a.val x.val :=
    length_eq_dist_of_subwalk hlen (r.isSubwalk_takeUntil hx)
  have hqo : q.length = G.dist x.val u :=
    length_eq_dist_of_subwalk hlen (r.isSubwalk_dropUntil hx)
  dsimp
  rw [← iso_dist e.symm a b, ← iso_dist e.symm a x, ← iso_dist e.symm x b]
  rw [lift_dist (y := a) (z := b) r hr hlen,
    lift_dist (y := a) (z := x) l (le_sup_left.trans hsub) hlo,
    lift_dist (y := x) (z := b) q (le_sup_right.trans hsub) hqo]
  rw [← hs, Walk.length_append]

theorem small_attachment_nonhub_le (hG : G.Connected) (h : Separates c.toSubgraph T u)
    (ht : u ∈ T.verts) (hc : c.IsCycle) (h₇ : c.length ≤ 7)
    {x : V} (hx : x ∈ c.toSubgraph.verts) (hxu : x ≠ u) :
    MostafaSpearmanGraph.betweenness G x ≤ cycleScoreTable c.length +
      (if c.length = 3 then (0 : ℚ) else 2) * ((Fintype.card V - c.length : ℕ) : ℚ) := by
  classical
  obtain ⟨e⟩ := cycle_subgraph_iso hc
  let a : c.toSubgraph.verts := ⟨u,c.start_mem_verts_toSubgraph⟩
  let y : c.toSubgraph.verts := ⟨x,hx⟩
  let f : Fin c.length ↪ V := ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  let eligible := (eligibleOnCycle (e.symm a) (e.symm y)).map f
  have hb := nonhub_score_le hG h a.property hx hxu eligible (by
    intro i hi j hj hn
    by_cases hix : i = x
    · simp [weight_mk, endpointWeight, hix]
    by_cases hiu : i = u
    · apply weight_eq_zero_of_avoids
      intro w hw hm
      have hp := w.isPath_of_length_eq_dist (mem_geodesics.mp hw)
      have hwT := h.swap.path_le w hp (hiu.symm ▸ ht)
        ((h.verts_cover hG a.property j).resolve_left hj)
      exact hxu (h.common hx (hwT.left (w.mem_verts_toSubgraph.mpr hm)))
    · apply weight_eq_zero_of_avoids
      intro w hw hm
      obtain ⟨r,hr,hlen,hy⟩ := cross_segment hG h a.property ht hx hxu hi hj w
        (mem_geodesics.mp hw) hm
      let z : c.toSubgraph.verts := ⟨i,hi⟩
      apply hn
      apply mem_map.mpr
      refine ⟨e.symm z, mem_eligibleOnCycle.mpr ⟨?_,?_,?_⟩, ?_⟩
      · exact fun he => hix (congrArg Subtype.val (e.symm.injective he))
      · exact fun he => hiu (congrArg Subtype.val (e.symm.injective he))
      · exact dist_split e (a := z) (x := y) r hr hlen hy
      · exact congrArg Subtype.val (e.apply_symm_apply z))
  rw [within_transport h e y, small_cycle_score hc.three_le_length h₇, card_map,
    side_compl_card, cycle_side_card hc] at hb
  refine hb.trans (add_le_add_right ?_ _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hn := small_cycle_eligible hc.three_le_length h₇ (e.symm a) (e.symm y)
    (fun he => hxu (congrArg Subtype.val (e.symm.injective he)))
  split_ifs at hn ⊢ <;> exact_mod_cast hn

end
end MostafaBarbell
