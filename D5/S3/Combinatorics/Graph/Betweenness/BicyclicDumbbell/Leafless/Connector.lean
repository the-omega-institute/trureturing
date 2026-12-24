/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/Connector
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compare betweenness of connector vertices with the branch scores. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.BarbellScores

open SimpleGraph Finset MostafaWedge
open scoped Sym2

namespace MostafaBarbell

noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
variable {u v x : V} {c : G.Walk u u} {d : G.Walk v v}

private theorem split_support_common [DecidableEq V] (p : G.Path u v) (hx : x ∈ p.val.support)
    {a : V} (hl : a ∈ (p.val.takeUntil x hx).support)
    (hr : a ∈ (p.val.dropUntil x hx).support) : a = x := by
  let l := p.val.takeUntil x hx
  let r := p.val.dropUntil x hx
  change a ∈ l.support at hl
  change a ∈ r.support at hr
  by_contra hax
  have hn : ¬ r.Nil := by
    intro h
    exact hax (by simpa only [Walk.nil_iff_support_eq.mp h, List.mem_singleton] using hr)
  have hp : (l.append r).IsPath := p.val.take_spec hx ▸ p.property
  have hrt : a ∈ r.tail.support := by
    rw [← r.cons_support_tail hn] at hr
    exact (List.mem_cons.mp hr).resolve_left hax
  exact List.disjoint_left.mp (hp.disjoint_support_of_append hn) hl hrt

/-- Splitting the existing connector gives a vertex separator at any of its vertices. -/
theorem connector_separates [DecidableEq V] (p : G.Path u v) (hx : x ∈ p.val.support)
    (hcd : ∀ a, a ∈ c.support → a ∉ d.support)
    (hcp : ∀ a, a ∈ c.support → a ∈ p.val.support → a = u)
    (hdp : ∀ a, a ∈ d.support → a ∈ p.val.support → a = v)
    (hcover : c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet) :
    Separates (c.toSubgraph ⊔ (p.val.takeUntil x hx).toSubgraph)
      (d.toSubgraph ⊔ (p.val.dropUntil x hx).toSubgraph) x := by
  let l := p.val.takeUntil x hx
  let r := p.val.dropUntil x hx
  have hsplit : p.val.toSubgraph = l.toSubgraph ⊔ r.toSubgraph := by
    rw [← Walk.toSubgraph_append, p.val.take_spec hx]
  obtain ⟨h, _⟩ := MostafaTwoBranches.attached_separations c d p hcd hcp hdp hcover
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hw := h.adj_cover hab
    rw [hsplit, Subgraph.sup_adj, Subgraph.sup_adj] at hw
    simp only [Subgraph.sup_adj]
    tauto
  · intro a ha hb
    change a ∈ c.toSubgraph.verts ∨ a ∈ l.toSubgraph.verts at ha
    change a ∈ d.toSubgraph.verts ∨ a ∈ r.toSubgraph.verts at hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hcd _ (c.mem_verts_toSubgraph.mp ha) (d.mem_verts_toSubgraph.mp hb)).elim
    · have hm := r.mem_verts_toSubgraph.mp hb
      have he := hcp a (c.mem_verts_toSubgraph.mp ha)
        (p.val.support_dropUntil_subset_support hx hm)
      exact split_support_common p hx (he.symm ▸ l.start_mem_support) hm
    · have hm := l.mem_verts_toSubgraph.mp ha
      have he := hdp a (d.mem_verts_toSubgraph.mp hb)
        (p.val.support_takeUntil_subset_support hx hm)
      exact split_support_common p hx hm (he.symm ▸ r.end_mem_support)
    · exact split_support_common p hx (l.mem_verts_toSubgraph.mp ha) (r.mem_verts_toSubgraph.mp hb)

theorem connector_score_gt (hG : G.Connected) (p : G.Path u v) (hx : x ∈ p.val.support)
    (hxu : x ≠ u) (hxv : x ≠ v) (hn : 10 ≤ Fintype.card V)
    (hc : c.IsCycle) (hd : d.IsCycle)
    (hcd : ∀ a, a ∈ c.support → a ∉ d.support)
    (hcp : ∀ a, a ∈ c.support → a ∈ p.val.support → a = u)
    (hdp : ∀ a, a ∈ d.support → a ∈ p.val.support → a = v)
    (hcover : c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet) :
    (2 : ℚ) * (Fintype.card V - 3) < MostafaSpearmanGraph.betweenness G x := by
  classical
  let S := c.toSubgraph ⊔ (p.val.takeUntil x hx).toSubgraph
  let T := d.toSubgraph ⊔ (p.val.dropUntil x hx).toSubgraph
  have h : Separates S T x := connector_separates p hx hcd hcp hdp hcover
  have hxs : x ∈ S.verts := Or.inr (p.val.takeUntil x hx).end_mem_verts_toSubgraph
  let a := ((onSide S.verts).erase x).card
  let b := (onSide S.vertsᶜ).card
  have hca : c.length ≤ a := by
    rw [← cycle_side_card hc]
    apply card_le_card
    intro z hz
    have hz' := mem_onSide.mp hz
    refine mem_erase.mpr ⟨?_, mem_onSide.mpr (Or.inl hz')⟩
    intro he
    exact hxu (hcp x (c.mem_verts_toSubgraph.mp (he ▸ hz')) hx)
  have hdb : d.length ≤ b := by
    rw [← cycle_side_card hd]
    apply card_le_card
    intro z hz
    have hz' := mem_onSide.mp hz
    apply mem_onSide.mpr
    intro hzS
    have he := h.common hzS (Or.inl hz')
    exact hxv (hdp x (d.mem_verts_toSubgraph.mp (he ▸ hz')) hx)
  have ha : 3 ≤ a := hc.three_le_length.trans hca
  have hb : 3 ≤ b := hd.three_le_length.trans hdb
  have hmem : x ∈ onSide S.verts := mem_onSide.mpr hxs
  have ha' : a = (onSide S.verts).card - 1 := card_erase_of_mem hmem
  have hab : a + b + 1 = Fintype.card V := by
    have hle := card_le_univ (s := onSide S.verts)
    have hpos := card_pos.mpr ⟨x,hmem⟩
    dsimp [b]
    rw [side_compl_card, ha']
    omega
  have hlower := separator_score_lower hG h hxs
  change (((onSide S.verts).card - 1 : ℕ) : ℚ) * (b : ℚ) ≤ _ at hlower
  rw [← ha'] at hlower
  have haQ : (3 : ℚ) ≤ a := by exact_mod_cast ha
  have hbQ : (3 : ℚ) ≤ b := by exact_mod_cast hb
  have hnQ : (10 : ℚ) ≤ Fintype.card V := by exact_mod_cast hn
  have habQ : (a : ℚ) + b + 1 = Fintype.card V := by exact_mod_cast hab
  nlinarith [mul_nonneg (sub_nonneg.mpr haQ) (sub_nonneg.mpr hbQ)]

/-- Every vertex outside the two cycles lies on the previously classified connector. -/
theorem mem_connector_of_outside (hG : G.Connected) (p : G.Path u v) {z : V}
    (hcd : ∀ a, a ∈ c.support → a ∉ d.support)
    (hcp : ∀ a, a ∈ c.support → a ∈ p.val.support → a = u)
    (hdp : ∀ a, a ∈ d.support → a ∈ p.val.support → a = v)
    (hcover : c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet)
    (hz₁ : z ∉ c.support) (hz₂ : z ∉ d.support) : z ∈ p.val.support := by
  obtain ⟨h,_⟩ := MostafaTwoBranches.attached_separations c d p hcd hcp hdp hcover
  rcases (h.verts_cover hG c.start_mem_verts_toSubgraph z).resolve_left
    (fun h => hz₁ (c.mem_verts_toSubgraph.mp h)) with h | h
  · exact p.val.mem_verts_toSubgraph.mp h
  · exact (hz₂ (d.mem_verts_toSubgraph.mp h)).elim

end
end MostafaBarbell
