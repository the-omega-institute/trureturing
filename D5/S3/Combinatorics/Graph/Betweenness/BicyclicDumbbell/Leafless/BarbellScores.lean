/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/BarbellScores
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compare betweenness along the end cycles of a barbell. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.TwoBranchRouting
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Cycle
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Scores

open SimpleGraph Finset MostafaGeometry MostafaWedge
open scoped BigOperators Sym2

namespace MostafaBarbell

noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

def onSide (A : Set V) : Finset V := by
  classical exact univ.filter (· ∈ A)

@[simp] theorem mem_onSide {A : Set V} {x : V} : x ∈ onSide A ↔ x ∈ A := by
  classical simp [onSide]

theorem side_compl_card (A : Set V) :
    (onSide Aᶜ).card = Fintype.card V - (onSide A).card := by
  classical
  rw [show onSide Aᶜ = (onSide A)ᶜ by ext; simp, card_compl]

theorem cycle_side_card {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    (onSide c.toSubgraph.verts).card = c.length := by
  classical
  have he : onSide c.toSubgraph.verts = c.tail.support.toFinset := by
    ext x
    rw [mem_onSide, c.mem_verts_toSubgraph, ← c.cons_support_tail hc.not_nil,
      List.mem_cons, List.mem_toFinset]
    exact ⟨fun h => h.elim (fun e => e ▸ c.tail.end_mem_support) id, Or.inr⟩
  rw [he, List.toFinset_card_of_nodup hc.isPath_tail.support_nodup, Walk.length_support]
  exact c.length_tail_add_one hc.not_nil

theorem cycle_preconnected {u : V} {c : G.Walk u u} : c.toSubgraph.coe.Preconnected := by
  exact c.toSubgraph_connected.coe.preconnected

/-- Split the native unordered-pair sum into the two sides and their cross pairs. -/
theorem sum_pairs_partition (A : Set V) (w : Sym2 V → ℚ) :
    (∑ e ∈ pairsWithin (Set.univ : Set V), w e) =
      (∑ e ∈ pairsWithin A, w e) + (∑ e ∈ pairsWithin Aᶜ, w e) +
        ∑ ab ∈ onSide A ×ˢ onSide Aᶜ, w s(ab.1, ab.2) := by
  classical
  let cross := (onSide A ×ˢ onSide Aᶜ).image fun ab => s(ab.1, ab.2)
  have cross_mem (a b : V) : s(a, b) ∈ cross ↔
      (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) := by
    simp only [cross, mem_image, Prod.exists, mem_product, mem_onSide, Set.mem_compl_iff,
      Sym2.eq_iff]
    constructor
    · rintro ⟨x,y,h,he | he⟩
      · exact Or.inl (he.1 ▸ he.2 ▸ h)
      · exact Or.inr (he.1 ▸ he.2 ▸ h)
    · rintro (h | h)
      · exact ⟨a,b,h,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨b,a,h,Or.inr ⟨rfl,rfl⟩⟩
  have h₁ : Disjoint (pairsWithin A) (pairsWithin Aᶜ) := by
    rw [Finset.disjoint_left]
    intro e he he'
    induction e using Sym2.ind with
    | _ a b => exact (mem_pairsWithin.mp he').2.1 (mem_pairsWithin.mp he).2.1
  have h₂ : Disjoint (pairsWithin A ∪ pairsWithin Aᶜ) cross := by
    rw [Finset.disjoint_left]
    intro e he he'
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_union, mem_pairsWithin, Set.mem_compl_iff, cross_mem] at he he'
      tauto
  have hcover : pairsWithin (Set.univ : Set V) = pairsWithin A ∪ pairsWithin Aᶜ ∪ cross := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_union, mem_pairsWithin, Set.mem_univ, and_true, Set.mem_compl_iff, cross_mem]
      by_cases h : a = b
      · subst b
        tauto
      · tauto
  rw [hcover, sum_union h₂, sum_union h₁]
  congr 1
  symm
  change (∑ ab ∈ onSide A ×ˢ onSide Aᶜ, w s(ab.1, ab.2)) = ∑ e ∈ cross, w e
  symm
  refine sum_image (s := onSide A ×ˢ onSide Aᶜ) (g := fun ab => s(ab.1, ab.2)) ?_
  intro ab hab cd hcd he
  obtain ⟨a,b⟩ := ab
  obtain ⟨c,d⟩ := cd
  have hab' : a ∈ A ∧ b ∉ A := by simpa using hab
  have hcd' : c ∈ A ∧ d ∉ A := by simpa using hcd
  rcases Sym2.eq_iff.mp he with h | h
  · exact Prod.ext h.1 h.2
  · exact (hab'.2 (by simpa only [show c = b from h.2.symm] using hcd'.1)).elim

variable {S T : G.Subgraph} {hub : V}

private theorem outside_mem (hG : G.Connected) (h : Separates S T hub) (hh : hub ∈ S.verts)
    {y : V} (hy : y ∉ S.verts) : y ∈ T.verts :=
  (h.verts_cover hG hh y).resolve_left hy

theorem cross_segment (hG : G.Connected) (h : Separates S T hub)
    (hh : hub ∈ S.verts) (ht : hub ∈ T.verts)
    {x a b : V} (hx : x ∈ S.verts) (hxh : x ≠ hub) (ha : a ∈ S.verts) (hb : b ∉ S.verts)
    (w : G.Walk a b) (hw : w.length = G.dist a b) (hxw : x ∈ w.support) :
    ∃ r : G.Walk a hub, r.toSubgraph ≤ S ∧ r.length = G.dist a hub ∧ x ∈ r.support := by
  classical
  have hm := h.hub_mem_cross w ha (outside_mem hG h hh hb) (fun e => hb (e ▸ hh))
  have hp := w.isPath_of_length_eq_dist hw
  have hr := h.path_le _ (hp.takeUntil hm) ha hh
  have hd := h.swap.path_le _ (hp.dropUntil hm) ht (outside_mem hG h hh hb)
  refine ⟨w.takeUntil hub hm, hr, length_eq_dist_of_subwalk hw (w.isSubwalk_takeUntil hm), ?_⟩
  rw [← w.take_spec hm, Walk.mem_support_append_iff] at hxw
  exact hxw.resolve_right fun hm' => hxh (h.common hx (hd.left ((w.dropUntil hub hm).mem_verts_toSubgraph.mpr hm')))

private theorem hub_absent_of_unique_neighbor (h : ∀ {x y}, T.Adj hub x → T.Adj hub y → x = y)
    {a b : V} (ha : a ≠ hub) (hb : b ≠ hub)
    (w : G.Walk a b) (hw : w.IsPath) (hT : w.toSubgraph ≤ T) : hub ∉ w.support := by
  classical
  intro hm
  let l := w.takeUntil hub hm
  let r := w.dropUntil hub hm
  have hsplit : l.append r = w := w.take_spec hm
  have hs : l.toSubgraph ⊔ r.toSubgraph ≤ T := by rwa [← Walk.toSubgraph_append, hsplit]
  have hln := Walk.not_nil_of_ne ha.symm (p := l.reverse)
  have hrn := Walk.not_nil_of_ne hb.symm (p := r)
  have hla : T.Adj hub l.reverse.snd := by
    have hle : l.reverse.toSubgraph ≤ T := by simpa using (le_sup_left.trans hs : l.toSubgraph ≤ T)
    exact hle.right (l.reverse.toSubgraph_adj_snd hln)
  have hra : T.Adj hub r.snd := (le_sup_right.trans hs).right (r.toSubgraph_adj_snd hrn)
  have he := h hla hra
  have hlm : l.reverse.snd ∈ l.support := by
    have hn := List.mem_of_mem_tail (l.reverse.snd_mem_tail_support hln)
    simpa only [Walk.support_reverse, List.mem_reverse] using hn
  have hd : (l.append r).IsPath := hsplit ▸ hw
  have hrm : r.snd ∈ r.tail.support := by
    simpa only [Walk.support_tail_of_not_nil _ hrn] using r.snd_mem_tail_support hrn
  exact List.disjoint_left.mp (hd.disjoint_support_of_append hrn) hlm (by rw [he]; exact hrm)

private theorem cross_hub_score (hG : G.Connected) (h : Separates S T hub) (hh : hub ∈ S.verts) :
    (∑ ab ∈ onSide S.verts ×ˢ onSide S.vertsᶜ, weight G hub s(ab.1,ab.2)) =
      (((onSide S.verts).card - 1 : ℕ) : ℚ) * (onSide S.vertsᶜ).card := by
  classical
  rw [sum_product]
  have hcross (a : V) (ha : a ∈ onSide S.verts) :
      (∑ b ∈ onSide S.vertsᶜ, weight G hub s(a,b)) =
        if a = hub then 0 else ((onSide S.vertsᶜ).card : ℚ) := by
    split_ifs with he
    · subst a
      apply sum_eq_zero
      intro b _
      simp [weight_mk, endpointWeight]
    · rw [show ((onSide S.vertsᶜ).card : ℚ) = ∑ _ ∈ onSide S.vertsᶜ, (1 : ℚ) by simp]
      apply sum_congr rfl
      intro b hb
      have hb' : b ∉ S.verts := mem_onSide.mp hb
      exact weight_eq_one hG he (fun e => hb' (e ▸ hh))
        (fun w => h.hub_mem_cross w (mem_onSide.mp ha) (outside_mem hG h hh hb')
          (fun e => hb' (e ▸ hh)))
  rw [sum_congr rfl hcross]
  have hmem : hub ∈ onSide S.verts := mem_onSide.mpr hh
  rw [← sum_erase_add _ _ hmem]
  simp only [ite_true, add_zero]
  rw [show (∑ a ∈ (onSide S.verts).erase hub,
      if a = hub then (0 : ℚ) else ((onSide S.vertsᶜ).card : ℚ)) =
      ∑ _ ∈ (onSide S.verts).erase hub, ((onSide S.vertsᶜ).card : ℚ) by
    exact sum_congr rfl (fun a ha => ite_eq_right (mem_erase.mp ha).1)]
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hmem]

theorem separator_score_lower (hG : G.Connected) (h : Separates S T hub) (hh : hub ∈ S.verts) :
    (((onSide S.verts).card - 1 : ℕ) : ℚ) * (onSide S.vertsᶜ).card ≤
      MostafaSpearmanGraph.betweenness G hub := by
  rw [native_eq_sum_weight, sum_pairs_partition S.verts, cross_hub_score hG h hh]
  apply le_add_of_nonneg_left
  exact add_nonneg (sum_nonneg fun q _ => weight_nonneg hub q)
    (sum_nonneg fun q _ => weight_nonneg hub q)

theorem hub_score (hG : G.Connected) (h : Separates S T hub) (hh : hub ∈ S.verts)
    (hLeaf : ∀ {x y}, T.Adj hub x → T.Adj hub y → x = y) :
    MostafaSpearmanGraph.betweenness G hub =
      (∑ e ∈ pairsWithin S.verts, weight G hub e) +
        (((onSide S.verts).card - 1 : ℕ) : ℚ) * (onSide S.vertsᶜ).card := by
  classical
  have zero_out : (∑ e ∈ pairsWithin S.vertsᶜ, weight G hub e) = 0 := by
    apply sum_eq_zero
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, ha, hb⟩ := mem_pairsWithin.mp he
      apply weight_eq_zero_of_avoids
      intro w hw
      have hp := w.isPath_of_length_eq_dist (mem_geodesics.mp hw)
      exact hub_absent_of_unique_neighbor (T := T) (hub := hub) hLeaf (fun e : a = hub => ha (by simpa only [e] using hh)) (fun e : b = hub => hb (by simpa only [e] using hh))
        w hp (h.swap.path_le w hp (outside_mem hG h hh ha) (outside_mem hG h hh hb))
  rw [native_eq_sum_weight, sum_pairs_partition S.verts, zero_out, add_zero, cross_hub_score hG h hh]

theorem nonhub_score_le (hG : G.Connected) (h : Separates S T hub)
    (hh : hub ∈ S.verts) {x : V} (hx : x ∈ S.verts) (hxh : x ≠ hub)
    (eligible : Finset V)
    (hzero : ∀ a ∈ S.verts, ∀ b ∉ S.verts, a ∉ eligible → weight G x s(a,b) = 0) :
    MostafaSpearmanGraph.betweenness G x ≤
      (∑ e ∈ pairsWithin S.verts, weight G x e) +
        (eligible.card : ℚ) * (onSide S.vertsᶜ).card := by
  classical
  have zero_out : (∑ e ∈ pairsWithin S.vertsᶜ, weight G x e) = 0 := by
    apply sum_eq_zero
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, ha, hb⟩ := mem_pairsWithin.mp he
      apply weight_eq_zero_of_avoids
      intro w hw hxw
      have hp := w.isPath_of_length_eq_dist (mem_geodesics.mp hw)
      have hle := h.swap.path_le w hp (outside_mem hG h hh ha) (outside_mem hG h hh hb)
      exact hxh (h.common hx (hle.left (w.mem_verts_toSubgraph.mpr hxw)))
  rw [native_eq_sum_weight, sum_pairs_partition S.verts, zero_out, add_zero]
  apply add_le_add_right
  calc
    _ = ∑ ab ∈ (onSide S.verts ×ˢ onSide S.vertsᶜ).filter (fun ab => ab.1 ∈ eligible),
        weight G x s(ab.1,ab.2) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro ab hab hn
      simp only [mem_filter, hab, true_and] at hn
      simp only [mem_product, mem_onSide, Set.mem_compl_iff] at hab
      exact hzero _ hab.1 _ hab.2 hn
    _ ≤ ∑ _ ∈ eligible ×ˢ onSide S.vertsᶜ, (1 : ℚ) := by
      apply (sum_le_sum_of_subset_of_nonneg ?_ (fun ab _ _ => weight_nonneg x s(ab.1,ab.2))).trans
        (sum_le_sum fun ab _ => weight_le_one hG x ab.1 ab.2)
      intro ab hab
      simp only [mem_filter, mem_product] at hab ⊢
      exact ⟨hab.2, hab.1.2⟩
    _ = _ := by simp

end
end MostafaBarbell
