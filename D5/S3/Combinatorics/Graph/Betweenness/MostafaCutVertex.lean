/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaCutVertex
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Show that perfect Kendall reversal rules out maximum-degree cut vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaPerfectReversal
import Mathlib.Data.Sym.Card

/-! A vertex that minimizes native betweenness cannot be a cut vertex.
Perfect Kendall reversal makes every maximum-degree vertex a minimizer. -/

open SimpleGraph Finset
open scoped BigOperators Sym2

namespace MostafaSpearmanGraph

open MostafaGeometry

noncomputable section

variable {V : Type*} {G : SimpleGraph V}

private def reachableAvoiding (G : SimpleGraph V) (v s t : V) : Prop :=
  ∃ p : G.Walk s t, v ∉ p.support

private theorem reachableAvoiding_symm {v s t : V} (h : reachableAvoiding G v s t) :
    reachableAvoiding G v t s := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa only [Walk.support_reverse, List.mem_reverse] using hp⟩

private theorem reachableAvoiding_trans {v s t u : V}
    (hst : reachableAvoiding G v s t) (htu : reachableAvoiding G v t u) :
    reachableAvoiding G v s u := by
  obtain ⟨p, hp⟩ := hst
  obtain ⟨q, hq⟩ := htu
  exact ⟨p.append q, fun h => ((p.mem_support_append_iff q).mp h).elim hp hq⟩

private theorem reachableAvoiding_iff_induce {v s t : V} (hs : s ≠ v) (ht : t ≠ v) :
    reachableAvoiding G v s t ↔
      (G.induce ({v}ᶜ : Set V)).Reachable
        ⟨s, by simpa using hs⟩ ⟨t, by simpa using ht⟩ := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.induce _ ?_⟩
    intro x hx
    exact fun he => hp (he ▸ hx)
  · rintro ⟨p⟩
    let q := p.map (Embedding.induce ({v}ᶜ : Set V)).toHom
    have hq : v ∉ q.support := by
      simp only [q, Walk.support_map, List.mem_map]
      rintro ⟨x, _, he⟩
      exact x.property he
    exact ⟨q, hq⟩

variable [Fintype V]

/-- The component of `a` after deleting `v`, viewed as vertices of the original graph. -/
private def componentAway (G : SimpleGraph V) (v a : V) : Finset V := by
  classical
  exact univ.filter (reachableAvoiding G v a)

private theorem mem_componentAway {v a x : V} :
    x ∈ componentAway G v a ↔ reachableAvoiding G v a x := by
  classical
  simp [componentAway]

private theorem self_mem_componentAway {v a : V} (ha : a ≠ v) :
    a ∈ componentAway G v a :=
  mem_componentAway.mpr ⟨Walk.nil, by simpa [eq_comm] using ha⟩

private theorem cut_not_mem_componentAway (v a : V) : v ∉ componentAway G v a := by
  intro h
  obtain ⟨p, hp⟩ := mem_componentAway.mp h
  exact hp p.end_mem_support

private theorem componentAway_card_le_complement [DecidableEq V] {v a : V}
    (hcut : ¬ (G.induce ({v}ᶜ : Set V)).Preconnected)
    (hmin : ∀ x : V, x ≠ v → (componentAway G v a).card ≤ (componentAway G v x).card) :
    (componentAway G v a).card ≤ ((univ.erase v) \ componentAway G v a).card := by
  classical
  have hout : ∃ x : V, x ≠ v ∧ x ∉ componentAway G v a := by
    by_contra! hall
    apply hcut
    intro s t
    have hs : s.val ≠ v := s.property
    have ht : t.val ≠ v := t.property
    exact (reachableAvoiding_iff_induce hs ht).mp
      (reachableAvoiding_trans
        (reachableAvoiding_symm (mem_componentAway.mp (hall s.val hs)))
        (mem_componentAway.mp (hall t.val ht)))
  obtain ⟨x, hx, hxa⟩ := hout
  refine (hmin x hx).trans (card_le_card ?_)
  intro y hy
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
  · rintro rfl
    exact cut_not_mem_componentAway _ x hy
  · intro hya
    exact hxa (mem_componentAway.mpr
      (reachableAvoiding_trans (mem_componentAway.mp hya)
        (reachableAvoiding_symm (mem_componentAway.mp hy))))

private theorem cut_mem_support_of_crossing {v a s t : V}
    (hs : s ∈ componentAway G v a) (ht : t ∉ componentAway G v a)
    (p : G.Walk s t) : v ∈ p.support := by
  by_contra hv
  exact ht (mem_componentAway.mpr (reachableAvoiding_trans (mem_componentAway.mp hs) ⟨p, hv⟩))

section Geodesics

variable [DecidableEq V] [DecidableRel G.Adj]

/-- A shortest walk through a farthest vertex of the component cannot start outside it. -/
private theorem start_mem_componentAway_of_geodesic_through {v a w s t : V}
    (hw : w ∈ componentAway G v a)
    (hmax : ∀ z ∈ componentAway G v a, G.dist v z ≤ G.dist v w)
    (ht : t ≠ w) {p : G.Walk s t} (hp : p ∈ geodesics G s t)
    (hwp : w ∈ p.support) : s ∈ componentAway G v a := by
  by_contra hs
  let q := p.takeUntil w hwp
  let r := p.dropUntil w hwp
  have hsplit : q.append r = p := p.take_spec hwp
  have hvq : v ∈ q.support := by
    simpa only [Walk.support_reverse, List.mem_reverse] using
      cut_mem_support_of_crossing hw hs q.reverse
  have hvw : v ≠ w := by
    rintro rfl
    exact cut_not_mem_componentAway v a hw
  have hpath := p.isPath_of_length_eq_dist (mem_geodesics.mp hp)
  rw [← hsplit] at hpath
  have hvr : v ∉ r.support := fun h =>
    (hpath.ne_of_mem_support_of_append hvw hvq h) rfl
  have ht' : t ∈ componentAway G v a := mem_componentAway.mpr
    (reachableAvoiding_trans (mem_componentAway.mp hw) ⟨r, hvr⟩)
  let tail := (q.dropUntil v hvq).append r
  have hsub : tail.IsSubwalk p := by
    refine ⟨q.takeUntil v hvq, Walk.nil, ?_⟩
    simp only [tail, Walk.append_nil, Walk.append_assoc, Walk.take_spec, hsplit]
  have hlen := length_eq_dist_of_subwalk (mem_geodesics.mp hp) hsub
  have hle := G.dist_le (q.dropUntil v hvq)
  have hr : r.length ≠ 0 := fun h => ht (Walk.eq_of_length_eq_zero h).symm
  simp only [tail, Walk.length_append] at hlen
  have := hmax t ht'
  omega

private theorem endpoints_mem_componentAway_of_geodesic_through {v a w s t : V}
    (hw : w ∈ componentAway G v a)
    (hmax : ∀ z ∈ componentAway G v a, G.dist v z ≤ G.dist v w)
    (hs : s ≠ w) (ht : t ≠ w) {p : G.Walk s t} (hp : p ∈ geodesics G s t)
    (hwp : w ∈ p.support) : s ∈ componentAway G v a ∧ t ∈ componentAway G v a := by
  refine ⟨start_mem_componentAway_of_geodesic_through hw hmax ht hp hwp, ?_⟩
  have hrev : p.reverse ∈ geodesics G t s := by
    simpa only [mem_geodesics, Walk.length_reverse, dist_comm (G := G) (u := t) (v := s)]
      using hp
  exact start_mem_componentAway_of_geodesic_through hw hmax hs hrev
    (by simpa only [Walk.support_reverse, List.mem_reverse] using hwp)

end Geodesics

private def unorderedPairs (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact S.sym2.filter fun e => ¬ e.IsDiag

omit [Fintype V] in
private theorem mk_mem_unorderedPairs {S : Finset V} {s t : V} :
    s(s, t) ∈ unorderedPairs S ↔ s ∈ S ∧ t ∈ S ∧ s ≠ t := by
  simp only [unorderedPairs, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc]

omit [Fintype V] in
private theorem card_unorderedPairs (S : Finset V) :
    (unorderedPairs S).card = S.card.choose 2 := by
  classical
  have h : unorderedPairs S = S.offDiag.image Sym2.mk.uncurry := by
    ext e
    induction e using Sym2.ind with
    | _ s t =>
      rw [mk_mem_unorderedPairs]
      constructor
      · intro hst
        exact mem_image.mpr ⟨(s, t), mem_offDiag.mpr hst, rfl⟩
      · intro he
        obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_image.mp he
        change s(a, b) = s(s, t) at heq
        rcases mem_offDiag.mp hab with ⟨ha, hb, hne⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, hb, hne⟩
        · exact ⟨hb, ha, hne.symm⟩
  rw [h, Sym2.card_image_offDiag]

variable [DecidableRel G.Adj]

private def unorderedFraction (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Sym2 V → ℚ := by
  classical
  exact Sym2.lift ⟨pathFraction G v, pathFraction_swap (G := G) v⟩

private theorem unorderedFraction_nonneg (v : V) (e : Sym2 V) :
    0 ≤ unorderedFraction G v e := by
  classical
  induction e using Sym2.ind with
  | _ s t =>
    change 0 ≤ pathFraction G v s t
    unfold pathFraction
    positivity

private theorem unorderedFraction_le_one (hG : G.Connected) (v : V) (e : Sym2 V) :
    unorderedFraction G v e ≤ 1 := by
  classical
  induction e using Sym2.ind with
  | _ s t =>
    change pathFraction G v s t ≤ 1
    have hpos : 0 < ((geodesics G s t).card : ℚ) := by
      exact_mod_cast geodesics_card_pos hG s t
    rw [pathFraction, div_le_iff₀ hpos, one_mul]
    exact_mod_cast card_filter_le _ _

private theorem unorderedFraction_eq_one (hG : G.Connected) {v s t : V}
    (h : ∀ p : G.Walk s t, v ∈ p.support) : unorderedFraction G v s(s, t) = 1 := by
  classical
  change pathFraction G v s t = 1
  have hpos : 0 < ((geodesics G s t).card : ℚ) := by
    exact_mod_cast geodesics_card_pos hG s t
  rw [pathFraction, throughCount, filter_true_of_mem (fun p _ => h p), div_self hpos.ne']

private theorem unorderedFraction_eq_zero {v s t : V}
    (h : ∀ p ∈ @geodesics V _ (Classical.decEq V) G _ s t, v ∉ (p : G.Walk s t).support) :
    unorderedFraction G v s(s, t) = 0 := by
  classical
  change pathFraction G v s t = 0
  rw [pathFraction, throughCount, filter_false_of_mem h, card_empty, Nat.cast_zero, zero_div]

private theorem betweenness_cut_lower (hG : G.Connected) (v a : V) :
    letI : DecidableEq V := Classical.decEq V
    ((componentAway G v a).card : ℚ) *
        (((univ.erase v) \ componentAway G v a).card : ℚ) ≤ betweenness G v := by
  classical
  let S := componentAway G v a
  let T := (univ.erase v) \ S
  let f : V × V → Sym2 V := fun p => s(p.1, p.2)
  let C := (S ×ˢ T).image f
  have hinj : Set.InjOn f (↑(S ×ˢ T) : Set (V × V)) := by
    intro p hp q hq h
    have hp' := mem_product.mp (mem_coe.mp hp)
    have hq' := mem_product.mp (mem_coe.mp hq)
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext h₁ h₂
    · exact ((mem_sdiff.mp hq'.2).2 (h₁ ▸ hp'.1)).elim
  have hcard : C.card = S.card * T.card := by
    change ((S ×ˢ T).image f).card = S.card * T.card
    rw [card_image_of_injOn hinj, card_product]
  have hsub : C ⊆ unorderedPairs (univ.erase v) := by
    intro e he
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.mp he
    have ⟨hs, ht⟩ := mem_product.mp hst
    have hvs : s ≠ v := by
      intro h
      exact cut_not_mem_componentAway v a (h ▸ hs)
    exact mk_mem_unorderedPairs.mpr ⟨mem_erase.mpr ⟨hvs, mem_univ _⟩,
      (mem_sdiff.mp ht).1, fun h => (mem_sdiff.mp ht).2 (h ▸ hs)⟩
  have hone (e) (he : e ∈ C) : unorderedFraction G v e = 1 := by
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.mp he
    have ⟨hs, ht⟩ := mem_product.mp hst
    exact unorderedFraction_eq_one hG (cut_mem_support_of_crossing hs (mem_sdiff.mp ht).2)
  change (S.card : ℚ) * (T.card : ℚ) ≤
    ∑ e ∈ unorderedPairs (univ.erase v), unorderedFraction G v e
  calc
    _ = (C.card : ℚ) := by rw [hcard, Nat.cast_mul]
    _ = ∑ e ∈ C, unorderedFraction G v e := by simp [sum_congr rfl hone]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => unorderedFraction_nonneg v e)

private theorem betweenness_farthest_upper (hG : G.Connected) {v a w : V}
    (hw : w ∈ componentAway G v a)
    (hmax : ∀ z ∈ componentAway G v a, G.dist v z ≤ G.dist v w) :
    letI : DecidableEq V := Classical.decEq V
    betweenness G w ≤ (((componentAway G v a).erase w).card.choose 2 : ℚ) := by
  classical
  let A := unorderedPairs ((componentAway G v a).erase w)
  let B := unorderedPairs (univ.erase w)
  have hsub : A ⊆ B := by
    intro e
    induction e using Sym2.ind with
    | _ s t =>
      simp only [A, B, mk_mem_unorderedPairs, mem_erase, mem_univ, and_true]
      exact fun ⟨⟨hs, _⟩, ⟨ht, _⟩, hne⟩ => ⟨hs, ht, hne⟩
  have hzero : ∀ e ∈ B, e ∉ A → unorderedFraction G w e = 0 := by
    intro e
    induction e using Sym2.ind with
    | _ s t =>
      intro he hnot
      have ⟨hs, ht, hst⟩ := mk_mem_unorderedPairs.mp he
      apply unorderedFraction_eq_zero
      intro p hp hwp
      have ⟨hs', ht'⟩ := endpoints_mem_componentAway_of_geodesic_through hw hmax
        (ne_of_mem_erase hs) (ne_of_mem_erase ht) hp hwp
      exact hnot (mk_mem_unorderedPairs.mpr
        ⟨mem_erase.mpr ⟨ne_of_mem_erase hs, hs'⟩,
          mem_erase.mpr ⟨ne_of_mem_erase ht, ht'⟩, hst⟩)
  change (∑ e ∈ B, unorderedFraction G w e) ≤ _
  rw [← sum_subset hsub hzero]
  calc
    _ ≤ ∑ _e ∈ A, (1 : ℚ) := sum_le_sum (fun e _ => unorderedFraction_le_one hG w e)
    _ = _ := by simp [A, card_unorderedPairs]

/-- If deleting `v` disconnects a connected graph, some vertex has strictly lower betweenness. -/
private theorem exists_betweenness_lt_of_cut_vertex (hG : G.Connected) (v : V)
    (hcut : ¬ (G.induce ({v}ᶜ : Set V)).Preconnected) :
    ∃ w : V, betweenness G w < betweenness G v := by
  classical
  have hne : (univ.erase v : Finset V).Nonempty := by
    by_contra! h
    apply hcut
    intro s t
    have hs : s.val ∈ (univ.erase v : Finset V) :=
      mem_erase.mpr ⟨s.property, mem_univ _⟩
    rw [h] at hs
    exact (notMem_empty _ hs).elim
  obtain ⟨a, ha, hmin⟩ := exists_min_image (univ.erase v)
    (fun a => (componentAway G v a).card) hne
  let S := componentAway G v a
  have hSa : a ∈ S := self_mem_componentAway (ne_of_mem_erase ha)
  obtain ⟨w, hw, hmax⟩ := exists_max_image S (G.dist v) ⟨a, hSa⟩
  have hcard : S.card ≤ ((univ.erase v) \ S).card :=
    componentAway_card_le_complement hcut (fun x hx => hmin x (mem_erase.mpr ⟨hx, mem_univ _⟩))
  have hlt : (S.erase w).card < S.card := card_erase_lt_of_mem hw
  have hchoose : (S.erase w).card.choose 2 ≤ (S.erase w).card * S.card := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
  have hmul : (S.erase w).card * S.card < S.card * ((univ.erase v) \ S).card :=
    (Nat.mul_lt_mul_of_pos_right hlt (card_pos.mpr ⟨a, hSa⟩)).trans_le
      (Nat.mul_le_mul_left _ hcard)
  refine ⟨w, (betweenness_farthest_upper hG hw hmax).trans_lt ?_⟩
  apply lt_of_lt_of_le _ (betweenness_cut_lower hG v a)
  exact_mod_cast hchoose.trans_lt hmul

/-- Deleting a global betweenness minimizer leaves all remaining vertices mutually reachable. -/
private theorem preconnected_induce_compl_of_betweenness_minimizer (hG : G.Connected) (v : V)
    (hmin : ∀ w : V, betweenness G v ≤ betweenness G w) :
    (G.induce ({v}ᶜ : Set V)).Preconnected := by
  by_contra hcut
  obtain ⟨w, hw⟩ := exists_betweenness_lt_of_cut_vertex hG v hcut
  exact (not_lt_of_ge (hmin w)) hw

end

end MostafaSpearmanGraph

namespace MostafaPerfectReversal

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem degreeTies_eq_zero_of_tauB_eq_neg_one (d : V → ℕ) (b : V → ℚ)
    (hpos : 0 < tauDenominator d b) (htau : tauB d b = -1) : degreeTies d b = 0 := by
  let c : ℝ := concordant d b
  let e : ℝ := discordant d b
  let t : ℝ := scoreTies d b
  let u : ℝ := degreeTies d b
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have he : 0 ≤ e := Nat.cast_nonneg _
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hden : tauDenominator d b = e - c := by
    have h := (div_eq_iff hpos.ne').mp htau
    change c - e = -1 * tauDenominator d b at h
    linarith
  have hsum : 0 < c + e := by linarith
  have hsq : (tauDenominator d b) ^ 2 = (c + e + t) * (c + e + u) :=
    Real.sq_sqrt (mul_nonneg (add_nonneg hsum.le ht) (add_nonneg hsum.le hu))
  have hle : (c + e) * (c + e + u) ≤ (c + e + t) * (c + e + u) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) (add_nonneg hsum.le hu)
  have hu0 : u = 0 := by
    by_contra h
    have hprod : 0 < (c + e) * u := mul_pos hsum (lt_of_le_of_ne hu (fun h' => h h'.symm))
    have hce := mul_nonneg hc he
    rw [hden] at hsq
    nlinarith
  dsimp [u] at hu0
  exact_mod_cast hu0

/-- At perfect Kendall reversal, equal degrees have equal scores. -/
private theorem score_eq_of_degree_eq_of_tauB_eq_neg_one (d : V → ℕ) (b : V → ℚ)
    (hpos : 0 < tauDenominator d b) (htau : tauB d b = -1)
    {x y : V} (hd : d x = d y) : b x = b y := by
  by_contra hb
  have hxy : x ≠ y := fun h => hb (congrArg b h)
  have ht : 0 < degreeTies d b := by
    apply card_pos.mpr
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨(x, y), mem_filter.mpr ⟨by simp [pairs, h], hd, hb⟩⟩
    · exact ⟨(y, x), mem_filter.mpr ⟨by simp [pairs, h], hd.symm, fun hb' => hb hb'.symm⟩⟩
  exact ht.ne' (degreeTies_eq_zero_of_tauB_eq_neg_one d b hpos htau)

open MostafaSpearmanGraph

/-- Under perfect Kendall reversal, deleting a vertex of maximum degree preserves reachability
among all remaining vertices. -/
theorem preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (htau : tauB (fun x => G.degree x) (betweenness G) = -1)
    (v : V) (hv : G.degree v = G.maxDegree) :
    (G.induce ({v}ᶜ : Set V)).Preconnected := by
  have hpos : 0 < tauDenominator (fun x => G.degree x) (betweenness G) := by
    refine lt_of_le_of_ne ?_ ?_
    · exact Real.sqrt_nonneg _
    intro hzero
    rw [tauB, ← hzero, div_zero] at htau
    norm_num at htau
  apply preconnected_induce_compl_of_betweenness_minimizer hG v
  intro w
  have hdeg : G.degree w ≤ G.degree v := by
    rw [hv]
    exact G.degree_le_maxDegree w
  rcases hdeg.lt_or_eq with hlt | heq
  · exact (strict_cross_class (fun x => G.degree x) (betweenness G) hpos htau hlt).le
  · exact (score_eq_of_degree_eq_of_tauB_eq_neg_one
      (fun x => G.degree x) (betweenness G) hpos htau heq).ge

end MostafaPerfectReversal
