/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/ThetaCount
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Convert theta graph traffic inequalities into pair count bounds. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaPerfectReversal

open Finset SimpleGraph MostafaPerfectReversal

namespace MostafaTheta

variable {V : Type*} [Fintype V] [LinearOrder V]

private def orderedPair (x y : V) : V × V :=
  if x < y then (x, y) else (y, x)

private theorem orderedPair_mem_pairs {x y : V} (h : x ≠ y) :
    orderedPair x y ∈ pairs := by
  by_cases hl : x < y
  · simp [orderedPair, hl, pairs]
  · have hr := lt_of_le_of_ne (le_of_not_gt hl) h.symm
    simp [orderedPair, hl, pairs, hr]

omit [Fintype V] in
private theorem comparison_orderedPair (d : V → ℕ) (b : V → ℚ) (x y : V) :
    comparison d b (orderedPair x y) = ((d x : ℚ) - d y) * (b x - b y) := by
  unfold orderedPair
  split
  · rfl
  · simp only [comparison]; ring

omit [Fintype V] in
private theorem orderedPair_injOn_cross (H L : Finset V) (hHL : Disjoint H L) :
    Set.InjOn (fun p : V × V => orderedPair p.1 p.2) (↑(H ×ˢ L) : Set (V × V)) := by
  rintro ⟨x, y⟩ hp ⟨a, b⟩ hq he
  have hxa := (mem_product.mp hp).1
  have hyb := (mem_product.mp hp).2
  have ha := (mem_product.mp hq).1
  have hb := (mem_product.mp hq).2
  change orderedPair x y = orderedPair a b at he
  unfold orderedPair at he
  split at he <;> split at he <;> simp only [Prod.mk.injEq] at he
  · exact Prod.ext he.1 he.2
  · exact False.elim (disjoint_left.mp hHL hxa (he.1.symm ▸ hb))
  · exact False.elim (disjoint_left.mp hHL ha (he.1 ▸ hyb))
  · exact Prod.ext he.2 he.1

/-- Every strictly better high-degree vertex contributes a distinct native concordance
with each selected low-degree vertex. -/
theorem card_mul_le_concordant (d : V → ℕ) (b : V → ℚ) (H L : Finset V)
    (hd : ∀ x ∈ H, ∀ y ∈ L, d y < d x) (hb : ∀ x ∈ H, ∀ y ∈ L, b y < b x) :
    H.card * L.card ≤ concordant d b := by
  have hHL : Disjoint H L := disjoint_left.mpr fun x hx hy => (hd x hx x hy).false
  let cross := (H ×ˢ L).image (fun p => orderedPair p.1 p.2)
  have hc : cross.card = H.card * L.card := by
    rw [show cross = _ from rfl,
      card_image_of_injOn (orderedPair_injOn_cross H L hHL), card_product]
  rw [← hc]
  apply card_le_card
  intro p hp
  change p ∈ (H ×ˢ L).image (fun p => orderedPair p.1 p.2) at hp
  obtain ⟨q, hq, he⟩ := mem_image.mp hp
  obtain ⟨x, y⟩ := q
  rw [← he]
  obtain ⟨hx, hy⟩ := mem_product.mp hq
  have hdeg := hd x hx y hy
  have hscore := hb x hx y hy
  refine mem_filter.mpr ⟨orderedPair_mem_pairs (fun h => hdeg.ne (congrArg d h).symm), ?_⟩
  rw [comparison_orderedPair]
  exact mul_pos (sub_pos.mpr (by exact_mod_cast hdeg)) (sub_pos.mpr hscore)

/-- A two-level degree function can only score strict pairs across its two classes. -/
theorem concordant_add_discordant_le_of_two_degrees (d : V → ℕ) (b : V → ℚ)
    (H : Finset V) (a c : ℕ) (hD : ∀ x, d x = if x ∈ H then a else c) :
    concordant d b + discordant d b ≤ H.card * (Fintype.card V - H.card) := by
  let L := (univ : Finset V) \ H
  let cross := (H ×ˢ L).image (fun p => orderedPair p.1 p.2)
  let C := pairs.filter (fun p => 0 < comparison d b p)
  let D := pairs.filter (fun p => comparison d b p < 0)
  have hCD : Disjoint C D := disjoint_left.mpr fun p hC hD =>
    (lt_asymm (mem_filter.mp hC).2) (mem_filter.mp hD).2
  have hsub : C ∪ D ⊆ cross := by
    intro p h
    obtain ⟨x, y⟩ := p
    have hxy : x < y := by
      rcases mem_union.mp h with h | h
      · simpa [pairs] using (mem_filter.mp h).1
      · simpa [pairs] using (mem_filter.mp h).1
    have hne : d x ≠ d y := by
      intro he
      have hz : comparison d b (x, y) = 0 := by simp [comparison, he]
      rcases mem_union.mp h with h | h
      · exact (mem_filter.mp h).2.ne' hz
      · exact (mem_filter.mp h).2.ne hz
    rw [hD x, hD y] at hne
    apply mem_image.mpr
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
    · exact (hne (by simp [hx, hy])).elim
    · exact ⟨(x, y), mem_product.mpr ⟨hx, by simp [L, hy]⟩, by simp [orderedPair, hxy]⟩
    · exact ⟨(y, x), mem_product.mpr ⟨hy, by simp [L, hx]⟩,
        by simp [orderedPair, not_lt_of_gt hxy]⟩
    · exact (hne (by simp [hx, hy])).elim
  change C.card + D.card ≤ _
  rw [← card_union_of_disjoint hCD]
  calc
    _ ≤ cross.card := card_le_card hsub
    _ ≤ (H ×ˢ L).card := card_image_le
    _ = _ := by rw [card_product, show L.card = Fintype.card V - H.card by
      simp [L, card_sdiff_of_subset (subset_univ H)]]

/-- Five vertices strictly below both degree-three vertices give at least ten
native concordant pairs. -/
theorem ten_le_concordant_of_five_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    (L : Finset V) (hL : 5 ≤ L.card)
    (hl : ∀ x ∈ L, x ≠ u ∧ x ≠ v ∧
      MostafaSpearmanGraph.betweenness G x < MostafaSpearmanGraph.betweenness G u ∧
      MostafaSpearmanGraph.betweenness G x < MostafaSpearmanGraph.betweenness G v) :
    10 ≤ concordant (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G) := by
  let H : Finset V := {u, v}
  have hH : H.card = 2 := by simp [H, huv]
  have hlower := card_mul_le_concordant (fun x => G.degree x)
    (MostafaSpearmanGraph.betweenness G) H L
    (fun x hx y hy => by
      rw [htwo y (hl y hy).1 (hl y hy).2.1]
      rcases (show x = u ∨ x = v by simpa [H] using hx) with rfl | rfl
      · simp [hu]
      · simp [hv])
    (fun x hx y hy => by
      rcases (show x = u ∨ x = v by simpa [H] using hx) with rfl | rfl
      · exact (hl y hy).2.2.1
      · exact (hl y hy).2.2.2)
  rw [hH] at hlower
  omega

/-- The concordance threshold implies strict comparison with the triangle-dumbbell
value for a degree function with two degree-three vertices and all others degree two. -/
theorem gamma_gt_of_concordant_ge_ten (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    (hc : 10 ≤ concordant (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G)) :
    (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2) <
      gamma (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G) := by
  let H : Finset V := {u, v}
  have hH : H.card = 2 := by simp [H, huv]
  have hD (x : V) : G.degree x = if x ∈ H then 3 else 2 := by
    by_cases hx : x ∈ H
    · rcases (show x = u ∨ x = v by simpa [H] using hx) with rfl | rfl
      · simp [H, hu]
      · simp [H, hv]
    · have h := show x ≠ u ∧ x ≠ v by simpa [H] using hx
      simp [hx, htwo x h.1 h.2]
  have hcross := concordant_add_discordant_le_of_two_degrees
    (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G) H 3 2 hD
  rw [hH] at hcross
  have hn : 2 ≤ Fintype.card V := hH ▸ card_le_univ H
  let C : ℕ := concordant (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G)
  let D : ℕ := discordant (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G)
  have hc' : (10 : ℝ) ≤ C := by exact_mod_cast hc
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hsum : (C : ℝ) + D ≤ 2 * ((Fintype.card V : ℝ) - 2) := by
    have h : ((C + D : ℕ) : ℝ) ≤ ((2 * (Fintype.card V - 2) : ℕ) : ℝ) := by
      exact_mod_cast hcross
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_ofNat] using h
  have hden : 0 < (Fintype.card V : ℝ) - 2 := by linarith
  have hden' : 0 < (C : ℝ) + D := by linarith
  change _ < ((C : ℝ) - D) / ((C : ℝ) + D)
  apply (div_lt_div_iff₀ hden hden').mpr
  nlinarith [mul_nonneg hden.le (show 0 ≤ (C : ℝ) - 10 by linarith),
    mul_nonneg hden'.le (show 0 ≤ 2 * ((Fintype.card V : ℝ) - 2) - (C + D) by linarith)]

end MostafaTheta
