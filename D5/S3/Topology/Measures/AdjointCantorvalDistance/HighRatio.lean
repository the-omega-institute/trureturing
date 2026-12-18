/- GID: D5/S3/Topology/Measures/AdjointCantorvalDistance/HighRatio
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AdjointCantorvalDistance/HighRatio
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Translated even gaps exclude every positive distance for high geometric ratios. -/

module

public import D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
import all D5.S3.Topology.Measures.AdjointCantorvalDistance
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Translates of even gaps either meet the adjoint or lie inside one gap.
Their lengths and positions give uniform witnesses across the fundamental band. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio

open D5.S3.Topology.Measures.AdjointCantorvalDistance
open D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification

/-- Endpoints of an individual gap of order n+1. -/
private inductive Gap (q : ℝ) : ℕ → ℝ → ℝ → Prop
  | middle : Gap q 0 q (1 - q)
  | left {n l u} : Gap q n l u → Gap q (n + 1) (q * l) (q * u)
  | right {n l u} : Gap q n l u → Gap q (n + 1) (1 - q + q * l) (1 - q + q * u)

private theorem affine_interval {q c l u : ℝ} (hq : 0 < q) (x : ℝ) :
    x ∈ Ioo (c + q * l) (c + q * u) ↔
      ∃ y ∈ Ioo l u, c + q * y = x := by
  constructor
  · intro hx
    refine ⟨(x - c) / q, ⟨(lt_div_iff₀ hq).2 ?_, (div_lt_iff₀ hq).2 ?_⟩, ?_⟩
    · linarith [hx.1, mul_comm q l]
    · linarith [hx.2, mul_comm q u]
    · field_simp
      ring
  · rintro ⟨y, hy, rfl⟩
    exact ⟨add_lt_add_right (mul_lt_mul_of_pos_left hy.1 hq) c,
      add_lt_add_right (mul_lt_mul_of_pos_left hy.2 hq) c⟩

private theorem Gap.subset {q l u : ℝ} {n : ℕ} (hq : 0 < q) (h : Gap q n l u) :
    Ioo l u ⊆ gaps q n := by
  induction h with
  | middle => exact fun _ hx => hx
  | @left n l u h ih =>
    intro x hx
    obtain ⟨y, hy, he⟩ := (affine_interval (c := 0) hq x).1 (by simpa using hx)
    exact Or.inl ⟨y, ih hy, by simpa using he⟩
  | right h ih =>
    intro x hx
    obtain ⟨y, hy, he⟩ := (affine_interval hq x).1 hx
    exact Or.inr ⟨y, ih hy, he⟩

private theorem gap_of_mem {q x : ℝ} (hq : 0 < q) {n : ℕ} (hx : x ∈ gaps q n) :
    ∃ l u, Gap q n l u ∧ x ∈ Ioo l u := by
  induction n generalizing x with
  | zero => exact ⟨q, 1 - q, .middle, hx⟩
  | succ n ih =>
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨l, u, hgap, hy⟩ := ih hy
      exact ⟨_, _, hgap.left, by
        simpa using (affine_interval (c := 0) hq (0 + q * y)).2 ⟨y, hy, rfl⟩⟩
    · obtain ⟨l, u, hgap, hy⟩ := ih hy
      exact ⟨_, _, hgap.right, (affine_interval hq _).2 ⟨y, hy, rfl⟩⟩

private theorem Gap.endpoints {q l u : ℝ} {n : ℕ} (hq : 0 < q) (hhalf : q < 1 / 2)
    (h : Gap q n l u) : l ∈ survivor q ∧ u ∈ survivor q := by
  induction h with
  | middle =>
    have zero_mem : (0 : ℝ) ∈ survivor q := by
      refine ⟨by norm_num, fun hn => ?_⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hn
      exact (lt_irrefl _) (gaps_bounds hq hhalf n hn).1
    have one_mem : (1 : ℝ) ∈ survivor q := by
      refine ⟨by norm_num, fun hn => ?_⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hn
      exact (lt_irrefl _) (gaps_bounds hq hhalf n hn).2
    exact ⟨by simpa using (survivor_left hq hhalf one_mem.1).2 one_mem, by
      simpa using (survivor_right hq hhalf zero_mem.1).2 zero_mem⟩
  | left _ ih =>
    exact ⟨(survivor_left hq hhalf ih.1.1).2 ih.1, (survivor_left hq hhalf ih.2.1).2 ih.2⟩
  | right _ ih =>
    exact ⟨(survivor_right hq hhalf ih.1.1).2 ih.1, (survivor_right hq hhalf ih.2.1).2 ih.2⟩

private theorem Gap.width {q l u : ℝ} {n : ℕ} (h : Gap q n l u) :
    u - l = q ^ n * (1 - 2 * q) := by
  induction h with
  | middle => ring
  | left _ ih | right _ ih =>
    rw [pow_succ', mul_assoc, ← ih]
    ring

private theorem Gap.leftmost (q : ℝ) (n : ℕ) :
    Gap q n (q ^ (n + 1)) ((1 - q) * q ^ n) := by
  induction n with
  | zero => simpa using (Gap.middle (q := q))
  | succ n ih =>
    convert ih.left using 1
    · rw [pow_succ']
    · rw [pow_succ']; ring

private theorem Gap.in_even {q l u : ℝ} {k : ℕ} (hq : 0 < q) (h : Gap q (2 * k + 1) l u) :
    Ioo l u ⊆ evenGaps q := fun _ hx => mem_iUnion.mpr ⟨k, h.subset hq hx⟩

/-- The midpoint locates the containing gap, and its two endpoints certify containment. -/
private theorem interval_in_gap {q a b : ℝ} (hq : 0 < q) (hhalf : q < 1 / 2)
    (hab : a < b) (hull : Ioo a b ⊆ Icc 0 1) (hmiss : Disjoint (Ioo a b) (adjoint q)) :
    ∃ k l u, Gap q (2 * k + 1) l u ∧ a ≥ l ∧ b ≤ u := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have he : (a + b) / 2 ∈ evenGaps q := by
    by_contra h
    exact Set.disjoint_left.mp hmiss hm ⟨hull hm, h⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp he
  obtain ⟨l, u, hg, hm'⟩ := gap_of_mem hq hk
  have hs := hg.endpoints hq hhalf
  have hl : l ∈ adjoint q := by
    rw [adjoint_survivor_union hq hhalf]
    exact Or.inl hs.1
  have hu : u ∈ adjoint q := by
    rw [adjoint_survivor_union hq hhalf]
    exact Or.inl hs.2
  exact ⟨k, l, u, hg,
    le_of_not_gt fun h => Set.disjoint_left.mp hmiss ⟨h, hm'.1.trans hm.2⟩ hl,
    le_of_not_gt fun h => Set.disjoint_left.mp hmiss ⟨hm.1.trans hm'.2, h⟩ hu⟩

private theorem even_bounds {q x : ℝ} (hq : 0 < q) (hhalf : q < 1 / 2)
    (hx : x ∈ evenGaps q) : x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact gaps_bounds hq hhalf _ hn

private def Escapes (q d : ℝ) : Prop :=
  ∃ x ∈ adjoint q, (x - d < 0 ∨ x - d ∈ evenGaps q) ∧ x + d ∈ evenGaps q

private theorem translated_gap {q d l u : ℝ} (hq : 0 < q) (hhalf : q < 1 / 2)
    (hgap : Ioo l u ⊆ evenGaps q) (hwidth : l < u) (hl : 0 ≤ l - d) (hu : u - d ≤ d)
    (havoid : ∀ k a b, Gap q (2 * k + 1) a b → a ≤ l - d → u - d ≤ b → False) :
    Escapes q d := by
  have hull : Ioo (l - d) (u - d) ⊆ Icc 0 1 := by
    intro x hx
    have hat : x + d ∈ Ioo l u := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨by linarith [hx.1], by linarith [(even_bounds hq hhalf (hgap hat)).2, hx.1]⟩
  have h : ¬ Disjoint (Ioo (l - d) (u - d)) (adjoint q) := by
    intro hmiss
    obtain ⟨k, a, b, hg, ha, hb⟩ := interval_in_gap hq hhalf (by linarith) hull hmiss
    exact havoid k a b hg ha hb
  obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.mp h
  exact ⟨x, hxA, Or.inl (by linarith [hx.2]), hgap ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

private theorem shallow_width {q l u a b : ℝ} {m k : ℕ} (hq : 0 < q) (hhalf : q < 1 / 2)
    (hl : Gap q m l u) (hr : Gap q (2 * k + 1) a b) (hw : u - l ≤ b - a) :
    2 * k + 1 ≤ m := by
  rw [hl.width, hr.width, mul_le_mul_iff_left₀ (show 0 < 1 - 2 * q by linarith)] at hw
  by_contra! h
  exact (not_lt_of_ge hw) (pow_lt_pow_right_of_lt_one₀ hq (by linarith) h)

private theorem Gap.orderTwo {q l u : ℝ} (h : Gap q 1 l u) :
    (l = q ^ 2 ∧ u = q - q ^ 2) ∨ (l = 1 - (q - q ^ 2) ∧ u = 1 - q ^ 2) := by
  cases h with
  | left h => cases h; exact Or.inl ⟨by ring, by ring⟩
  | right h => cases h; exact Or.inr ⟨by ring, by ring⟩

private theorem left_orderTwo (q : ℝ) : Gap q 1 (q ^ 2) (q - q ^ 2) := by
  convert (Gap.middle (q := q)).left using 1 <;> ring

private theorem right_orderTwo (q : ℝ) : Gap q 1 (1 - (q - q ^ 2)) (1 - q ^ 2) := by
  convert (Gap.middle (q := q)).right using 1 <;> ring

private theorem escape_upper {q d : ℝ} (hlo : 47 / 100 ≤ q) (hhalf : q < 1 / 2)
    (hd : (1 - q ^ 2) / 2 ≤ d) (hd' : d ≤ 1 / 2) : Escapes q d := by
  have hq : 0 < q := by linarith
  have hb : q - q ^ 2 < 1 / 4 := by nlinarith [sq_pos_of_ne_zero (show q - 1 / 2 ≠ 0 by linarith)]
  have g := right_orderTwo q
  have hw := g.width
  have hp := mul_pos hq (show 0 < 1 - 2 * q by linarith)
  simp only [pow_one] at hw
  refine translated_gap hq hhalf (g.in_even (k := 0) hq)
    (by linarith) (by linarith) (by linarith) ?_
  intro k a b hgap ha hb'
  have hk := shallow_width hq hhalf g hgap (by linarith)
  have : k = 0 := by omega
  subst k
  rcases hgap.orderTwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    linarith

private theorem escape_lower {q d : ℝ} (hlo : 47 / 100 ≤ q) (hhalf : q < 1 / 2)
    (hd : q ^ 2 / 2 < d) (hdb : d < q - q ^ 2) : Escapes q d := by
  have hq : 0 < q := by linarith
  have hb : q ^ 2 < q - q ^ 2 := by
    nlinarith [mul_pos hq (show 0 < 1 - 2 * q by linarith)]
  have g := left_orderTwo q
  have he := g.in_even (k := 0) hq
  by_cases hsmall : d ≤ (q - q ^ 2) / 2
  · have hcube : q ^ 3 < q ^ 2 / 2 := by
      nlinarith [mul_pos (sq_pos_of_pos hq) (show 0 < 1 / 2 - q by linarith)]
    let L := max (q ^ 3) (q ^ 2 - d)
    let U := min (q ^ 2 - q ^ 3) (min d (q - q ^ 2 - d))
    have hLU : L < U := by
      dsimp [L, U]
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩,
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    obtain ⟨x, hxL, hxU⟩ := exists_between hLU
    have hL := max_lt_iff.mp hxL
    have hU := lt_min_iff.mp hxU
    have hU' := lt_min_iff.mp hU.2
    have hxmid : x ∈ gaps q 2 := by
      have h := (Gap.leftmost q 2).subset hq
      exact h ⟨hL.1, by linarith [hU.1, show (1 - q) * q ^ 2 = q ^ 2 - q ^ 3 by ring]⟩
    have hx : x ∈ adjoint q := by
      rw [adjoint_survivor_union hq hhalf]
      exact Or.inr (mem_iUnion.mpr ⟨1, hxmid⟩)
    exact ⟨x, hx, Or.inl (by linarith [hU'.1]), he ⟨by linarith [hL.2], by linarith [hU'.2]⟩⟩
  · by_cases hdr : d ≤ q ^ 2
    · refine translated_gap hq hhalf he hb (by linarith) (by linarith) ?_
      intro k a b hg ha hb'
      have hk := shallow_width hq hhalf g hg (by linarith)
      have : k = 0 := by omega
      subst k
      rcases hg.orderTwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [show 0 ≤ q ^ 2 by positivity]
      · linarith
    · have hz : (0 : ℝ) ∈ adjoint q := ⟨by norm_num, fun hn =>
        (lt_irrefl 0) (even_bounds hq hhalf hn).1⟩
      exact ⟨0, hz, Or.inl (by linarith [sq_nonneg q]), he ⟨by linarith, by linarith⟩⟩

private theorem high_cube {q : ℝ} (hlo : 47 / 100 ≤ q) :
    1 - 2 * q < q ^ 3 := by
  have hq : 0 ≤ q := by linarith
  have h := pow_le_pow_left₀ (show 0 ≤ (47 / 100 : ℝ) by norm_num) hlo 3
  norm_num at h
  linarith

private theorem escape_endpoint {q : ℝ} (hlo : 47 / 100 ≤ q) (hhalf : q < 1 / 2) :
    Escapes q (q - q ^ 2) := by
  let b := q - q ^ 2
  let e := 1 - 2 * q
  have hq : 0 < q := by linarith
  have he : 0 < e := by dsimp [e]; linarith
  have hcube : e < q ^ 3 := high_cube hlo
  have hr : q ^ 2 < 1 := by nlinarith
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near_of_lt_one
    (div_pos he (pow_pos hq 3)) ((div_le_iff₀ (pow_pos hq 3)).2 (by linarith))
    (pow_pos hq 2) hr
  let P := q ^ (2 * k + 5)
  have hP : P ≤ e := by
    have h := (lt_div_iff₀ (pow_pos hq 3)).1 hk₁
    rw [← pow_mul, ← pow_add] at h
    exact le_of_lt h
  have hprev : e ≤ q ^ (2 * k + 3) := by
    have h := (div_le_iff₀ (pow_pos hq 3)).1 hk₂
    rwa [← pow_mul, ← pow_add] at h
  have hP' : e ^ 2 < q * P := by
    calc
      e ^ 2 < e * q ^ 3 := by nlinarith [mul_pos he (sub_pos.mpr hcube)]
      _ ≤ q ^ (2 * k + 3) * q ^ 3 := mul_le_mul_of_nonneg_right hprev (by positivity)
      _ = q * P := by
        dsimp [P]
        rw [← pow_add, ← pow_succ']
  have hg : Gap q (2 * (k + 2) + 1) (b + q * P) (b + (1 - q) * P) := by
    let n := 2 * (k + 1) + 1
    have hpow : q ^ 2 * q ^ n = P := by
      dsimp [n, P]
      rw [← pow_add]
      congr 1
      omega
    have hpow' : q ^ 2 * q ^ (n + 1) = q * P := by
      calc
        q ^ 2 * q ^ (n + 1) = q * (q ^ 2 * q ^ n) := by rw [pow_succ' q n]; ring
        _ = q * P := by rw [hpow]
    convert (Gap.leftmost q n).right.left using 1
    · dsimp [b]
      rw [← hpow']
      ring
    · dsimp [b]
      rw [← hpow]
      ring
  have hp : 0 < P := pow_pos hq _
  have hwin : b + q * P < b + (1 - q) * P := by
    nlinarith [mul_pos hp he]
  obtain ⟨z, hzl, hzu⟩ := exists_between hwin
  have hz := hg.subset hq (show z ∈ Ioo _ _ from ⟨hzl, hzu⟩)
  have hR : 1 - z ∈ evenGaps q :=
    mem_iUnion.mpr ⟨k + 2, gaps_reflect q _ hz⟩
  let x := 1 - z - b
  have hmul := mul_le_mul_of_nonneg_left hP (show 0 ≤ 1 - q by linarith)
  have hxlow : q < x := by dsimp [x, b, e] at *; nlinarith only [hzu, hmul]
  have hxhigh : x < 2 * b := by dsimp [x, b, e] at *; nlinarith only [hzl, hP']
  have hcentral : 2 * b ≤ 1 - q := by
    dsimp [b]
    nlinarith [mul_nonneg (show 0 ≤ 1 - q by linarith) he.le]
  refine ⟨x, middle_mem hq hhalf ⟨hxlow.le, hxhigh.le.trans hcentral⟩, Or.inr ?_, ?_⟩
  · apply (left_orderTwo q).in_even (k := 0) hq
    exact ⟨by dsimp [b] at *; linarith, by linarith⟩
  · change x + b ∈ evenGaps q
    rwa [show x + b = 1 - z by dsimp [x]; ring]

private theorem Gap.orderFour {q l u : ℝ} (h : Gap q 3 l u) :
    ∃ t a b, Gap q 1 a b ∧
      (t = 0 ∨ t = q - q ^ 2 ∨ t = 1 - q ∨ t = 1 - q ^ 2) ∧
      l = t + q ^ 2 * a ∧ u = t + q ^ 2 * b := by
  cases h with
  | left h =>
    cases h with
    | left h => exact ⟨0, _, _, h, Or.inl rfl, by ring, by ring⟩
    | right h => exact ⟨q - q ^ 2, _, _, h, Or.inr (Or.inl rfl), by ring, by ring⟩
  | right h =>
    cases h with
    | left h => exact ⟨1 - q, _, _, h, Or.inr (Or.inr (Or.inl rfl)), by ring, by ring⟩
    | right h => exact ⟨1 - q ^ 2, _, _, h, Or.inr (Or.inr (Or.inr rfl)), by ring, by ring⟩

private theorem fourth_gap_bound {q : ℝ} (hq : 0 < q) (hhalf : q < 1 / 2) :
    q ^ 3 - q ^ 4 ≤ 1 / 16 := by
  have h := mul_nonneg (show 0 ≤ 1 / 2 - q by linarith)
    (show 0 ≤ 1 / 8 + q / 4 + q ^ 2 / 2 - q ^ 3 by
      nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 1 / 2 - q by linarith)])
  nlinarith only [h]

private theorem escape_alignment {q : ℝ} (hlo : 47 / 100 ≤ q) (hhalf : q < 1 / 2) :
    Escapes q (q - q ^ 3) := by
  have hq : 0 < q := by linarith
  let b := q - q ^ 2
  let E := q - q ^ 3
  let t := (1 - q) ^ 2
  have hr : q ^ 2 < b := by dsimp [b]; nlinarith [mul_pos hq (show 0 < 1 - 2 * q by linarith)]
  have hbt : b < t := by
    dsimp [b, t]
    nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < 1 - 2 * q by linarith)]
  have ht' : t < b + (1 - q) * q ^ 2 := by
    have hrlo := pow_le_pow_left₀ (show 0 ≤ (47 / 100 : ℝ) by norm_num) hlo 2
    norm_num at hrlo
    have h := mul_pos (show 0 < 1 - q by linarith)
      (show 0 < q ^ 2 - (1 - 2 * q) by linarith)
    dsimp [b, t]
    nlinarith only [h]
  have hc := fourth_gap_bound hq hhalf
  have htt : t + q ^ 3 - q ^ 4 < E := by
    have hs := pow_le_pow_left₀ (show 0 ≤ 1 - q by linarith)
      (show 1 - q ≤ 53 / 100 by linarith) 2
    have hq3 := pow_le_pow_left₀ hq.le (show q ≤ 1 / 2 by linarith) 3
    norm_num at hs hq3
    dsimp [t, E]
    linarith
  have hEq : E < q := by dsimp [E]; linarith [pow_pos hq 3]
  have g : Gap q 3 (1 - b - (q ^ 3 - q ^ 4)) (1 - b - q ^ 4) := by
    convert (right_orderTwo q).left.right using 1 <;> dsimp [b] <;> ring
  have hl : 1 - b - (q ^ 3 - q ^ 4) - E = t + q ^ 4 := by dsimp [b, E, t]; ring
  have hu : 1 - b - q ^ 4 - E = t + q ^ 3 - q ^ 4 := by dsimp [b, E, t]; ring
  have hgwidth := g.width
  have hpos := mul_pos (pow_pos hq 3) (show 0 < 1 - 2 * q by linarith)
  refine translated_gap hq hhalf (g.in_even (k := 1) hq) (by linarith)
    (by rw [hl]; linarith [sq_nonneg (1 - q), pow_nonneg hq.le 4, show 0 ≤ t from sq_nonneg _])
    (by rw [hu]; exact htt.le) ?_
  intro k a c hg ha hc'
  have hk := shallow_width hq hhalf g hg (by linarith)
  rw [hl] at ha
  rw [hu] at hc'
  have hle : t + q ^ 4 < t + q ^ 3 - q ^ 4 := by linarith [hgwidth, hl, hu]
  have hleft : b < t + q ^ 4 := by linarith [pow_pos hq 4]
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · rcases hg.orderTwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change t + q ^ 3 - q ^ 4 ≤ b at hc'
      linarith
    · change 1 - b ≤ t + q ^ 4 at ha
      dsimp [b] at *
      linarith [sq_nonneg q]
  · obtain ⟨s, a₀, c₀, h₀, hs, rfl, rfl⟩ := hg.orderFour
    have hsame := hg.width.trans hgwidth.symm
    have hstart : s + q ^ 2 * a₀ = t + q ^ 4 := by linarith
    have hend : s + q ^ 2 * c₀ = t + q ^ 3 - q ^ 4 := by linarith
    have h₀bounds := h₀.endpoints hq hhalf
    have hp0 := mul_nonneg (sq_nonneg q) h₀bounds.1.1.1
    have hp1 := mul_le_mul_of_nonneg_left h₀bounds.2.1.2 (sq_nonneg q)
    rcases hs with rfl | rfl | rfl | rfl
    · linarith
    · rcases h₀.orderTwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change b + q ^ 2 * q ^ 2 = t + q ^ 4 at hstart
        nlinarith only [hstart, hbt]
      · change b + q ^ 2 * (1 - b) = t + q ^ 4 at hstart
        dsimp [b] at hstart ⊢
        have heq : t = b + (1 - q) * q ^ 2 := by dsimp [b] at *; nlinarith only [hstart]
        exact (ne_of_lt ht') heq
    · linarith
    · dsimp [b] at *
      linarith

private theorem escape_middle {q d : ℝ} (hlo : 47 / 100 ≤ q) (hhalf : q < 1 / 2)
    (hb : q - q ^ 2 < d) (hD : d ≤ (1 - q ^ 2) / 2) : Escapes q d := by
  let b := q - q ^ 2
  let E := q - q ^ 3
  by_cases hE : d = E
  · rw [hE]
    exact escape_alignment hlo hhalf
  have hq : 0 < q := by linarith
  have hbr : q ^ 2 < b := by dsimp [b]; nlinarith [mul_pos hq (show 0 < 1 - 2 * q by linarith)]
  have hc := fourth_gap_bound hq hhalf
  have hl : d ≤ q - q ^ 3 + q ^ 4 := by
    have hq2 := pow_le_pow_left₀ (show 0 ≤ (47 / 100 : ℝ) by norm_num) hlo 2
    norm_num at hq2
    linarith
  have hu : q - q ^ 4 < 2 * b := by
    dsimp [b]
    linarith [pow_pos hq 4, show q ^ 2 < q - q ^ 2 from hbr]
  have hside : q - q ^ 4 - d < q ^ 2 := by linarith [pow_pos hq 4]
  have g : Gap q 3 (q - q ^ 3 + q ^ 4) (q - q ^ 4) := by
    convert (right_orderTwo q).right.left using 1 <;> ring
  have gwidth := g.width
  have hpos := mul_pos (pow_pos hq 3) (show 0 < 1 - 2 * q by linarith)
  refine translated_gap hq hhalf (g.in_even (k := 1) hq) (by linarith)
    (by linarith) (by dsimp [b] at *; linarith) ?_
  intro k a c hg ha hc'
  have hal : a < q ^ 2 := by linarith
  have hk := shallow_width hq hhalf g hg (by linarith)
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · rcases hg.orderTwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [b] at * <;> linarith
  · obtain ⟨s, a₀, c₀, h₀, hs, rfl, rfl⟩ := hg.orderFour
    have hsame := hg.width.trans gwidth.symm
    have hstart : s + q ^ 2 * a₀ = q - q ^ 3 + q ^ 4 - d := by linarith
    have hp := mul_nonneg (sq_nonneg q) (h₀.endpoints hq hhalf).1.1.1
    rcases hs with rfl | rfl | rfl | rfl
    · rcases h₀.orderTwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hE (by dsimp [E]; nlinarith only [hstart])
      · dsimp [b] at *
        nlinarith only [hstart, hb]
    · dsimp [b] at *
      linarith
    · linarith
    · dsimp [b] at *
      linarith

private theorem even_square_iff {q x : ℝ} (hq : 0 < q) (hhalf : q < 1 / 2)
    (hx : x ∈ Icc 0 1) : q ^ 2 * x ∈ evenGaps q ↔ x ∈ evenGaps q := by
  have hqx : q * x ≤ q := by simpa using mul_le_mul_of_nonneg_left hx.2 hq.le
  have htwice (n : ℕ) : q ^ 2 * x ∈ gaps q (n + 1 + 1) ↔ x ∈ gaps q n := by
    rw [pow_two, mul_assoc, gap_left_succ hq hhalf (by linarith) (n + 1),
      gap_left_succ hq hhalf hx.2 n]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    cases k with
    | zero =>
      have hx' : q ^ 2 * x ≤ q ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hx.2 (sq_nonneg q)
      obtain ⟨l, u, hg, hy⟩ := gap_of_mem hq hk
      rcases hg.orderTwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hy.1]
    | succ k =>
      apply mem_iUnion.mpr
      exact ⟨k, (htwice (2 * k + 1)).1 (by convert hk using 1)⟩
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨k + 1, by convert (htwice (2 * k + 1)).2 hk using 1⟩

private theorem Escapes.scale {q d : ℝ} (hq : 0 < q) (hhalf : q < 1 / 2)
    (h : Escapes q d) : Escapes q (q ^ 2 * d) := by
  obtain ⟨x, hx, hl, hr⟩ := h
  have hqx : q ^ 2 * x ∈ Icc 0 1 := by
    refine ⟨mul_nonneg (sq_nonneg q) hx.1.1, ?_⟩
    have h := mul_le_mul_of_nonneg_left hx.1.2 (sq_nonneg q)
    nlinarith
  refine ⟨q ^ 2 * x, ⟨hqx, fun hn => hx.2 ((even_square_iff hq hhalf hx.1).1 hn)⟩, ?_, ?_⟩
  · rw [← mul_sub]
    rcases hl with hl | hl
    · exact Or.inl (mul_neg_of_pos_of_neg (sq_pos_of_pos hq) hl)
    · exact Or.inr ((even_square_iff hq hhalf
        (Ioo_subset_Icc_self (even_bounds hq hhalf hl))).2 hl)
  · rw [← mul_add]
    exact (even_square_iff hq hhalf (Ioo_subset_Icc_self (even_bounds hq hhalf hr))).2 hr

private theorem Escapes.excludes {q d : ℝ} (h : Escapes q d) :
    d ∉ distanceCenter (adjoint q) := by
  intro hd
  obtain ⟨x, hx, hl, hr⟩ := h
  rcases (distance_mem hd.1).1 hd x hx with hy | hy
  · rcases hl with hl | hl
    · exact (not_lt_of_ge hy.1.1) hl
    · exact hy.2 hl
  · exact hy.2 hr

private theorem escape_fundamental {q d : ℝ} (hlo : 47 / 100 ≤ q) (hhalf : q < 1 / 2)
    (hd : q ^ 2 / 2 < d) (hd' : d ≤ 1 / 2) : Escapes q d := by
  rcases lt_trichotomy d (q - q ^ 2) with h | rfl | h
  · exact escape_lower hlo hhalf hd h
  · exact escape_endpoint hlo hhalf
  · by_cases hD : d ≤ (1 - q ^ 2) / 2
    · exact escape_middle hlo hhalf h hD
    · exact escape_upper hlo hhalf (le_of_not_ge hD) hd'

private theorem escape_positive {q d : ℝ} (hlo : 47 / 100 ≤ q) (hhalf : q < 1 / 2)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) : Escapes q d := by
  have hq : 0 < q := by linarith
  let r := q ^ 2
  have hr : 0 < r := sq_pos_of_pos hq
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near_of_lt_one (show 0 < 2 * d by linarith)
    (show 2 * d ≤ 1 by linarith) hr (by dsimp [r]; nlinarith)
  let u := d / r ^ k
  have hu : r / 2 < u := (lt_div_iff₀ (pow_pos hr k)).2 (by
    rw [pow_succ'] at hk
    linarith)
  have hu' : u ≤ 1 / 2 := (div_le_iff₀ (pow_pos hr k)).2 (by linarith)
  have hbase := escape_fundamental hlo hhalf hu hu'
  have hscale (n : ℕ) : Escapes q (r ^ n * u) := by
    induction n with
    | zero => simpa using hbase
    | succ n ih => rw [pow_succ', mul_assoc]; exact ih.scale hq hhalf
  have heq : r ^ k * u = d := by
    dsimp [u]
    field_simp
  rw [← heq]
  exact hscale k

/-- For every ratio from 47/100 up to one half, the normalized adjoint has trivial center. -/
public theorem normalized_center_eq_singleton (q : ℝ) (hlo : 47 / 100 ≤ q) (hhalf : q < 1 / 2) :
    distanceCenter (adjoint q) = {0} := by
  have hq : 0 < q := by linarith
  ext d
  constructor
  · intro hd
    apply mem_singleton_iff.mpr
    by_contra hn
    have hpos : 0 < d := lt_of_le_of_ne hd.1 (Ne.symm hn)
    by_cases hsmall : d ≤ 1 / 2
    · exact (escape_positive hlo hhalf hpos hsmall).excludes hd
    · have hx : (1 / 2 : ℝ) ∈ adjoint q :=
        middle_mem hq hhalf ⟨by linarith, by linarith⟩
      rcases (distance_mem hd.1).1 hd _ hx with hleft | hright
      · linarith [hleft.1.1]
      · linarith [hright.1.2]
  · rintro rfl
    exact ⟨le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩

/-- The same trivial center in the hull of the one-based geometric achievement set. -/
public theorem literal_center_eq_singleton (q : ℝ) (hlo : 47 / 100 ≤ q) (hhalf : q < 1 / 2) :
    distanceCenter (literalAdjoint q) = {0} := by
  have hq : 0 < q := by linarith
  rw [literal_adjoint_image hq hhalf, distance_center_image (div_pos hq (by linarith)),
    normalized_center_eq_singleton q hlo hhalf]
  simp

end D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio
