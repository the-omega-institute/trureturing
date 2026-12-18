/- GID: D5/S3/Topology/Measures/AdjointCantorvalDistance
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AdjointCantorvalDistance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The entire small-ratio distance center of a geometric adjoint Cantorval is a union of scaled bands. -/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic

/-! In the normalized geometric construction, odd-order gaps are filled and
even-order open gaps are removed. The center is determined by side-copy scaling,
symmetric truncations, the middle interval and sums from odd-order gaps. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace D5.S3.Topology.Measures.AdjointCantorvalDistance

/-- Open gaps removed at order n+1, in the hull [0,1]. -/
public def gaps (q : ℝ) : ℕ → Set ℝ
  | 0 => Ioo q (1 - q)
  | n + 1 => (fun x => q * x) '' gaps q n ∪ (fun x => 1 - q + q * x) '' gaps q n

/-- Union of the open gaps removed at odd orders. -/
public def oddGaps (q : ℝ) : Set ℝ := ⋃ n : ℕ, gaps q (2 * n)

/-- Union of the open gaps removed at positive even orders. -/
public def evenGaps (q : ℝ) : Set ℝ := ⋃ n : ℕ, gaps q (2 * n + 1)

/-- The normalized adjoint includes all segment endpoints. -/
public def adjoint (q : ℝ) : Set ℝ := Icc 0 1 \ evenGaps q

/-- The center of distances on the real line. -/
public def distanceCenter (A : Set ℝ) : Set ℝ :=
  {d | 0 ≤ d ∧ ∀ x ∈ A, ∃ y ∈ A, |x - y| = d}

/-- Sums of two points in odd-order open gaps, with no closure taken. -/
public def oddGapSums (q : ℝ) : Set ℝ :=
  {s | ∃ u ∈ oddGaps q, ∃ v ∈ oddGaps q, u + v = s}

private theorem gaps_bounds {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    ∀ n : ℕ, gaps q n ⊆ Ioo (0 : ℝ) 1 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    change q < x ∧ x < 1 - q at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  | succ n ih =>
    rintro x (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · have h := ih hu
      exact ⟨mul_pos hq h.1, by nlinarith [mul_lt_mul_of_pos_left h.2 hq]⟩
    · have h := ih hu
      exact ⟨by nlinarith [mul_pos hq h.1], by nlinarith [mul_lt_mul_of_pos_left h.2 hq]⟩

private theorem odd_bounds {q u : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    (hu : u ∈ oddGaps q) : u ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hu
  exact gaps_bounds hq hq' _ hn

private theorem gaps_reflect (q : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ gaps q n) :
    1 - x ∈ gaps q n := by
  induction n generalizing x with
  | zero =>
    change q < x ∧ x < 1 - q at hx
    change q < 1 - x ∧ 1 - x < 1 - q
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  | succ n ih =>
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inr ⟨1 - u, ih hu, by ring⟩
    · exact Or.inl ⟨1 - u, ih hu, by ring⟩

private theorem odd_reflect {q x : ℝ} (hx : x ∈ oddGaps q) : 1 - x ∈ oddGaps q := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n, gaps_reflect q _ hn⟩

private theorem even_mem {q x : ℝ} :
    x ∈ evenGaps q ↔
      (∃ u ∈ oddGaps q, q * u = x) ∨
      (∃ u ∈ oddGaps q, 1 - q + q * u = x) := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    rcases hn with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · exact Or.inl ⟨u, mem_iUnion.mpr ⟨n, hu⟩, he⟩
    · exact Or.inr ⟨u, mem_iUnion.mpr ⟨n, hu⟩, he⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨n, Or.inl ⟨u, hn, rfl⟩⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨n, Or.inr ⟨u, hn, rfl⟩⟩

private theorem middle_mem {q x : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    (hx : x ∈ Icc q (1 - q)) : x ∈ adjoint q := by
  refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  intro h
  rcases even_mem.mp h with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
  · have hb := odd_bounds hq hq' hu
    have hm := mul_lt_mul_of_pos_left hb.2 hq
    linarith [hx.1]
  · have hb := odd_bounds hq hq' hu
    have hm := mul_pos hq hb.1
    linarith [hx.2]

private theorem distance_mem {A : Set ℝ} {d : ℝ} (hd : 0 ≤ d) :
    d ∈ distanceCenter A ↔ ∀ x ∈ A, x - d ∈ A ∨ x + d ∈ A := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, he⟩ := h.2 x hx
    rcases le_total y x with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at he
      exact Or.inl (show x - d ∈ A by rwa [show x - d = y by linarith])
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at he
      exact Or.inr (show x + d ∈ A by rwa [show x + d = y by linarith])
  · intro h
    refine ⟨hd, fun x hx => ?_⟩
    rcases h x hx with hl | hr
    · exact ⟨x - d, hl, by rw [show x - (x - d) = d by ring, abs_of_nonneg hd]⟩
    · exact ⟨x + d, hr, by rw [show x - (x + d) = -d by ring, abs_neg, abs_of_nonneg hd]⟩

/-- Every distance in the upper band works exactly when the corresponding
    normalized displacement avoids the sum of two odd-order open gaps. -/
private theorem upper_band_iff {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hd₁ : 1 / 2 - q ≤ d) (hd₂ : d ≤ (1 - q) / 2) :
    d ∈ distanceCenter (adjoint q) ↔ 2 * (d - (1 / 2 - q)) / q ∉ oddGapSums q := by
  have hqhalf : q < 1 / 2 := by linarith
  have hd : 0 ≤ d := by linarith
  rw [distance_mem hd]
  constructor
  · intro h hsum
    obtain ⟨u, hu, v, hv, he⟩ := hsum
    have hu' := odd_bounds hq hqhalf hu
    have hv' := odd_bounds hq hqhalf hv
    have he' := (eq_div_iff hq.ne').mp he
    let x := q + d - q * u
    have hxu : x - d = q * (1 - u) := by dsimp [x]; ring
    have hxv : x + d = 1 - q + q * v := by dsimp [x]; nlinarith
    have hx : x ∈ adjoint q := middle_mem hq hqhalf ⟨by
      dsimp [x]; nlinarith [mul_lt_mul_of_pos_left hu'.2 hq], by
      dsimp [x]; nlinarith [mul_pos hq hu'.1]⟩
    rcases h x hx with hl | hr
    · exact hl.2 (even_mem.mpr (Or.inl ⟨1 - u, odd_reflect hu, hxu.symm⟩))
    · exact hr.2 (even_mem.mpr (Or.inr ⟨v, hv, hxv.symm⟩))
  · intro h x hx
    have hx0 := hx.1.1
    have hx1 := hx.1.2
    by_cases hl : x ≤ q
    · exact Or.inr (middle_mem hq hqhalf ⟨by linarith, by linarith⟩)
    by_cases hr : 1 - q ≤ x
    · exact Or.inl (middle_mem hq hqhalf ⟨by linarith, by linarith⟩)
    by_cases hleft : q ≤ x - d
    · exact Or.inl (middle_mem hq hqhalf ⟨hleft, by linarith⟩)
    by_cases hright : x + d ≤ 1 - q
    · exact Or.inr (middle_mem hq hqhalf ⟨by linarith, hright⟩)
    by_contra hfail
    push Not at hfail
    have hevenL : x - d ∈ evenGaps q := by
      by_contra hn
      exact hfail.1 ⟨⟨by linarith, by linarith⟩, hn⟩
    have hevenR : x + d ∈ evenGaps q := by
      by_contra hn
      exact hfail.2 ⟨⟨by linarith, by linarith⟩, hn⟩
    rcases even_mem.mp hevenL with ⟨u, hu, heu⟩ | ⟨u, hu, heu⟩
    · rcases even_mem.mp hevenR with ⟨v, hv, hev⟩ | ⟨v, hv, hev⟩
      · have hv' := odd_bounds hq hqhalf hv
        have hm := mul_lt_mul_of_pos_left hv'.2 hq
        linarith
      · apply h
        refine ⟨1 - u, odd_reflect hu, v, hv, (eq_div_iff hq.ne').mpr ?_⟩
        nlinarith
    · have hu' := odd_bounds hq hqhalf hu
      have hm := mul_pos hq hu'.1
      linarith


/-- The missing odd-gap sums in the unit interval. -/
public def missingSums (q : ℝ) : Set ℝ := Icc 0 1 \ oddGapSums q

/-- The three contracting affine maps, together with their connecting interval. -/
public def compactStep (q : ℝ) (K : Set ℝ) : Set ℝ :=
  (fun x => q ^ 2 * x) '' K ∪ (fun x => 2 * q ^ 2 - q ^ 2 * x) '' K ∪
    Icc (2 * q ^ 2) (q - q ^ 2) ∪ (fun x => q - q ^ 2 + q ^ 2 * x) '' K

private theorem odd_mem {q x : ℝ} :
    x ∈ oddGaps q ↔
      x ∈ Ioo q (1 - q) ∨
      (∃ u ∈ oddGaps q, q ^ 2 * u = x) ∨
      (∃ u ∈ oddGaps q, q - q ^ 2 + q ^ 2 * u = x) ∨
      (∃ u ∈ oddGaps q, 1 - q + q ^ 2 * u = x) ∨
      (∃ u ∈ oddGaps q, 1 - q ^ 2 + q ^ 2 * u = x) := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    cases n with
    | zero => exact Or.inl hn
    | succ n =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega] at hn
      rcases hn with ⟨w, (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩ |
        ⟨w, (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩
      · exact Or.inr (Or.inl ⟨u, mem_iUnion.mpr ⟨n, hu⟩, by ring⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, mem_iUnion.mpr ⟨n, hu⟩, by ring⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, mem_iUnion.mpr ⟨n, hu⟩, by ring⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, mem_iUnion.mpr ⟨n, hu⟩, by ring⟩)))
  · rintro (h | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact mem_iUnion.mpr ⟨0, h⟩
    all_goals
      obtain ⟨n, hn⟩ := mem_iUnion.mp hu
      apply mem_iUnion.mpr
      refine ⟨n + 1, ?_⟩
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    · exact Or.inl ⟨q * u, Or.inl ⟨u, hn, rfl⟩, by ring⟩
    · exact Or.inl ⟨1 - q + q * u, Or.inr ⟨u, hn, rfl⟩, by ring⟩
    · exact Or.inr ⟨q * u, Or.inl ⟨u, hn, rfl⟩, by ring⟩
    · exact Or.inr ⟨1 - q + q * u, Or.inr ⟨u, hn, rfl⟩, by ring⟩

private theorem odd_small {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hx : x ∈ oddGaps q) (h : x ≤ q) :
    (∃ u ∈ oddGaps q, q ^ 2 * u = x) ∨
      (∃ u ∈ oddGaps q, q - q ^ 2 + q ^ 2 * u = x) := by
  rcases odd_mem.mp hx with H | H | H | ⟨u, hu, he⟩ | ⟨u, hu, he⟩
  · exact (not_lt_of_ge h H.1).elim
  · exact Or.inl H
  · exact Or.inr H
  · have hp := mul_pos (pow_pos hq 2) (odd_bounds hq (by linarith) hu).1
    linarith
  · have hp := mul_pos (pow_pos hq 2) (odd_bounds hq (by linarith) hu).1
    have hqq : q ^ 2 ≤ q := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1-q by linarith)]
    linarith

private theorem sums_bounds {q s : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hs : s ∈ oddGapSums q) : s ∈ Ioo (0 : ℝ) 2 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hs
  have hu' := odd_bounds hq (by linarith) hu
  have hv' := odd_bounds hq (by linarith) hv
  exact ⟨by linarith [hu'.1, hv'.1], by linarith [hu'.2, hv'.2]⟩

private theorem sums_reflect (q s : ℝ) :
    s ∈ oddGapSums q ↔ 2 - s ∈ oddGapSums q := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨1 - u, odd_reflect hu, 1 - v, odd_reflect hv, by ring⟩
  · rintro ⟨u, hu, v, hv, he⟩
    exact ⟨1 - u, odd_reflect hu, 1 - v, odd_reflect hv, by linarith⟩

private theorem sums_small {q s : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hs : s ≤ q) :
    s ∈ oddGapSums q ↔
      (∃ t ∈ oddGapSums q, q ^ 2 * t = s) ∨
      (∃ t ∈ oddGapSums q, q - q ^ 2 + q ^ 2 * t = s) := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hx' := odd_bounds hq (by linarith) hx
    have hy' := odd_bounds hq (by linarith) hy
    rcases odd_small hq hq' hx (by linarith [hy'.1]) with ⟨u, hu, he⟩ | ⟨u, hu, he⟩ <;>
      rcases odd_small hq hq' hy (by linarith [hx'.1]) with ⟨v, hv, hf⟩ | ⟨v, hv, hf⟩
    · exact Or.inl ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by linarith [mul_add (q ^ 2) u v]⟩
    · exact Or.inr ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by linarith [mul_add (q ^ 2) u v]⟩
    · exact Or.inr ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by linarith [mul_add (q ^ 2) u v]⟩
    · have hp := mul_pos (pow_pos hq 2) (odd_bounds hq (by linarith) hu).1
      have hp' := mul_pos (pow_pos hq 2) (odd_bounds hq (by linarith) hv).1
      have hqq := mul_nonneg hq.le (show 0 ≤ 1 / 2 - q by linarith)
      nlinarith
  · rintro (⟨t, ⟨u, hu, v, hv, rfl⟩, rfl⟩ | ⟨t, ⟨u, hu, v, hv, rfl⟩, rfl⟩)
    · exact ⟨q ^ 2 * u, odd_mem.mpr (Or.inr (Or.inl ⟨u, hu, rfl⟩)),
        q ^ 2 * v, odd_mem.mpr (Or.inr (Or.inl ⟨v, hv, rfl⟩)), by ring⟩
    · exact ⟨q ^ 2 * u, odd_mem.mpr (Or.inr (Or.inl ⟨u, hu, rfl⟩)),
        q - q ^ 2 + q ^ 2 * v, odd_mem.mpr (Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))),
        by ring⟩

private theorem small_odd_point {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4) (ε : ℝ)
    (hε : 0 < ε) : ∃ u ∈ oddGaps q, u < ε := by
  have H (n : ℕ) : (q ^ 2) ^ n / 2 ∈ oddGaps q := by
    induction n with
    | zero => exact odd_mem.mpr (Or.inl ⟨by simp; linarith, by simp; linarith⟩)
    | succ n =>
      exact odd_mem.mpr (Or.inr (Or.inl ⟨_, ‹(q ^ 2) ^ n / 2 ∈ oddGaps q›, by rw [pow_succ]; ring⟩))
  have hlt : q ^ 2 < 1 := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - q by linarith)]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * ε by linarith) hlt
  exact ⟨_, H n, by linarith⟩

private theorem sums_large {q s : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hs : q < s) (hs' : s ≤ 1) : s ∈ oddGapSums q := by
  by_cases h : s ≤ 1 - q
  · obtain ⟨u, hu, hu'⟩ := small_odd_point hq hq' (s - q) (by linarith)
    have hb := odd_bounds hq (by linarith) hu
    exact ⟨u, hu, s - u, odd_mem.mpr (Or.inl ⟨by linarith, by linarith [hb.1]⟩), by ring⟩
  · have hm : s / 2 ∈ oddGaps q :=
      odd_mem.mpr (Or.inl ⟨by linarith, by linarith⟩)
    exact ⟨s / 2, hm, s / 2, hm, by ring⟩

private theorem gaps_open (q : ℝ) (hq : 0 < q) (n : ℕ) : IsOpen (gaps q n) := by
  induction n with
  | zero => exact isOpen_Ioo
  | succ n ih =>
    change IsOpen ((fun x : ℝ => q * x) '' gaps q n ∪ (fun x : ℝ => 1 - q + q * x) '' gaps q n)
    have hmul := (Homeomorph.mulLeft₀ q hq.ne').isOpenMap _ ih
    exact hmul.union (by
      rw [show (fun x : ℝ => 1 - q + q * x) =
        (fun x : ℝ => 1 - q + x) ∘ (fun x : ℝ => q * x) by rfl,
        Set.image_comp]
      exact (isOpenMap_add_left (1 - q)) _ hmul)

private theorem sums_open (q : ℝ) (hq : 0 < q) : IsOpen (oddGapSums q) := by
  have hodd : IsOpen (oddGaps q) := isOpen_iUnion (fun n => gaps_open q hq (2 * n))
  have he : oddGapSums q = ⋃ u : oddGaps q, (fun v : ℝ => u.val + v) '' oddGaps q := by
    ext s
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact mem_iUnion.mpr ⟨⟨u, hu⟩, v, hv, rfl⟩
    · intro hs
      obtain ⟨u, v, hv, rfl⟩ := mem_iUnion.mp hs
      exact ⟨u, u.property, v, hv, rfl⟩
  rw [he]
  exact isOpen_iUnion fun u => (isOpenMap_add_left u.val) _ hodd

private theorem missing_compact {q : ℝ} (hq : 0 < q) : IsCompact (missingSums q) :=
  isCompact_Icc.diff (sums_open q hq)

private theorem missing_zero {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    0 ∈ missingSums q := by
  refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
  intro hs
  exact (lt_irrefl (0 : ℝ)) (sums_bounds hq hq' hs).1

private theorem missing_subset {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    missingSums q ⊆ Icc 0 q := by
  intro x hx
  exact ⟨hx.1.1, le_of_not_gt fun h => hx.2 (sums_large hq hq' h hx.1.2)⟩


private theorem missing_step {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    missingSums q = compactStep q (missingSums q) := by
  have hr : 0 < q ^ 2 := pow_pos hq 2
  have hsep : 2 * q ^ 2 < q - q ^ 2 := by
    nlinarith [mul_pos hq (show 0 < 1 - 3*q by linarith)]
  ext x
  constructor
  · intro hx
    have hb := missing_subset hq hq' hx
    by_cases hsmall : x ≤ 2 * q ^ 2
    · let t := x / q ^ 2
      have he : q ^ 2 * t = x := by dsimp [t]; field_simp
      have ht0 : 0 ≤ t := div_nonneg hb.1 hr.le
      have ht2 : t ≤ 2 := (div_le_iff₀ hr).mpr (by linarith)
      have hn : t ∉ oddGapSums q := fun h =>
        hx.2 ((sums_small hq hq' hb.2).mpr (Or.inl ⟨t, h, he⟩))
      by_cases ht1 : t ≤ 1
      · exact Or.inl (Or.inl (Or.inl ⟨t, ⟨⟨ht0, ht1⟩, hn⟩, he⟩))
      · have hm : 2 - t ∈ missingSums q :=
          ⟨⟨by linarith, by linarith⟩, fun h => hn ((sums_reflect q t).mpr h)⟩
        exact Or.inl (Or.inl (Or.inr ⟨2 - t, hm, by nlinarith⟩))
    · by_cases hmid : x ≤ q - q ^ 2
      · exact Or.inl (Or.inr ⟨le_of_not_ge hsmall, hmid⟩)
      · let t := (x - (q - q ^ 2)) / q ^ 2
        have he : q - q ^ 2 + q ^ 2 * t = x := by dsimp [t]; field_simp; ring
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hr.le
        have ht1 : t ≤ 1 := (div_le_iff₀ hr).mpr (by linarith [hb.2])
        have hn : t ∉ oddGapSums q := fun h =>
          hx.2 ((sums_small hq hq' hb.2).mpr (Or.inr ⟨t, h, he⟩))
        exact Or.inr ⟨t, ⟨⟨ht0, ht1⟩, hn⟩, he⟩
  · intro hx
    have hleft (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hn : t ∉ oddGapSums q) :
        q ^ 2 * t ∈ missingSums q := by
      have hmul0 := mul_nonneg hr.le ht0
      have hmul2 := mul_le_mul_of_nonneg_left ht2 hr.le
      have hb : q ^ 2 * t ≤ q := by linarith
      refine ⟨⟨hmul0, by linarith⟩, ?_⟩
      intro hs
      rcases (sums_small hq hq' hb).mp hs with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
      · exact hn (by rwa [mul_left_cancel₀ hr.ne' he] at hz)
      · have hp := mul_pos hr (sums_bounds hq hq' hz).1
        linarith
    rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ht) | ⟨t, ht, rfl⟩
    · exact hleft t ht.1.1 (by linarith [ht.1.2]) ht.2
    · convert hleft (2 - t) (by linarith [ht.1.2]) (by linarith [ht.1.1])
        (fun h => ht.2 ((sums_reflect q t).mpr h)) using 1
      ring
    · have hb : x ≤ q := by linarith [ht.2]
      refine ⟨⟨by linarith [ht.1], by linarith⟩, ?_⟩
      intro hs
      rcases (sums_small hq hq' hb).mp hs with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
      · have hp := mul_lt_mul_of_pos_left (sums_bounds hq hq' hz).2 hr
        linarith [ht.1]
      · have hp := mul_pos hr (sums_bounds hq hq' hz).1
        linarith [ht.2]
    · have hp := mul_nonneg hr.le ht.1.1
      have hp' := mul_le_mul_of_nonneg_left ht.1.2 hr.le
      have hb : q - q ^ 2 + q ^ 2 * t ≤ q := by linarith
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      intro hs
      rcases (sums_small hq hq' hb).mp hs with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
      · have hp'' := mul_lt_mul_of_pos_left (sums_bounds hq hq' hz).2 hr
        linarith
      · have he' : z = t := mul_left_cancel₀ hr.ne' (by linarith)
        exact ht.2 (he' ▸ hz)

private theorem missing_max {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    IsGreatest (missingSums q) ((q - q ^ 2) / (1 - q ^ 2)) := by
  obtain ⟨m, hm⟩ := (missing_compact hq).exists_isGreatest ⟨0, missing_zero hq hq'⟩
  have hr : 0 < q ^ 2 := pow_pos hq 2
  have hsep : 2 * q ^ 2 < q - q ^ 2 := by
    nlinarith [mul_pos hq (show 0 < 1 - 3*q by linarith)]
  have hden : 0 < 1 - q ^ 2 := by linarith
  have hm0 := (hm.1 : m ∈ missingSums q).1.1
  have hbase : q - q ^ 2 + q ^ 2 * m ∈ missingSums q := by
    rw [missing_step hq hq']
    exact Or.inr ⟨m, hm.1, rfl⟩
  have hge := hm.2 hbase
  have hle : m ≤ q - q ^ 2 + q ^ 2 * m := by
    have h := hm.1
    rw [missing_step hq hq'] at h
    rcases h with ((⟨t, ht, he⟩ | ⟨t, ht, he⟩) | ht) | ⟨t, ht, he⟩
    · have hmul := mul_le_mul_of_nonneg_left (hm.2 ht) hr.le
      linarith
    · have hp := mul_nonneg hr.le ht.1.1
      have hp' := mul_nonneg hr.le hm0
      linarith
    · have hp := mul_nonneg hr.le hm0
      linarith [ht.2]
    · have hmul := mul_le_mul_of_nonneg_left (hm.2 ht) hr.le
      linarith
  have he : m = (q - q ^ 2) / (1 - q ^ 2) := (eq_div_iff hden.ne').mpr (by linarith)
  exact he ▸ hm

private theorem fixed_subset {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    {K L : Set ℝ} (hK : K ⊆ Icc 0 1) (hL : L ⊆ Icc 0 1)
    (hLc : IsClosed L) (hLn : L.Nonempty)
    (hKf : K = compactStep q K) (hLf : L = compactStep q L) : K ⊆ L := by
  have hr : 0 < q ^ 2 := pow_pos hq 2
  have hlt : q ^ 2 < 1 := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - q by linarith)]
  have near (n : ℕ) : ∀ x ∈ K, ∃ y ∈ L, dist x y ≤ (q ^ 2) ^ n := by
    induction n with
    | zero =>
      intro x hx
      obtain ⟨y, hy⟩ := hLn
      have hx' := hK hx
      have hy' := hL hy
      refine ⟨y, hy, ?_⟩
      rw [pow_zero, Real.dist_eq, abs_le]
      exact ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩
    | succ n ih =>
      intro x hx
      rw [hKf] at hx
      rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ht) | ⟨t, ht, rfl⟩
      · obtain ⟨y, hy, hd⟩ := ih t ht
        refine ⟨q ^ 2 * y, ?_, ?_⟩
        · rw [hLf]
          exact Or.inl (Or.inl (Or.inl ⟨y, hy, rfl⟩))
        · rw [Real.dist_eq, show q ^ 2 * t - q ^ 2 * y = q ^ 2 * (t - y) by ring,
            abs_mul, abs_of_pos hr, pow_succ' (q ^ 2) n]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hd) hr.le
      · obtain ⟨y, hy, hd⟩ := ih t ht
        refine ⟨2 * q ^ 2 - q ^ 2 * y, ?_, ?_⟩
        · rw [hLf]
          exact Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩))
        · rw [Real.dist_eq, show 2 * q ^ 2 - q ^ 2 * t - (2 * q ^ 2 - q ^ 2 * y) =
              -(q ^ 2 * (t - y)) by ring, abs_neg, abs_mul, abs_of_pos hr,
            pow_succ' (q ^ 2) n]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hd) hr.le
      · refine ⟨x, ?_, by rw [dist_self]; positivity⟩
        rw [hLf]
        exact Or.inl (Or.inr ht)
      · obtain ⟨y, hy, hd⟩ := ih t ht
        refine ⟨q - q ^ 2 + q ^ 2 * y, ?_, ?_⟩
        · rw [hLf]
          exact Or.inr ⟨y, hy, rfl⟩
        · rw [Real.dist_eq, show q - q ^ 2 + q ^ 2 * t - (q - q ^ 2 + q ^ 2 * y) =
              q ^ 2 * (t - y) by ring, abs_mul, abs_of_pos hr,
            pow_succ' (q ^ 2) n]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hd) hr.le
  intro x hx
  rw [← hLc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
  obtain ⟨y, hy, hd⟩ := near n x hx
  exact ⟨y, hy, lt_of_le_of_lt (by simpa [dist_comm] using hd) hn⟩

private theorem fixed_unique {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    {L : Set ℝ} (hL : L ⊆ Icc 0 1) (hLc : IsCompact L)
    (hLn : L.Nonempty) (hLf : L = compactStep q L) : L = missingSums q := by
  have hK : missingSums q ⊆ Icc 0 1 := fun _ hx => hx.1
  have hc := missing_compact hq
  have hn : (missingSums q).Nonempty := ⟨0, missing_zero hq hq'⟩
  exact Subset.antisymm
    (fixed_subset hq hq' hL hK hc.isClosed hn hLf (missing_step hq hq'))
    (fixed_subset hq hq' hK hL hLc.isClosed hLn (missing_step hq hq') hLf)

private theorem upper_exclusion {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hd : (1 - q) / 2 < d) : d ∉ distanceCenter (adjoint q) := by
  have hqhalf : q < 1 / 2 := by linarith
  rw [distance_mem (by linarith)]
  intro H
  by_cases hd' : d ≤ 1 / 2
  · obtain ⟨u, hu, hu'⟩ := small_odd_point hq hq' ((2*d - (1-q))/q)
      (div_pos (by linarith) hq)
    have hb := odd_bounds hq hqhalf hu
    have hmul := (lt_div_iff₀ hq).mp hu'
    have hqu := mul_pos hq hb.1
    let x := 1 - q + q*u - d
    have hx : x ∈ adjoint q := middle_mem hq hqhalf ⟨by dsimp [x]; linarith,
      by dsimp [x]; nlinarith [mul_lt_mul_of_pos_left hb.2 hq]⟩
    rcases H x hx with hl | hr
    · have h := hl.1.1
      dsimp [x] at h
      nlinarith
    · exact hr.2 (even_mem.mpr (Or.inr ⟨u, hu, by dsimp [x]; ring⟩))
  · have hx : (1 / 2 : ℝ) ∈ adjoint q := middle_mem hq hqhalf ⟨by linarith, by linarith⟩
    rcases H _ hx with hl | hr
    · linarith [hl.1.1]
    · linarith [hr.1.2]

/-- The exact upper band, compact three-map recursion and its greatest
    displacement, for all ratios through one quarter. -/
private theorem band_formula (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    IsCompact (missingSums q) ∧ (missingSums q).Nonempty ∧
    missingSums q = compactStep q (missingSums q) ∧
    IsGreatest (missingSums q) ((q - q ^ 2) / (1 - q ^ 2)) ∧
    distanceCenter (adjoint q) ∩ Icc (1 / 2 - q) ((1 - q) / 2) =
      (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q := by
  refine ⟨missing_compact hq, ⟨0, missing_zero hq hq'⟩, missing_step hq hq',
    missing_max hq hq', ?_⟩
  ext d
  constructor
  · rintro ⟨hd, hd'⟩
    refine ⟨2 * (d - (1 / 2 - q)) / q, ⟨⟨div_nonneg (by linarith [hd'.1]) hq.le,
      (div_le_iff₀ hq).mpr (by linarith [hd'.2])⟩,
        (upper_band_iff hq hq' hd'.1 hd'.2).mp hd⟩, ?_⟩
    field_simp; ring
  · rintro ⟨t, ht, rfl⟩
    have h0 := mul_nonneg (show 0 ≤ q / 2 by positivity) ht.1.1
    have h1 := mul_le_mul_of_nonneg_left ht.1.2 (show 0 ≤ q / 2 by positivity)
    have hl : 1 / 2 - q ≤ 1 / 2 - q + q / 2 * t := by linarith
    have hu : 1 / 2 - q + q / 2 * t ≤ (1 - q) / 2 := by linarith
    refine ⟨(upper_band_iff hq hq' hl hu).mpr ?_, ⟨hl, hu⟩⟩
    rw [show 2 * (1 / 2 - q + q / 2 * t - (1 / 2 - q)) / q = t by
      apply (div_eq_iff hq.ne').mpr
      ring]
    exact ht.2

/-- The independent nonempty compact fixed point determines the upper band,
    including the greatest distance of the entire normalized center. -/
public theorem upper_band_formula (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    ∃ K : Set ℝ, K ⊆ Icc 0 1 ∧ IsCompact K ∧ K.Nonempty ∧
      K = compactStep q K ∧
      (∀ L : Set ℝ, L ⊆ Icc 0 1 → IsCompact L → L.Nonempty →
        L = compactStep q L → L = K) ∧
      K = missingSums q ∧
      IsGreatest K ((q - q ^ 2) / (1 - q ^ 2)) ∧
      distanceCenter (adjoint q) ∩ Icc (1 / 2 - q) ((1 - q) / 2) =
        (fun t => 1 / 2 - q + q / 2 * t) '' K ∧
      IsGreatest (distanceCenter (adjoint q)) (1 / 2 - q + q ^ 2 / (2 * (1 + q))) := by
  obtain ⟨hc, hn, hf, hm, hb⟩ := band_formula q hq hq'
  refine ⟨missingSums q, fun _ hx => hx.1, hc, hn, hf,
    fun L hL hLc hLn hLf => fixed_unique hq hq' hL hLc hLn hLf, rfl, hm, hb, ?_⟩
  have he : 1 / 2 - q + q / 2 * ((q - q ^ 2) / (1 - q ^ 2)) =
      1 / 2 - q + q ^ 2 / (2 * (1 + q)) := by
    have h1 : 1 - q ^ 2 ≠ 0 := ne_of_gt (by nlinarith [mul_nonneg hq.le (show 0 ≤ 1-q by linarith)])
    have h2 : 1 + q ≠ 0 := by positivity
    field_simp
    ring
  have hd : 1 / 2 - q + q ^ 2 / (2 * (1 + q)) ∈
      distanceCenter (adjoint q) ∩ Icc (1 / 2 - q) ((1 - q) / 2) := by
    rw [hb]
    exact ⟨_, hm.1, he⟩
  refine ⟨hd.1, ?_⟩
  intro d hd'
  by_cases hl : d < 1 / 2 - q
  · exact le_trans hl.le hd.2.1
  · have hu : d ≤ (1 - q) / 2 := le_of_not_gt fun h => upper_exclusion hq hq' h hd'
    have hmem : d ∈ distanceCenter (adjoint q) ∩ Icc (1 / 2 - q) ((1 - q) / 2) :=
      ⟨hd', le_of_not_gt hl, hu⟩
    rw [hb] at hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    have hmul := mul_le_mul_of_nonneg_left (hm.2 ht) (show 0 ≤ q / 2 by positivity)
    linarith

private theorem four_sq_le {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    4 * q ^ 2 ≤ q := by
  nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - 4 * q by linarith)]

private theorem adjoint_reflect {q x : ℝ} : 1 - x ∈ adjoint q ↔ x ∈ adjoint q := by
  have reflect {y : ℝ} (hy : y ∈ adjoint q) : 1 - y ∈ adjoint q := by
    refine ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, ?_⟩
    intro he
    obtain ⟨n, hn⟩ := mem_iUnion.mp he
    apply hy.2
    exact mem_iUnion.mpr ⟨n, by simpa using gaps_reflect q _ hn⟩
  exact ⟨fun h => by simpa using reflect h, reflect⟩

private theorem even_mul_iff {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hx : x ≤ 1) : q * x ∈ evenGaps q ↔ x ∈ oddGaps q := by
  constructor
  · intro he
    rcases even_mem.mp he with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · rwa [show x = u from (mul_left_cancel₀ hq.ne' he).symm]
    · have hu0 := (odd_bounds hq (by linarith) hu).1
      nlinarith [mul_pos hq hu0, mul_le_mul_of_nonneg_left hx hq.le]
  · exact fun h => even_mem.mpr (Or.inl ⟨x, h, rfl⟩)

private theorem odd_mul_iff {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hx : x ≤ 1) : q * x ∈ oddGaps q ↔ x ∈ evenGaps q := by
  constructor
  · intro ho
    obtain ⟨n, hn⟩ := mem_iUnion.mp ho
    cases n with
    | zero =>
      change q < q * x ∧ _ at hn
      nlinarith [mul_le_mul_of_nonneg_left hx hq.le]
    | succ n =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega] at hn
      rcases hn with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
      · exact mem_iUnion.mpr ⟨n, (mul_left_cancel₀ hq.ne' he) ▸ hu⟩
      · have hu0 := (gaps_bounds hq (by linarith) _ hu).1
        nlinarith [mul_pos hq hu0, mul_le_mul_of_nonneg_left hx hq.le]
  · intro he
    obtain ⟨n, hn⟩ := mem_iUnion.mp he
    apply mem_iUnion.mpr
    refine ⟨n + 1, ?_⟩
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    exact Or.inl ⟨x, hn, rfl⟩

private theorem left_reflect {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hx : x ∈ Icc 0 q) : q - x ∈ adjoint q ↔ x ∈ adjoint q := by
  have hy : x / q ∈ Icc 0 1 :=
    ⟨div_nonneg hx.1 hq.le, (div_le_iff₀ hq).mpr (by simpa using hx.2)⟩
  have h1 : q * (x / q) = x := by field_simp
  have h2 : q * (1 - x / q) = q - x := by rw [mul_sub, mul_one, h1]
  have h3 : (1 - x / q) ∈ oddGaps q ↔ x / q ∈ oddGaps q :=
    ⟨fun h => by simpa using odd_reflect h, odd_reflect⟩
  change (q - x ∈ Icc 0 1 ∧ q - x ∉ evenGaps q) ↔
    (x ∈ Icc 0 1 ∧ x ∉ evenGaps q)
  have h4 : q - x ∈ Icc 0 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h5 : x ∈ Icc 0 1 := ⟨hx.1, by linarith [hx.2]⟩
  have he : (q - x) ∈ evenGaps q ↔ x ∈ evenGaps q :=
    calc
      (q - x) ∈ evenGaps q ↔ (1 - x / q) ∈ oddGaps q :=
        h2 ▸ even_mul_iff hq hq' (by linarith [hy.1])
      _ ↔ x / q ∈ oddGaps q := h3
      _ ↔ x ∈ evenGaps q := (h1 ▸ even_mul_iff hq hq' hy.2).symm
  rw [he]
  exact ⟨fun h => ⟨h5, h.2⟩, fun h => ⟨h4, h.2⟩⟩

private theorem left_copy {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hx : x ∈ Icc 0 1) : q ^ 2 * x ∈ adjoint q ↔ x ∈ adjoint q := by
  have hm : q * x ∈ Icc 0 1 :=
    ⟨mul_nonneg hq.le hx.1, by nlinarith [mul_le_mul_of_nonneg_left hx.2 hq.le]⟩
  have hsq : q ^ 2 * x ∈ Icc 0 1 :=
    ⟨mul_nonneg (sq_nonneg _) hx.1, by
      nlinarith [mul_le_mul_of_nonneg_left hx.2 (sq_nonneg q), four_sq_le hq hq']⟩
  change (q ^ 2 * x ∈ Icc 0 1 ∧ q ^ 2 * x ∉ evenGaps q) ↔
    (x ∈ Icc 0 1 ∧ x ∉ evenGaps q)
  have he : q ^ 2 * x ∈ evenGaps q ↔ x ∈ evenGaps q := by
    rw [show q ^ 2 * x = q * (q * x) by ring, even_mul_iff hq hq' hm.2,
      odd_mul_iff hq hq' hx.2]
  rw [he]
  exact ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨hsq, h.2⟩⟩

private theorem adjoint_zero {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    (0 : ℝ) ∈ adjoint q := by
  refine ⟨by simp, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  exact (lt_irrefl (0 : ℝ)) (gaps_bounds hq (by linarith) _ hn).1

private theorem first_gap {q x : ℝ} (hq : 0 < q)
    (hx : x ∈ Ioo (q ^ 2) (q - q ^ 2)) : x ∉ adjoint q := by
  intro h
  apply h.2
  refine even_mem.mpr (Or.inl ⟨x / q, mem_iUnion.mpr ⟨0, ?_⟩, ?_⟩)
  · exact ⟨(lt_div_iff₀ hq).mpr (by nlinarith [hx.1]),
      (div_lt_iff₀ hq).mpr (by nlinarith [hx.2])⟩
  · field_simp

private theorem left_small_rep {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hx : x ∈ adjoint q) (hx' : x ≤ q ^ 2) : ∃ u ∈ adjoint q, q ^ 2 * u = x := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have h : x / q ^ 2 ∈ Icc 0 1 :=
    ⟨div_nonneg hx.1.1 hr.le, (div_le_iff₀ hr).mpr (by simpa using hx')⟩
  have he : q ^ 2 * (x / q ^ 2) = x := by field_simp
  exact ⟨_, (left_copy hq hq' h).mp (he.symm ▸ hx), he⟩

private theorem left_distance {q d x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (h : d ∈ distanceCenter (adjoint q)) (hx : x ∈ adjoint q) (hx' : x ≤ q) :
    ∃ y ∈ adjoint q, y ≤ q ∧ |x - y| = q ^ 2 * d := by
  have side {z : ℝ} (hz : z ∈ adjoint q) (hz' : z ≤ q ^ 2) :
      ∃ y ∈ adjoint q, y ≤ q ^ 2 ∧ |z - y| = q ^ 2 * d := by
    obtain ⟨u, hu, rfl⟩ := left_small_rep hq hq' hz hz'
    obtain ⟨v, hv, he⟩ := h.2 u hu
    refine ⟨q ^ 2 * v, (left_copy hq hq' hv.1).mpr hv, ?_, ?_⟩
    · simpa using mul_le_mul_of_nonneg_left hv.1.2 (sq_nonneg q)
    · rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg q), he]
  have hqr := four_sq_le hq hq'
  by_cases hs : x ≤ q ^ 2
  · obtain ⟨y, hy, hy', he⟩ := side hx hs
    exact ⟨y, hy, by linarith, he⟩
  · have hb : q - q ^ 2 ≤ x := by
      by_contra hn
      exact first_gap hq ⟨lt_of_not_ge hs, lt_of_not_ge hn⟩ hx
    obtain ⟨y, hy, hy', he⟩ :=
      side ((left_reflect hq hq' ⟨hx.1.1, hx'⟩).mpr hx) (by linarith)
    refine ⟨q - y, (left_reflect hq hq' ⟨hy.1.1, by linarith⟩).mpr hy,
      by linarith [hy.1.1], ?_⟩
    rwa [show x - (q - y) = -((q - x) - y) by ring, abs_neg]

/-- Distances through half the first side length are tested inside the four
    side copies, with the closed middle interval furnishing its own partners. -/
private theorem small_distance_iff {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hd : 0 ≤ d) (hd' : d ≤ q ^ 2 / 2) :
    d ∈ distanceCenter (adjoint q) ↔ d / q ^ 2 ∈ distanceCenter (adjoint q) := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hqr := four_sq_le hq hq'
  have he : q ^ 2 * (d / q ^ 2) = d := by field_simp
  constructor
  · intro h
    refine ⟨div_nonneg hd hr.le, fun u hu => ?_⟩
    obtain ⟨y, hy, hy'⟩ := h.2 (q ^ 2 * u) ((left_copy hq hq' hu.1).mpr hu)
    have hupper : y ≤ 3 * q ^ 2 / 2 := by
      have h1 := (abs_le.mp hy'.le).1
      nlinarith [mul_le_mul_of_nonneg_left hu.1.2 hr.le]
    have hy0 : y ≤ q ^ 2 := by
      by_contra hn
      exact first_gap hq ⟨lt_of_not_ge hn, by linarith⟩ hy
    obtain ⟨v, hv, rfl⟩ := left_small_rep hq hq' hy hy0
    refine ⟨v, hv, (eq_div_iff hr.ne').mpr ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hr, mul_comm] at hy'
    exact hy'
  · intro h
    refine ⟨hd, fun x hx => ?_⟩
    have side {z : ℝ} (hz : z ∈ adjoint q) (hz' : z ≤ q) :
        ∃ y ∈ adjoint q, |z - y| = d := by
      obtain ⟨y, hy, _, hy'⟩ := left_distance hq hq' h hz hz'
      exact ⟨y, hy, hy'.trans he⟩
    by_cases hxL : x ≤ q
    · exact side hx hxL
    by_cases hxR : 1 - q ≤ x
    · obtain ⟨y, hy, hy'⟩ := side (adjoint_reflect.mpr hx) (by linarith)
      exact ⟨1 - y, adjoint_reflect.mpr hy, by
        rwa [show x - (1 - y) = -((1 - x) - y) by ring, abs_neg]⟩
    have middle : (∀ z ∈ Icc q (1 - q), z - d ∈ adjoint q ∨ z + d ∈ adjoint q) := by
      intro z hz
      by_cases hz' : z ≤ 1 / 2
      · exact Or.inr (middle_mem hq (by linarith) ⟨by linarith [hz.1], by linarith⟩)
      · exact Or.inl (middle_mem hq (by linarith) ⟨by linarith, by linarith [hz.2]⟩)
    rcases middle x ⟨by linarith, by linarith⟩ with hl | hu
    · exact ⟨x - d, hl, by rw [show x - (x - d) = d by ring, abs_of_nonneg hd]⟩
    · exact ⟨x + d, hu, by rw [show x - (x + d) = -d by ring, abs_neg, abs_of_nonneg hd]⟩

private theorem lower_exclusion {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hd : q ^ 2 / 2 < d) (hd' : d < q - q ^ 2) : d ∉ distanceCenter (adjoint q) := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hqr := four_sq_le hq hq'
  rw [distance_mem (by linarith)]
  intro h
  by_cases hd'' : d ≤ q ^ 2
  · have hx : q ^ 2 / 2 ∈ adjoint q := by
      rw [show q ^ 2 / 2 = q ^ 2 * (1 / 2) by ring]
      exact (left_copy hq hq' (by norm_num)).mpr
        (middle_mem hq (by linarith) ⟨by linarith, by linarith⟩)
    rcases h _ hx with hl | hh
    · linarith [hl.1.1]
    · exact first_gap hq ⟨by linarith, by linarith⟩ hh
  · rcases h 0 (adjoint_zero hq hq') with hl | hh
    · linarith [hl.1.1]
    · exact first_gap hq ⟨by linarith, by linarith⟩ hh

private theorem middle_distance {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hd : q ≤ d) (hd' : d ≤ 1 / 2 - q) : d ∈ distanceCenter (adjoint q) := by
  rw [distance_mem (by linarith)]
  intro x hx
  by_cases hm : x ≤ 1 / 2
  · exact Or.inr (middle_mem hq (by linarith) ⟨by linarith [hx.1.1], by linarith⟩)
  · exact Or.inl (middle_mem hq (by linarith) ⟨by linarith, by linarith [hx.1.2]⟩)


/-- Reflection of the part of the adjoint at or below the endpoint m. -/
private def symmetricTruncation (q m : ℝ) : Prop :=
  ∀ x ∈ adjoint q, x ≤ m → m - x ∈ adjoint q

private theorem lower_band_test {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hb : q - q ^ 2 ≤ d) (hd : d ≤ q) :
    d ∈ distanceCenter (adjoint q) ↔ symmetricTruncation q (q - d) := by
  have hqr := four_sq_le hq hq'
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hd0 : 0 ≤ d := by linarith
  rw [distance_mem hd0]
  constructor
  · intro h x hx hxm
    have hI : q - d - x ∈ Icc 0 q := ⟨by linarith, by linarith [hx.1.1]⟩
    rcases h x hx with hl | hu
    · linarith [hl.1.1]
    · apply (left_reflect hq hq' hI).mp
      convert hu using 1
      ring
  · intro h
    have left {x : ℝ} (hx : x ∈ adjoint q) (hx' : x ≤ 1 / 2) : x + d ∈ adjoint q := by
      by_cases hxm : x ≤ q - d
      · have hI : q - d - x ∈ Icc 0 q := ⟨by linarith, by linarith [hx.1.1]⟩
        convert (left_reflect hq hq' hI).mpr (h x hx hxm) using 1
        ring
      · exact middle_mem hq (by linarith) ⟨by linarith, by linarith⟩
    intro x hx
    by_cases hx' : x ≤ 1 / 2
    · exact Or.inr (left hx hx')
    · apply Or.inl
      convert adjoint_reflect.mpr (left (adjoint_reflect.mpr hx) (by linarith)) using 1
      ring

private theorem truncation_scale {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hm : m ∈ Icc 0 1) :
    symmetricTruncation q (q ^ 2 * m) ↔ symmetricTruncation q m := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hull {x : ℝ} (hx : x ∈ adjoint q) (hxm : x ≤ m) : m - x ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr hxm, by linarith [hm.2, hx.1.1]⟩
  constructor
  · intro h x hx hxm
    have hmem := h _ ((left_copy hq hq' hx.1).mpr hx) (mul_le_mul_of_nonneg_left hxm hr.le)
    rw [← mul_sub] at hmem
    exact (left_copy hq hq' (hull hx hxm)).mp hmem
  · intro h x hx hxm
    obtain ⟨u, hu, rfl⟩ := left_small_rep hq hq' hx
      (hxm.trans (by simpa using mul_le_mul_of_nonneg_left hm.2 hr.le))
    have hum : u ≤ m := (mul_le_mul_iff_right₀ hr).mp hxm
    rw [← mul_sub]
    exact (left_copy hq hq' (hull hu hum)).mpr (h u hu hum)

private theorem first_gap_endpoints {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    q ^ 2 ∈ adjoint q ∧ q - q ^ 2 ∈ adjoint q := by
  have hqr := four_sq_le hq hq'
  have hr : q ^ 2 ∈ adjoint q := by
    simpa using (left_copy hq hq' (x := 1) (by simp)).mpr
      (by simpa using adjoint_reflect.mpr (adjoint_zero hq hq'))
  exact ⟨hr, (left_reflect hq hq' ⟨sq_nonneg q, by linarith [sq_nonneg q]⟩).mpr hr⟩

/-- Any gap longer than a side copy is one of the two first even-order gaps. -/
private theorem large_gap {q l u : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hl : l ∈ adjoint q) (hu : u ∈ adjoint q) (hlen : q ^ 2 < u - l)
    (hgap : ∀ z ∈ Ioo l u, z ∉ adjoint q) :
    (l = q ^ 2 ∧ u = q - q ^ 2) ∨ (l = 1 - (q - q ^ 2) ∧ u = 1 - q ^ 2) := by
  have hqr := four_sq_le hq hq'
  have hr : 0 < q ^ 2 := pow_pos hq _
  obtain ⟨hrm, hbm⟩ := first_gap_endpoints hq hq'
  have left {a b : ℝ} (ha : a ∈ adjoint q) (hb : b ∈ adjoint q) (hw : q ^ 2 < b - a)
      (hg : ∀ z ∈ Ioo a b, z ∉ adjoint q) (hm : (a + b) / 2 ≤ 1 / 2) :
      a = q ^ 2 ∧ b = q - q ^ 2 := by
    let x := (a + b) / 2
    have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hn := hg x hx
    have bracket {s t : ℝ} (hs : s ∈ adjoint q) (ht : t ∈ adjoint q)
        (hsx : s < x) (hxt : x < t) : s ≤ a ∧ b ≤ t := by
      constructor
      · exact le_of_not_gt (fun h => hg s ⟨h, hsx.trans hx.2⟩ hs)
      · exact le_of_not_gt (fun h => hg t ⟨hx.1.trans hxt, h⟩ ht)
    have hxq : x < q := by
      by_contra he
      exact hn (middle_mem hq (by linarith) ⟨le_of_not_gt he,
        by dsimp [x]; linarith⟩)
    rcases lt_trichotomy x (q ^ 2) with hs | hs | hs
    · have hh := bracket (adjoint_zero hq hq') hrm (hx.1.trans_le' ha.1.1) hs
      exfalso
      linarith [hh.1, hh.2]
    · exact (hn (hs.symm ▸ hrm)).elim
    rcases lt_trichotomy x (q - q ^ 2) with ht | ht | ht
    · have hh := bracket hrm hbm hs ht
      have hla : a ≤ q ^ 2 := by
        by_contra he
        exact first_gap hq ⟨lt_of_not_ge he, hx.1.trans ht⟩ ha
      have hub : q - q ^ 2 ≤ b := by
        by_contra he
        exact first_gap hq ⟨hs.trans hx.2, lt_of_not_ge he⟩ hb
      exact ⟨le_antisymm hla hh.1, le_antisymm hh.2 hub⟩
    · exact (hn (ht.symm ▸ hbm)).elim
    · have hh := bracket hbm (middle_mem hq (by linarith) ⟨le_rfl, by linarith⟩) ht hxq
      exfalso
      linarith [hh.1, hh.2]
  by_cases hm : (l + u) / 2 ≤ 1 / 2
  · exact Or.inl (left hl hu hlen hgap hm)
  · have h := left (adjoint_reflect.mpr hu) (adjoint_reflect.mpr hl)
      (by linarith) (fun z hz hz' => hgap (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
        (adjoint_reflect.mpr hz')) (by linarith)
    exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem truncation_above_side {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hm : q ^ 2 < m) (hs : symmetricTruncation q m) : m = q ∨ m = 1 := by
  have hqr := four_sq_le hq hq'
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hma : m ∈ adjoint q := by
    simpa using hs 0 (adjoint_zero hq hq') (by linarith)
  have hb : q - q ^ 2 ≤ m := by
    by_contra hn
    exact first_gap hq ⟨hm, lt_of_not_ge hn⟩ hma
  obtain ⟨hrm, hbm⟩ := first_gap_endpoints hq hq'
  have hg : ∀ z ∈ Ioo (m - (q - q ^ 2)) (m - q ^ 2), z ∉ adjoint q := by
    intro z hz hz'
    exact first_gap hq ⟨by linarith [hz.2], by linarith [hz.1]⟩
      (hs z hz' (by linarith [hz.2]))
  rcases large_gap hq hq' (hs _ hbm hb) (hs _ hrm hm.le) (by linarith) hg with h | h
  · exact Or.inl (by linarith [h.1])
  · exact Or.inr (by linarith [h.1])

private theorem truncation_iff {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hm : m ∈ Icc 0 1) : symmetricTruncation q m ↔ m = 0 ∨ ∃ n : ℕ, m = q ^ n := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hqr := four_sq_le hq hq'
  have hr1 : q ^ 2 < 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  constructor
  · intro hs
    rcases eq_or_lt_of_le hm.1 with hm0 | hm0
    · exact Or.inl hm0.symm
    right
    have descend (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 1)
        (hpow : (q ^ 2) ^ n < t) (hst : symmetricTruncation q t) : ∃ k : ℕ, t = q ^ k := by
      induction n generalizing t with
      | zero => simp only [pow_zero] at hpow; exact (not_lt_of_ge ht.2 hpow).elim
      | succ n ih =>
        by_cases hts : q ^ 2 < t
        · rcases truncation_above_side hq hq' hts hst with he | he
          · exact ⟨1, by simpa using he⟩
          · exact ⟨0, by simpa using he⟩
        · have hT : t / q ^ 2 ∈ Icc 0 1 :=
            ⟨div_nonneg ht.1 hr.le, (div_le_iff₀ hr).mpr (by simpa using le_of_not_gt hts)⟩
          have he : q ^ 2 * (t / q ^ 2) = t := by field_simp
          have hnext : symmetricTruncation q (t / q ^ 2) :=
            (truncation_scale hq hq' hT).mp (he.symm ▸ hst)
          have hp : (q ^ 2) ^ n < t / q ^ 2 :=
            (lt_div_iff₀ hr).mpr (by simpa only [pow_succ] using hpow)
          obtain ⟨k, hk⟩ := ih _ hT hp hnext
          exact ⟨k + 2, by rw [pow_add, mul_comm, ← hk, he]⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hm0 hr1
    exact descend n m hm hn hs
  · rintro (rfl | ⟨n, rfl⟩)
    · intro x hx hx'
      have he : x = 0 := le_antisymm hx' hx.1.1
      simpa [he] using hx
    · clear hm
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rcases n with _ | _ | n
        · rw [pow_zero]
          exact fun _ hx _ => adjoint_reflect.mpr hx
        · rw [pow_one]
          exact fun x hx hx' => (left_reflect hq hq' ⟨hx.1.1, hx'⟩).mpr hx
        · rw [show q ^ (n + 1 + 1) = q ^ 2 * q ^ n by rw [← pow_add]; congr 1; omega]
          exact (truncation_scale hq hq'
            ⟨pow_nonneg hq.le _, pow_le_one₀ hq.le hq1⟩).mpr (ih n (by omega))

private theorem lower_band_iff {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hb : q - q ^ 2 ≤ d) (hd : d ≤ q) :
    d ∈ distanceCenter (adjoint q) ↔ d = q ∨ ∃ n : ℕ, d = q - q ^ (n + 2) := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hm : (q - d) / q ^ 2 ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hd) hr.le, (div_le_iff₀ hr).mpr (by linarith)⟩
  have he : q ^ 2 * ((q - d) / q ^ 2) = q - d := by field_simp
  rw [lower_band_test hq hq' hb hd, ← he, truncation_scale hq hq' hm, truncation_iff hq hq' hm]
  constructor
  · rintro (h | ⟨n, hn⟩)
    · exact Or.inl (by rw [h, mul_zero] at he; linarith)
    · right
      refine ⟨n, ?_⟩
      rw [hn, mul_comm, ← pow_add] at he
      linarith
  · rintro (rfl | ⟨n, rfl⟩)
    · exact Or.inl (by simp)
    · right
      refine ⟨n, (div_eq_iff hr.ne').mpr ?_⟩
      rw [← pow_add]
      ring


private def fundamentalBand (q : ℝ) : Set ℝ :=
  {q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q (1 / 2 - q) ∪
    (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q

private theorem fundamental_subset {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    fundamentalBand q ⊆ distanceCenter (adjoint q) := by
  have hb := (band_formula q hq hq').2.2.2.2
  intro d hd
  rcases hd with ((hd | ⟨n, rfl⟩) | hd) | hd
  · have he : d = q := hd
    exact middle_distance hq hq' he.ge (by linarith)
  · have hp : q ^ (n + 2) ≤ q ^ 2 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (sq_nonneg q) (pow_le_one₀ hq.le (by linarith))
    exact (lower_band_iff hq hq' (by linarith) (sub_le_self _ (pow_nonneg hq.le _))).mpr
      (Or.inr ⟨n, rfl⟩)
  · exact middle_distance hq hq' hd.1 hd.2
  · exact (show d ∈ distanceCenter (adjoint q) ∩ Icc (1 / 2 - q) ((1 - q) / 2) by rwa [hb]).1

private theorem mem_fundamentalBand {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hd : d ∈ distanceCenter (adjoint q)) (hbig : q ^ 2 / 2 < d) : d ∈ fundamentalBand q := by
  have hb := (band_formula q hq hq').2.2.2.2
  by_cases hqD : d ≤ q
  · have hlow := le_of_not_gt (fun hh => lower_exclusion hq hq' hbig hh hd)
    rcases (lower_band_iff hq hq' hlow hqD).mp hd with he | ⟨n, hn⟩
    · exact Or.inl (Or.inl (Or.inl he))
    · exact Or.inl (Or.inl (Or.inr ⟨n, hn.symm⟩))
  by_cases hh : d ≤ 1 / 2 - q
  · exact Or.inl (Or.inr ⟨le_of_not_ge hqD, hh⟩)
  · have hu := le_of_not_gt (fun hu => upper_exclusion hq hq' hu hd)
    exact Or.inr (hb ▸ ⟨hd, le_of_not_ge hh, hu⟩)

private theorem scale_distance {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 4)
    (hd : d ∈ distanceCenter (adjoint q)) : q ^ 2 * d ∈ distanceCenter (adjoint q) := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hu := le_of_not_gt (fun hu => upper_exclusion hq hq' hu hd)
  have he : q ^ 2 * d / q ^ 2 = d := by field_simp
  exact (small_distance_iff hq hq' (mul_nonneg hr.le hd.1)
    (by nlinarith [mul_le_mul_of_nonneg_left (show d ≤ 1 / 2 by linarith) hr.le])).mpr
      (he.symm ▸ hd)

/-- For ratios through one quarter the entire distance center is zero
    together with the scaled copies of the discrete, middle and upper bands. -/
public theorem all_distance_formula (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    distanceCenter (adjoint q) =
      {0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) ''
        ({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q (1 / 2 - q) ∪
          (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q) := by
  change distanceCenter (adjoint q) = {0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) '' fundamentalBand q
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hqr := four_sq_le hq hq'
  have hr1 : q ^ 2 < 1 := by linarith
  ext d
  constructor
  · intro hd
    have hd0 := hd.1
    rcases eq_or_lt_of_le hd0 with hd0 | hdpos
    · exact Or.inl hd0.symm
    right
    have descend (n : ℕ) (s : ℝ) (hs : s ∈ distanceCenter (adjoint q))
        (hp : (q ^ 2) ^ n < s) :
        s ∈ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) '' fundamentalBand q := by
      induction n generalizing s with
      | zero =>
        exfalso
        have h := le_of_not_gt (fun hh => upper_exclusion hq hq' hh hs)
        rw [pow_zero] at hp
        linarith
      | succ n ih =>
        by_cases hl : s ≤ q ^ 2 / 2
        · have hs' := (small_distance_iff hq hq' hs.1 hl).mp hs
          have hp' : (q ^ 2) ^ n < s / q ^ 2 :=
            (lt_div_iff₀ hr).mpr (by simpa only [pow_succ] using hp)
          obtain ⟨j, t, ht, he⟩ := mem_iUnion.mp (ih _ hs' hp')
          exact mem_iUnion.mpr ⟨j + 1, t, ht, by
            change (q ^ 2) ^ j * t = s / q ^ 2 at he
            change (q ^ 2) ^ (j + 1) * t = s
            rw [pow_succ, mul_right_comm, he]
            field_simp⟩
        · exact mem_iUnion.mpr ⟨0, s, mem_fundamentalBand hq hq' hs (lt_of_not_ge hl), by simp⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hdpos hr1
    exact descend n d hd hn
  · rintro (hd | hd)
    · have he : d = 0 := hd
      rw [he]
      exact ⟨le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hd
      clear hd
      induction j with
      | zero => simpa using fundamental_subset hq hq' ht
      | succ j ih =>
        change (q ^ 2) ^ (j + 1) * t ∈ distanceCenter (adjoint q)
        rw [pow_succ', mul_assoc]
        exact scale_distance hq hq' ih


private def survivor (q : ℝ) : Set ℝ := Icc 0 1 \ ⋃ n : ℕ, gaps q n

private theorem gap_left_succ {q x : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) (hx : x ≤ 1)
    (n : ℕ) : q * x ∈ gaps q (n + 1) ↔ x ∈ gaps q n := by
  constructor
  · rintro (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
    · exact (mul_left_cancel₀ hq.ne' he) ▸ hu
    · have hh := (gaps_bounds hq hq' _ hu).1
      nlinarith [mul_pos hq hh, mul_le_mul_of_nonneg_left hx hq.le]
  · exact fun h => Or.inl ⟨x, h, rfl⟩

private theorem gap_reflect_iff {q x : ℝ} (n : ℕ) :
    1 - x ∈ gaps q n ↔ x ∈ gaps q n :=
  ⟨fun h => by simpa using gaps_reflect q n h, gaps_reflect q n⟩

private theorem gap_right_succ {q x : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    (hx : 0 ≤ x) (n : ℕ) : 1 - q + q * x ∈ gaps q (n + 1) ↔ x ∈ gaps q n := by
  rw [show 1 - q + q * x = 1 - q * (1 - x) by ring, gap_reflect_iff,
    gap_left_succ hq hq' (by linarith), gap_reflect_iff]

private theorem gap_orders_eq {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) {n m : ℕ} {x : ℝ}
    (hn : x ∈ gaps q n) (hm : x ∈ gaps q m) : n = m := by
  have first_disjoint {k : ℕ} {z : ℝ} (h0 : z ∈ gaps q 0) (hk : z ∈ gaps q (k + 1)) :
      False := by
    change q < z ∧ z < 1 - q at h0
    rcases hk with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact (not_le_of_gt h0.1)
        (by simpa using mul_le_mul_of_nonneg_left (gaps_bounds hq hq' _ hu).2.le hq.le)
    · linarith [mul_pos hq (gaps_bounds hq hq' _ hu).1]
  induction n generalizing m x with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact (first_disjoint hn hm).elim
  | succ n ih =>
    cases m with
    | zero => exact (first_disjoint hm hn).elim
    | succ m =>
      apply congrArg Nat.succ
      rcases hn with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact ih hu ((gap_left_succ hq hq' (gaps_bounds hq hq' _ hu).2.le m).mp hm)
      · exact ih hu ((gap_right_succ hq hq' (gaps_bounds hq hq' _ hu).1.le m).mp hm)

private theorem survivor_left {q x : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    (hx : x ∈ Icc 0 1) : q * x ∈ survivor q ↔ x ∈ survivor q := by
  have hmul : q * x ≤ q := by simpa using mul_le_mul_of_nonneg_left hx.2 hq.le
  constructor
  · intro hm
    refine ⟨hx, fun he => hm.2 ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨n + 1, (gap_left_succ hq hq' hx.2 n).mpr hn⟩
  · intro hm
    refine ⟨⟨mul_nonneg hq.le hx.1, by linarith⟩, ?_⟩
    intro he
    obtain ⟨n, hn⟩ := mem_iUnion.mp he
    cases n with
    | zero => exact (not_lt_of_ge hmul) hn.1
    | succ n => exact hm.2 (mem_iUnion.mpr ⟨n, (gap_left_succ hq hq' hx.2 n).mp hn⟩)

private theorem survivor_right {q x : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    (hx : x ∈ Icc 0 1) : 1 - q + q * x ∈ survivor q ↔ x ∈ survivor q := by
  have hmul := mul_nonneg hq.le hx.1
  constructor
  · intro hm
    refine ⟨hx, fun he => hm.2 ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨n + 1, (gap_right_succ hq hq' hx.1 n).mpr hn⟩
  · intro hm
    refine ⟨⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left hx.2 hq.le]⟩, ?_⟩
    intro he
    obtain ⟨n, hn⟩ := mem_iUnion.mp he
    cases n with
    | zero => linarith [hn.2]
    | succ n => exact hm.2 (mem_iUnion.mpr ⟨n, (gap_right_succ hq hq' hx.1 n).mp hn⟩)

private def digitTerm (q : ℝ) (bits : ℕ → Bool) (n : ℕ) : ℝ :=
  if bits n then (1 - q) * q ^ n else 0

private theorem digit_nonneg {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    (bits : ℕ → Bool) (n : ℕ) : 0 ≤ digitTerm q bits n := by
  have h : 0 ≤ 1 - q := by linarith
  unfold digitTerm
  split <;> positivity

private theorem digit_le {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    (bits : ℕ → Bool) (n : ℕ) : digitTerm q bits n ≤ (1 - q) * q ^ n := by
  have h : 0 ≤ 1 - q := by linarith
  unfold digitTerm
  split
  · exact le_rfl
  · positivity

private theorem normalized_geometric_sum {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    HasSum (fun n : ℕ => (1 - q) * q ^ n) 1 := by
  convert (hasSum_geometric_of_lt_one hq.le (show q < 1 by linarith)).mul_left (1 - q) using 1
  field_simp [show 1 - q ≠ 0 by linarith]

private theorem digit_summable {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) (bits : ℕ → Bool) :
    Summable (digitTerm q bits) :=
  Summable.of_nonneg_of_le (digit_nonneg hq hq' bits) (digit_le hq hq' bits)
    (normalized_geometric_sum hq hq').summable

private theorem digit_sum_hull {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) (bits : ℕ → Bool) :
    (∑' n, digitTerm q bits n) ∈ Icc 0 1 := by
  refine ⟨tsum_nonneg (digit_nonneg hq hq' bits), ?_⟩
  rw [← (normalized_geometric_sum hq hq').tsum_eq]
  exact (digit_summable hq hq' bits).tsum_le_tsum (digit_le hq hq' bits)
    (normalized_geometric_sum hq hq').summable

private theorem digit_sum_split {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) (bits : ℕ → Bool) :
    (∑' n, digitTerm q bits n) =
      (if bits 0 then 1 - q else 0) + q * (∑' n, digitTerm q (fun k => bits (k + 1)) n) := by
  rw [(digit_summable hq hq' bits).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp [digitTerm]
  · apply tsum_congr
    intro n
    unfold digitTerm
    split
    · rw [pow_succ]
      ring
    · simp

private theorem digit_sum_survives {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) (bits : ℕ → Bool) :
    (∑' n, digitTerm q bits n) ∈ survivor q := by
  refine ⟨digit_sum_hull hq hq' bits, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  clear h
  induction n generalizing bits with
  | zero =>
    let y := ∑' n, digitTerm q (fun k => bits (k + 1)) n
    have hy : y ∈ Icc 0 1 := digit_sum_hull hq hq' _
    rw [digit_sum_split hq hq' bits] at hn
    change (if bits 0 then 1 - q else 0) + q * y ∈ Ioo q (1 - q) at hn
    split at hn
    · linarith [hn.2, mul_nonneg hq.le hy.1]
    · nlinarith [hn.1, mul_le_mul_of_nonneg_left hy.2 hq.le]
  | succ n ih =>
    let y := ∑' n, digitTerm q (fun k => bits (k + 1)) n
    have hy : y ∈ Icc 0 1 := digit_sum_hull hq hq' _
    rw [digit_sum_split hq hq' bits] at hn
    change (if bits 0 then 1 - q else 0) + q * y ∈ gaps q (n + 1) at hn
    split at hn
    · exact ih _ ((gap_right_succ hq hq' hy.1 n).mp hn)
    · rw [zero_add] at hn
      exact ih _ ((gap_left_succ hq hq' hy.2 n).mp hn)

private theorem survivor_hasSum {q x : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    (hx : x ∈ survivor q) : ∃ bits : ℕ → Bool, HasSum (digitTerm q bits) x := by
  classical
  let head (z : ℝ) : ℝ := if z ≤ q then 0 else 1 - q
  let next (z : ℝ) : ℝ := (z - head z) / q
  let tail (n : ℕ) : ℝ := (next^[n]) x
  have step {z : ℝ} (hz : z ∈ survivor q) : next z ∈ survivor q := by
    have he : head z + q * next z = z := by
      dsimp [next]
      field_simp
      ring
    by_cases hl : z ≤ q
    · rw [show head z = 0 by simp [head, hl], zero_add] at he
      have hI : next z ∈ Icc 0 1 := ⟨by
        dsimp [next]; rw [show head z = 0 by simp [head, hl], sub_zero]
        exact div_nonneg hz.1.1 hq.le, (div_le_iff₀ hq).mpr (by
          rw [show z - head z = z by simp [head, hl], one_mul]
          exact hl)⟩
      exact (survivor_left hq hq' hI).mp (he.symm ▸ hz)
    · have hr : 1 - q ≤ z := by
        by_contra hn
        exact hz.2 (mem_iUnion.mpr ⟨0, lt_of_not_ge hl, lt_of_not_ge hn⟩)
      have hI : next z ∈ Icc 0 1 := by
        dsimp [next, head]
        rw [ite_eq_right hl]
        exact ⟨div_nonneg (sub_nonneg.mpr hr) hq.le,
          (div_le_iff₀ hq).mpr (by linarith [hz.1.2])⟩
      rw [show head z = 1 - q by simp [head, hl]] at he
      exact (survivor_right hq hq' hI).mp (he.symm ▸ hz)
  have htail (n : ℕ) : tail n ∈ survivor q := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      change (next^[n + 1]) x ∈ survivor q
      rw [Function.iterate_succ_apply']
      exact step ih
  let bits (n : ℕ) : Bool := decide (q < tail n)
  have hdigit (n : ℕ) : digitTerm q bits n = q ^ n * head (tail n) := by
    by_cases hn : tail n ≤ q
    · simp [digitTerm, bits, head, hn, not_lt_of_ge hn]
    · simp [digitTerm, bits, head, hn, lt_of_not_ge hn, mul_comm]
  have hpartial (n : ℕ) :
      (∑ i ∈ Finset.range n, digitTerm q bits i) = x - q ^ n * tail n := by
    induction n with
    | zero => change (0 : ℝ) = x - q ^ 0 * x; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hdigit, pow_succ]
      have he : tail (n + 1) = (tail n - head (tail n)) / q := by
        exact Function.iterate_succ_apply' _ _ _
      rw [he]
      field_simp
      ring
  refine ⟨bits, (hasSum_iff_tendsto_nat_of_nonneg (digit_nonneg hq hq' bits) x).mpr ?_⟩
  have ht : Filter.Tendsto (fun n : ℕ => q ^ n * tail n) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => mul_nonneg (pow_nonneg hq.le _) (htail n).1.1)
      (fun n => by simpa using mul_le_mul_of_nonneg_left (htail n).1.2 (pow_nonneg hq.le n))
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le (by linarith))
  simpa only [hpartial, sub_zero] using tendsto_const_nhds.sub ht

/-- The achievement set of the terms q¹, q², q³, …, indexed by n + 1. -/
public def geometricAchievement (q : ℝ) : Set ℝ :=
  {x | ∃ bits : ℕ → Bool, HasSum (fun n => if bits n then q ^ (n + 1) else 0) x}

/-- Open gaps in the literal hull [0,q/(1-q)], indexed by order minus one. -/
public def literalGaps (q : ℝ) : ℕ → Set ℝ
  | 0 => Ioo (q * (q / (1 - q))) q
  | n + 1 => (fun x => q * x) '' literalGaps q n ∪ (fun x => q + q * x) '' literalGaps q n

/-- The actual geometric achievement set with its odd-order open gaps filled. -/
public def literalAdjoint (q : ℝ) : Set ℝ :=
  geometricAchievement q ∪ ⋃ n : ℕ, literalGaps q (2 * n)

private theorem literal_achievement_image {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    geometricAchievement q = (fun x => (q / (1 - q)) * x) '' survivor q := by
  let T := q / (1 - q)
  have ht : 0 < T := div_pos hq (by linarith)
  have hT : T * (1 - q) = q := by
    dsimp [T]
    field_simp [show 1 - q ≠ 0 by linarith]
  have hterm (bits : ℕ → Bool) (n : ℕ) :
      T * digitTerm q bits n = if bits n then q ^ (n + 1) else 0 := by
    unfold digitTerm
    split
    · rw [← mul_assoc, hT, pow_succ']
    · simp
  ext x
  constructor
  · rintro ⟨bits, hb⟩
    let s := ∑' n, digitTerm q bits n
    have hs := ((digit_summable hq hq' bits).hasSum).mul_left T
    simp only [hterm] at hs
    exact ⟨s, digit_sum_survives hq hq' bits, hs.unique hb⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨bits, hb⟩ := survivor_hasSum hq hq' hy
    exact ⟨bits, by simpa only [hterm] using hb.mul_left T⟩

private theorem literal_gaps_image {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) (n : ℕ) :
    literalGaps q n = (fun x => (q / (1 - q)) * x) '' gaps q n := by
  let T := q / (1 - q)
  have ht : 0 < T := div_pos hq (by linarith)
  have hT : T * (1 - q) = q := by
    dsimp [T]
    field_simp [show 1 - q ≠ 0 by linarith]
  change literalGaps q n = (fun x => T * x) '' gaps q n
  induction n with
  | zero =>
    change Ioo (q * T) q = (fun x => T * x) '' Ioo q (1 - q)
    ext x
    constructor
    · intro hx
      refine ⟨x / T, ⟨(lt_div_iff₀ ht).mpr (by simpa only [mul_comm] using hx.1),
        (div_lt_iff₀ ht).mpr (by simpa only [mul_comm (1 - q) T, hT] using hx.2)⟩, ?_⟩
      field_simp
    · rintro ⟨y, hy, rfl⟩
      constructor
      · simpa only [mul_comm] using mul_lt_mul_of_pos_left hy.1 ht
      · rw [← hT]
        exact mul_lt_mul_of_pos_left hy.2 ht
  | succ n ih =>
    simp only [literalGaps, gaps, ih, image_union, image_image]
    congr 1
    · congr 1
      funext x
      ring
    · congr 1
      funext x
      change q + q * (T * x) = T * (1 - q + q * x)
      rw [mul_add, hT]
      ring

private theorem adjoint_survivor_union {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    adjoint q = survivor q ∪ oddGaps q := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ ⋃ n : ℕ, gaps q n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp h
      have he : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
      rcases he with he | he
      · exact Or.inr (mem_iUnion.mpr ⟨n / 2, he ▸ hn⟩)
      · exact (hx.2 (mem_iUnion.mpr ⟨n / 2, he ▸ hn⟩)).elim
    · exact Or.inl ⟨hx.1, h⟩
  · rintro (hx | hx)
    · refine ⟨hx.1, fun he => hx.2 ?_⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp he
      exact mem_iUnion.mpr ⟨2 * n + 1, hn⟩
    · refine ⟨Ioo_subset_Icc_self (odd_bounds hq hq' hx), ?_⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      intro he
      obtain ⟨m, hm⟩ := mem_iUnion.mp he
      have h := gap_orders_eq hq hq' hn hm
      omega

private theorem literal_adjoint_image {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    literalAdjoint q = (fun x => (q / (1 - q)) * x) '' adjoint q := by
  simp only [literalAdjoint, literal_achievement_image hq hq', literal_gaps_image hq hq',
    adjoint_survivor_union hq hq', image_union, oddGaps, image_iUnion]

private theorem distance_center_image {A : Set ℝ} {a : ℝ} (ha : 0 < a) :
    distanceCenter ((fun x => a * x) '' A) = (fun d => a * d) '' distanceCenter A := by
  ext d
  constructor
  · intro hd
    refine ⟨d / a, ⟨div_nonneg hd.1 ha.le, ?_⟩, by field_simp⟩
    intro x hx
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hd.2 _ ⟨x, hx, rfl⟩
    refine ⟨y, hy, (eq_div_iff ha.ne').mpr ?_⟩
    rwa [← mul_sub, abs_mul, abs_of_pos ha, mul_comm] at he
  · rintro ⟨t, ht, rfl⟩
    refine ⟨mul_nonneg ha.le ht.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := ht.2 x hx
    exact ⟨a * y, ⟨y, hy, rfl⟩, by rw [← mul_sub, abs_mul, abs_of_pos ha, he]⟩

/-- The exact small-ratio formula in the hull of the one-based geometric series. -/
public theorem literal_all_distance_formula (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 4) :
    distanceCenter (literalAdjoint q) =
      (fun d => (q / (1 - q)) * d) ''
        ({0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) ''
          ({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q (1 / 2 - q) ∪
            (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q)) := by
  rw [literal_adjoint_image hq (by linarith), distance_center_image (div_pos hq (by linarith)),
    all_distance_formula q hq hq']


end D5.S3.Topology.Measures.AdjointCantorvalDistance
