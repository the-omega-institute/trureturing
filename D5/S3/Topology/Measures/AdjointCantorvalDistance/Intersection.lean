/- GID: D5/S3/Topology/Measures/AdjointCantorvalDistance/Intersection
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AdjointCantorvalDistance/Intersection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent side and central distance tests through ratio one third. -/

module

public import D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
import all D5.S3.Topology.Measures.AdjointCantorvalDistance
import Mathlib.Tactic

/-! Independent side and central distance tests, including overlapping bands. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection

open D5.S3.Topology.Measures.AdjointCantorvalDistance
open D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification

private theorem three_sq_le {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    3 * q ^ 2 ≤ q := by
  nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - 3 * q by linarith)]

-- The gap-order identities hold on the full geometric range. The bounds on
-- side copies below use only 3*q² ≤ q, including equality at one third.
private theorem even_mul_iff_third {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hx : x ≤ 1) : q * x ∈ evenGaps q ↔ x ∈ oddGaps q := by
  constructor
  · intro he
    rcases even_mem.mp he with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · rwa [show x = u from (mul_left_cancel₀ hq.ne' he).symm]
    · have hu0 := (odd_bounds hq (by linarith) hu).1
      nlinarith [mul_pos hq hu0, mul_le_mul_of_nonneg_left hx hq.le]
  · exact fun h => even_mem.mpr (Or.inl ⟨x, h, rfl⟩)

private theorem odd_mul_iff_third {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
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

private theorem left_reflect_third {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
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
        h2 ▸ even_mul_iff_third hq hq' (by linarith [hy.1])
      _ ↔ x / q ∈ oddGaps q := h3
      _ ↔ x ∈ evenGaps q := (h1 ▸ even_mul_iff_third hq hq' hy.2).symm
  rw [he]
  exact ⟨fun h => ⟨h5, h.2⟩, fun h => ⟨h4, h.2⟩⟩

private theorem left_copy_third {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hx : x ∈ Icc 0 1) : q ^ 2 * x ∈ adjoint q ↔ x ∈ adjoint q := by
  have hm : q * x ∈ Icc 0 1 :=
    ⟨mul_nonneg hq.le hx.1, by nlinarith [mul_le_mul_of_nonneg_left hx.2 hq.le]⟩
  have hsq : q ^ 2 * x ∈ Icc 0 1 :=
    ⟨mul_nonneg (sq_nonneg _) hx.1, by
      nlinarith [mul_le_mul_of_nonneg_left hx.2 (sq_nonneg q), three_sq_le hq hq']⟩
  change (q ^ 2 * x ∈ Icc 0 1 ∧ q ^ 2 * x ∉ evenGaps q) ↔
    (x ∈ Icc 0 1 ∧ x ∉ evenGaps q)
  have he : q ^ 2 * x ∈ evenGaps q ↔ x ∈ evenGaps q := by
    rw [show q ^ 2 * x = q * (q * x) by ring, even_mul_iff_third hq hq' hm.2,
      odd_mul_iff_third hq hq' hx.2]
  rw [he]
  exact ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨hsq, h.2⟩⟩

private theorem adjoint_zero_third {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    (0 : ℝ) ∈ adjoint q := by
  refine ⟨by simp, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  exact (lt_irrefl (0 : ℝ)) (gaps_bounds hq (by linarith) _ hn).1

private theorem left_small_rep_third {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hx : x ∈ adjoint q) (hx' : x ≤ q ^ 2) : ∃ u ∈ adjoint q, q ^ 2 * u = x := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have h : x / q ^ 2 ∈ Icc 0 1 :=
    ⟨div_nonneg hx.1.1 hr.le, (div_le_iff₀ hr).mpr (by simpa using hx')⟩
  have he : q ^ 2 * (x / q ^ 2) = x := by field_simp
  exact ⟨_, (left_copy_third hq hq' h).mp (he.symm ▸ hx), he⟩

private theorem left_distance_third {q d x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (h : d ∈ distanceCenter (adjoint q)) (hx : x ∈ adjoint q) (hx' : x ≤ q) :
    ∃ y ∈ adjoint q, y ≤ q ∧ |x - y| = q ^ 2 * d := by
  have side {z : ℝ} (hz : z ∈ adjoint q) (hz' : z ≤ q ^ 2) :
      ∃ y ∈ adjoint q, y ≤ q ^ 2 ∧ |z - y| = q ^ 2 * d := by
    obtain ⟨u, hu, rfl⟩ := left_small_rep_third hq hq' hz hz'
    obtain ⟨v, hv, he⟩ := h.2 u hu
    refine ⟨q ^ 2 * v, (left_copy_third hq hq' hv.1).mpr hv, ?_, ?_⟩
    · simpa using mul_le_mul_of_nonneg_left hv.1.2 (sq_nonneg q)
    · rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg q), he]
  have hqr := three_sq_le hq hq'
  by_cases hs : x ≤ q ^ 2
  · obtain ⟨y, hy, hy', he⟩ := side hx hs
    exact ⟨y, hy, by linarith, he⟩
  · have hb : q - q ^ 2 ≤ x := by
      by_contra hn
      exact first_gap hq ⟨lt_of_not_ge hs, lt_of_not_ge hn⟩ hx
    obtain ⟨y, hy, hy', he⟩ :=
      side ((left_reflect_third hq hq' ⟨hx.1.1, hx'⟩).mpr hx) (by linarith)
    refine ⟨q - y, (left_reflect_third hq hq' ⟨hy.1.1, by linarith⟩).mpr hy,
      by linarith [hy.1.1], ?_⟩
    rwa [show x - (q - y) = -((q - x) - y) by ring, abs_neg]

private theorem small_distance_iff_third {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd : 0 ≤ d) (hd' : d ≤ q ^ 2 / 2) :
    d ∈ distanceCenter (adjoint q) ↔ d / q ^ 2 ∈ distanceCenter (adjoint q) := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hqr := three_sq_le hq hq'
  have he : q ^ 2 * (d / q ^ 2) = d := by field_simp
  constructor
  · intro h
    refine ⟨div_nonneg hd hr.le, fun u hu => ?_⟩
    obtain ⟨y, hy, hy'⟩ := h.2 (q ^ 2 * u) ((left_copy_third hq hq' hu.1).mpr hu)
    have hupper : y ≤ 3 * q ^ 2 / 2 := by
      have h1 := (abs_le.mp hy'.le).1
      nlinarith [mul_le_mul_of_nonneg_left hu.1.2 hr.le]
    have hy0 : y ≤ q ^ 2 := by
      by_contra hn
      exact first_gap hq ⟨lt_of_not_ge hn, by linarith⟩ hy
    obtain ⟨v, hv, rfl⟩ := left_small_rep_third hq hq' hy hy0
    refine ⟨v, hv, (eq_div_iff hr.ne').mpr ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hr, mul_comm] at hy'
    exact hy'
  · intro h
    refine ⟨hd, fun x hx => ?_⟩
    have side {z : ℝ} (hz : z ∈ adjoint q) (hz' : z ≤ q) :
        ∃ y ∈ adjoint q, |z - y| = d := by
      obtain ⟨y, hy, _, hy'⟩ := left_distance_third hq hq' h hz hz'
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

private theorem lower_exclusion_third {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd : q ^ 2 / 2 < d) (hd' : d < q - q ^ 2) : d ∉ distanceCenter (adjoint q) := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hqr := three_sq_le hq hq'
  rw [distance_mem (by linarith)]
  intro h
  by_cases hd'' : d ≤ q ^ 2
  · have hx : q ^ 2 / 2 ∈ adjoint q := by
      rw [show q ^ 2 / 2 = q ^ 2 * (1 / 2) by ring]
      exact (left_copy_third hq hq' (by norm_num)).mpr
        (middle_mem hq (by linarith) ⟨by linarith, by linarith⟩)
    rcases h _ hx with hl | hh
    · linarith [hl.1.1]
    · exact first_gap hq ⟨by linarith, by linarith⟩ hh
  · rcases h 0 (adjoint_zero_third hq hq') with hl | hh
    · linarith [hl.1.1]
    · exact first_gap hq ⟨by linarith, by linarith⟩ hh

private theorem truncation_scale_third {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hm : m ∈ Icc 0 1) :
    symmetricTruncation q (q ^ 2 * m) ↔ symmetricTruncation q m := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hull {x : ℝ} (hx : x ∈ adjoint q) (hxm : x ≤ m) : m - x ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr hxm, by linarith [hm.2, hx.1.1]⟩
  constructor
  · intro h x hx hxm
    have hmem := h _ ((left_copy_third hq hq' hx.1).mpr hx) (mul_le_mul_of_nonneg_left hxm hr.le)
    rw [← mul_sub] at hmem
    exact (left_copy_third hq hq' (hull hx hxm)).mp hmem
  · intro h x hx hxm
    obtain ⟨u, hu, rfl⟩ := left_small_rep_third hq hq' hx
      (hxm.trans (by simpa using mul_le_mul_of_nonneg_left hm.2 hr.le))
    have hum : u ≤ m := (mul_le_mul_iff_right₀ hr).mp hxm
    rw [← mul_sub]
    exact (left_copy_third hq hq' (hull hu hum)).mpr (h u hu hum)

private theorem first_gap_endpoints_third {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    q ^ 2 ∈ adjoint q ∧ q - q ^ 2 ∈ adjoint q := by
  have hqr := three_sq_le hq hq'
  have hr : q ^ 2 ∈ adjoint q := by
    simpa using (left_copy_third hq hq' (x := 1) (by simp)).mpr
      (by simpa using adjoint_reflect.mpr (adjoint_zero_third hq hq'))
  exact ⟨hr, (left_reflect_third hq hq' ⟨sq_nonneg q, by linarith [sq_nonneg q]⟩).mpr hr⟩

private theorem large_gap_third {q l u : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hl : l ∈ adjoint q) (hu : u ∈ adjoint q) (hlen : q ^ 2 ≤ u - l)
    (hgap : ∀ z ∈ Ioo l u, z ∉ adjoint q) :
    (l = q ^ 2 ∧ u = q - q ^ 2) ∨ (l = 1 - (q - q ^ 2) ∧ u = 1 - q ^ 2) := by
  have hqr := three_sq_le hq hq'
  have hr : 0 < q ^ 2 := pow_pos hq _
  obtain ⟨hrm, hbm⟩ := first_gap_endpoints_third hq hq'
  have left {a b : ℝ} (ha : a ∈ adjoint q) (hb : b ∈ adjoint q) (hw : q ^ 2 ≤ b - a)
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
    · have hh := bracket (adjoint_zero_third hq hq') hrm (hx.1.trans_le' ha.1.1) hs
      exfalso
      have ha0 := ha.1.1
      have he₁ : a = 0 := by linarith [hh.1, hh.2]
      have he₂ : b = q ^ 2 := by linarith [hh.1, hh.2]
      have hmid : q ^ 2 / 2 ∈ adjoint q := by
        rw [show q ^ 2 / 2 = q ^ 2 * (1 / 2) by ring]
        exact (left_copy_third hq hq' (by norm_num)).mpr
          (middle_mem hq (by linarith) ⟨by linarith, by linarith⟩)
      exact hg _ ⟨by rw [he₁]; positivity, by rw [he₂]; linarith⟩ hmid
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
      have haq : q - q ^ 2 ≤ a := hh.1
      have hbq : b ≤ q := hh.2
      have he₁ : a = q - q ^ 2 := by linarith
      have he₂ : b = q := by linarith
      have hmid : q - q ^ 2 / 2 ∈ adjoint q := by
        apply (left_reflect_third hq hq' ⟨by positivity, by linarith⟩).mpr
        rw [show q ^ 2 / 2 = q ^ 2 * (1 / 2) by ring]
        exact (left_copy_third hq hq' (by norm_num)).mpr
          (middle_mem hq (by linarith) ⟨by linarith, by linarith⟩)
      exact hg _ ⟨by rw [he₁]; linarith, by rw [he₂]; linarith⟩ hmid
  by_cases hm : (l + u) / 2 ≤ 1 / 2
  · exact Or.inl (left hl hu hlen hgap hm)
  · have h := left (adjoint_reflect.mpr hu) (adjoint_reflect.mpr hl)
      (by linarith) (fun z hz hz' => hgap (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
        (adjoint_reflect.mpr hz')) (by linarith)
    exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem truncation_above_side_third {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hm : q ^ 2 < m) (hs : symmetricTruncation q m) : m = q ∨ m = 1 := by
  have hqr := three_sq_le hq hq'
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hma : m ∈ adjoint q := by
    simpa using hs 0 (adjoint_zero_third hq hq') (by linarith)
  have hb : q - q ^ 2 ≤ m := by
    by_contra hn
    exact first_gap hq ⟨hm, lt_of_not_ge hn⟩ hma
  obtain ⟨hrm, hbm⟩ := first_gap_endpoints_third hq hq'
  have hg : ∀ z ∈ Ioo (m - (q - q ^ 2)) (m - q ^ 2), z ∉ adjoint q := by
    intro z hz hz'
    exact first_gap hq ⟨by linarith [hz.2], by linarith [hz.1]⟩
      (hs z hz' (by linarith [hz.2]))
  rcases large_gap_third hq hq' (hs _ hbm hb) (hs _ hrm hm.le) (by linarith) hg with h | h
  · exact Or.inl (by linarith [h.1])
  · exact Or.inr (by linarith [h.1])

private theorem truncation_iff_third {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hm : m ∈ Icc 0 1) : symmetricTruncation q m ↔ m = 0 ∨ ∃ n : ℕ, m = q ^ n := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hqr := three_sq_le hq hq'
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
        · rcases truncation_above_side_third hq hq' hts hst with he | he
          · exact ⟨1, by simpa using he⟩
          · exact ⟨0, by simpa using he⟩
        · have hT : t / q ^ 2 ∈ Icc 0 1 :=
            ⟨div_nonneg ht.1 hr.le, (div_le_iff₀ hr).mpr (by simpa using le_of_not_gt hts)⟩
          have he : q ^ 2 * (t / q ^ 2) = t := by field_simp
          have hnext : symmetricTruncation q (t / q ^ 2) :=
            (truncation_scale_third hq hq' hT).mp (he.symm ▸ hst)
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
          exact fun x hx hx' => (left_reflect_third hq hq' ⟨hx.1.1, hx'⟩).mpr hx
        · rw [show q ^ (n + 1 + 1) = q ^ 2 * q ^ n by rw [← pow_add]; congr 1; omega]
          exact (truncation_scale_third hq hq'
            ⟨pow_nonneg hq.le _, pow_le_one₀ hq.le hq1⟩).mpr (ih n (by omega))

/-- A distance passes the side test when each point in the left side has a
    partner. Global reflection makes this equivalent to testing both sides. -/
private def sidePredicate (q d : ℝ) : Prop :=
  ∀ x ∈ adjoint q, x ≤ q → x - d ∈ adjoint q ∨ x + d ∈ adjoint q

/-- The interval test is independent of the side test, even when their
    distance bands overlap. -/
private def centralPredicate (q d : ℝ) : Prop :=
  ∀ x ∈ Icc q (1 - q), x - d ∈ adjoint q ∨ x + d ∈ adjoint q

private theorem center_iff_tests {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd : 0 ≤ d) : d ∈ distanceCenter (adjoint q) ↔
      sidePredicate q d ∧ centralPredicate q d := by
  rw [distance_mem hd]
  constructor
  · intro h
    exact ⟨fun x hx _ => h x hx, fun x hx => h x (middle_mem hq (by linarith) hx)⟩
  · rintro ⟨hs, hc⟩ x hx
    by_cases hl : x ≤ q
    · exact hs x hx hl
    by_cases hr : 1 - q ≤ x
    · rcases hs (1 - x) (adjoint_reflect.mpr hx) (by linarith) with hm | hp
      · exact Or.inr (adjoint_reflect.mp (by convert hm using 1; ring))
      · exact Or.inl (adjoint_reflect.mp (by convert hp using 1; ring))
    · exact hc x ⟨by linarith, by linarith⟩

private theorem lower_band_test_third {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hb : q - q ^ 2 ≤ d) (hd : d ≤ q) :
    sidePredicate q d ↔ symmetricTruncation q (q - d) := by
  have hqr := three_sq_le hq hq'
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hd0 : 0 ≤ d := by linarith
  constructor
  · intro h x hx hxm
    have hI : q - d - x ∈ Icc 0 q := ⟨by linarith, by linarith [hx.1.1]⟩
    rcases h x hx (by linarith) with hl | hu
    · linarith [hl.1.1]
    · apply (left_reflect_third hq hq' hI).mp
      convert hu using 1
      ring
  · intro h x hx hxq
    apply Or.inr
    by_cases hxm : x ≤ q - d
    · have hI : q - d - x ∈ Icc 0 q := ⟨by linarith, by linarith [hx.1.1]⟩
      convert (left_reflect_third hq hq' hI).mpr (h x hx hxm) using 1
      ring
    · exact middle_mem hq (by linarith) ⟨by linarith, by linarith⟩

private theorem lower_band_iff_third {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hb : q - q ^ 2 ≤ d) (hd : d ≤ q) :
    sidePredicate q d ↔ d = q ∨ ∃ n : ℕ, d = q - q ^ (n + 2) := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hm : (q - d) / q ^ 2 ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hd) hr.le, (div_le_iff₀ hr).mpr (by linarith)⟩
  have he : q ^ 2 * ((q - d) / q ^ 2) = q - d := by field_simp
  rw [lower_band_test_third hq hq' hb hd, ← he, truncation_scale_third hq hq' hm,
    truncation_iff_third hq hq' hm]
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

private theorem odd_small_third {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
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

private theorem sums_bounds_third {q s : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hs : s ∈ oddGapSums q) : s ∈ Ioo (0 : ℝ) 2 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hs
  have hu' := odd_bounds hq (by linarith) hu
  have hv' := odd_bounds hq (by linarith) hv
  exact ⟨by linarith [hu'.1, hv'.1], by linarith [hu'.2, hv'.2]⟩

private theorem sums_small_third {q s : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hs : s ≤ q) :
    s ∈ oddGapSums q ↔
      (∃ t ∈ oddGapSums q, q ^ 2 * t = s) ∨
      (∃ t ∈ oddGapSums q, q - q ^ 2 + q ^ 2 * t = s) := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hx' := odd_bounds hq (by linarith) hx
    have hy' := odd_bounds hq (by linarith) hy
    rcases odd_small_third hq hq' hx (by linarith [hy'.1]) with ⟨u, hu, he⟩ | ⟨u, hu, he⟩ <;>
      rcases odd_small_third hq hq' hy (by linarith [hx'.1]) with ⟨v, hv, hf⟩ | ⟨v, hv, hf⟩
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

private theorem small_odd_point_third {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) (ε : ℝ)
    (hε : 0 < ε) : ∃ u ∈ oddGaps q, u < ε := by
  have H (n : ℕ) : (q ^ 2) ^ n / 2 ∈ oddGaps q := by
    induction n with
    | zero => exact odd_mem.mpr (Or.inl ⟨by simp; linarith, by simp; linarith⟩)
    | succ n =>
      exact odd_mem.mpr (Or.inr (Or.inl ⟨_, ‹(q ^ 2) ^ n / 2 ∈ oddGaps q›, by rw [pow_succ]; ring⟩))
  have hlt : q ^ 2 < 1 := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - q by linarith)]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * ε by linarith) hlt
  exact ⟨_, H n, by linarith⟩

private theorem sums_large_third {q s : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hs : q < s) (hs' : s ≤ 1) : s ∈ oddGapSums q := by
  by_cases h : s ≤ 1 - q
  · obtain ⟨u, hu, hu'⟩ := small_odd_point_third hq hq' (s - q) (by linarith)
    have hb := odd_bounds hq (by linarith) hu
    exact ⟨u, hu, s - u, odd_mem.mpr (Or.inl ⟨by linarith, by linarith [hb.1]⟩), by ring⟩
  · have hm : s / 2 ∈ oddGaps q :=
      odd_mem.mpr (Or.inl ⟨by linarith, by linarith⟩)
    exact ⟨s / 2, hm, s / 2, hm, by ring⟩

private theorem missing_zero_third {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    0 ∈ missingSums q := by
  refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
  intro hs
  exact (lt_irrefl (0 : ℝ)) (sums_bounds_third hq hq' hs).1

private theorem missing_subset_third {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    missingSums q ⊆ Icc 0 q := by
  intro x hx
  exact ⟨hx.1.1, le_of_not_gt fun h => hx.2 (sums_large_third hq hq' h hx.1.2)⟩

private theorem missing_step_third {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    missingSums q = compactStep q (missingSums q) := by
  have hr : 0 < q ^ 2 := pow_pos hq 2
  have hsep : 2 * q ^ 2 ≤ q - q ^ 2 := by
    nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - 3*q by linarith)]
  ext x
  constructor
  · intro hx
    have hb := missing_subset_third hq hq' hx
    by_cases hsmall : x ≤ 2 * q ^ 2
    · let t := x / q ^ 2
      have he : q ^ 2 * t = x := by dsimp [t]; field_simp
      have ht0 : 0 ≤ t := div_nonneg hb.1 hr.le
      have ht2 : t ≤ 2 := (div_le_iff₀ hr).mpr (by linarith)
      have hn : t ∉ oddGapSums q := fun h =>
        hx.2 ((sums_small_third hq hq' hb.2).mpr (Or.inl ⟨t, h, he⟩))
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
          hx.2 ((sums_small_third hq hq' hb.2).mpr (Or.inr ⟨t, h, he⟩))
        exact Or.inr ⟨t, ⟨⟨ht0, ht1⟩, hn⟩, he⟩
  · intro hx
    have hleft (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hn : t ∉ oddGapSums q) :
        q ^ 2 * t ∈ missingSums q := by
      have hmul0 := mul_nonneg hr.le ht0
      have hmul2 := mul_le_mul_of_nonneg_left ht2 hr.le
      have hb : q ^ 2 * t ≤ q := by linarith
      refine ⟨⟨hmul0, by linarith⟩, ?_⟩
      intro hs
      rcases (sums_small_third hq hq' hb).mp hs with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
      · exact hn (by rwa [mul_left_cancel₀ hr.ne' he] at hz)
      · have hp := mul_pos hr (sums_bounds_third hq hq' hz).1
        linarith
    rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ht) | ⟨t, ht, rfl⟩
    · exact hleft t ht.1.1 (by linarith [ht.1.2]) ht.2
    · convert hleft (2 - t) (by linarith [ht.1.2]) (by linarith [ht.1.1])
        (fun h => ht.2 ((sums_reflect q t).mpr h)) using 1
      ring
    · have hb : x ≤ q := by linarith [ht.2]
      refine ⟨⟨by linarith [ht.1], by linarith⟩, ?_⟩
      intro hs
      rcases (sums_small_third hq hq' hb).mp hs with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
      · have hp := mul_lt_mul_of_pos_left (sums_bounds_third hq hq' hz).2 hr
        linarith [ht.1]
      · have hp := mul_pos hr (sums_bounds_third hq hq' hz).1
        linarith [ht.2]
    · have hp := mul_nonneg hr.le ht.1.1
      have hp' := mul_le_mul_of_nonneg_left ht.1.2 hr.le
      have hb : q - q ^ 2 + q ^ 2 * t ≤ q := by linarith
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      intro hs
      rcases (sums_small_third hq hq' hb).mp hs with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
      · have hp'' := mul_lt_mul_of_pos_left (sums_bounds_third hq hq' hz).2 hr
        linarith
      · have he' : z = t := mul_left_cancel₀ hr.ne' (by linarith)
        exact ht.2 (he' ▸ hz)

private theorem fixed_subset_third {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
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

private theorem fixed_unique_third {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    {L : Set ℝ} (hL : L ⊆ Icc 0 1) (hLc : IsCompact L)
    (hLn : L.Nonempty) (hLf : L = compactStep q L) : L = missingSums q := by
  have hK : missingSums q ⊆ Icc 0 1 := fun _ hx => hx.1
  have hc := missing_compact hq
  have hn : (missingSums q).Nonempty := ⟨0, missing_zero_third hq hq'⟩
  exact Subset.antisymm
    (fixed_subset_third hq hq' hL hK hc.isClosed hn hLf (missing_step_third hq hq'))
    (fixed_subset_third hq hq' hK hL hLc.isClosed hLn (missing_step_third hq hq') hLf)

/-- The same compact gap-sum recursion holds through one third, including
    the endpoint where its connecting interval is a singleton. -/
public theorem compact_missing_sums (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    IsCompact (missingSums q) ∧ (missingSums q).Nonempty ∧
    missingSums q = compactStep q (missingSums q) ∧
    ∀ L : Set ℝ, L ⊆ Icc 0 1 → IsCompact L → L.Nonempty →
      L = compactStep q L → L = missingSums q :=
  ⟨missing_compact hq, ⟨0, missing_zero_third hq hq'⟩, missing_step_third hq hq',
    fun _ hL hc hn hf => fixed_unique_third hq hq' hL hc hn hf⟩

private theorem central_small {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd : 0 ≤ d) (hdh : d ≤ 1 / 2 - q) : centralPredicate q d := by
  intro x hx
  by_cases hm : x ≤ 1 / 2
  · exact Or.inr (middle_mem hq (by linarith) ⟨by linarith [hx.1], by linarith⟩)
  · exact Or.inl (middle_mem hq (by linarith) ⟨by linarith, by linarith [hx.2]⟩)

private theorem central_upper_iff {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd₁ : 1 / 2 - q ≤ d) (hd₂ : d ≤ (1 - q) / 2) :
    centralPredicate q d ↔ 2 * (d - (1 / 2 - q)) / q ∉ oddGapSums q := by
  have hqhalf : q < 1 / 2 := by linarith
  have hd : 0 ≤ d := by linarith
  constructor
  · intro h hsum
    obtain ⟨u, hu, v, hv, he⟩ := hsum
    have hu' := odd_bounds hq hqhalf hu
    have hv' := odd_bounds hq hqhalf hv
    have he' := (eq_div_iff hq.ne').mp he
    let x := q + d - q * u
    have hxu : x - d = q * (1 - u) := by dsimp [x]; ring
    have hxv : x + d = 1 - q + q * v := by dsimp [x]; nlinarith
    have hx : x ∈ Icc q (1 - q) := ⟨by
      have hp := mul_pos hq hv'.1
      linarith, by
      dsimp [x]; nlinarith [mul_pos hq hu'.1]⟩
    rcases h x hx with hl | hr
    · exact hl.2 (even_mem.mpr (Or.inl ⟨1 - u, odd_reflect hu, hxu.symm⟩))
    · exact hr.2 (even_mem.mpr (Or.inr ⟨v, hv, hxv.symm⟩))
  · intro h x hx
    have hx0 := hx.1
    have hx1 := hx.2
    by_cases houtL : x - d < 0
    · exact Or.inr (middle_mem hq hqhalf ⟨by linarith, by linarith⟩)
    by_cases houtR : 1 < x + d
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

private theorem upper_exclusion_third {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd : (1 - q) / 2 < d) : d ∉ distanceCenter (adjoint q) := by
  have hqhalf : q < 1 / 2 := by linarith
  have hqr := three_sq_le hq hq'
  have hr : 0 < q ^ 2 := pow_pos hq _
  rw [distance_mem (by linarith)]
  intro H
  by_cases hd' : d ≤ 1 / 2
  · by_cases hs : q ^ 2 < 1 - 2 * d
    · have hz := sums_large_third hq hq' (s := (1 - 2 * d) / q)
        ((lt_div_iff₀ hq).mpr (by nlinarith)) ((div_le_iff₀ hq).mpr (by linarith))
      obtain ⟨u, hu, v, hv, he⟩ := hz
      have he' := (eq_div_iff hq.ne').mp he
      have hu0 := mul_pos hq (odd_bounds hq hqhalf hu).1
      have hv0 := mul_pos hq (odd_bounds hq hqhalf hv).1
      let x := d + q * u
      have hx : x ∈ adjoint q := middle_mem hq hqhalf ⟨by dsimp [x]; linarith,
        by dsimp [x]; nlinarith⟩
      rcases H x hx with hl | hh
      · exact hl.2 (even_mem.mpr (Or.inl ⟨u, hu, by dsimp [x]; ring⟩))
      · exact hh.2 (even_mem.mpr (Or.inr ⟨1 - v, odd_reflect hv, by dsimp [x]; nlinarith⟩))
    · have hb : q ^ 2 < q - q ^ 2 := by linarith
      have hh : q ^ 2 < 1 / 2 - q := by linarith
      obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hb hh)
      have htB := ht'.trans_le (min_le_left _ _)
      have htH := ht'.trans_le (min_le_right _ _)
      let x := 1 - d - t
      have hx : x ∈ adjoint q := middle_mem hq hqhalf ⟨by dsimp [x]; linarith,
        by dsimp [x]; linarith⟩
      rcases H x hx with hl | hh
      · have h := hl.1.1
        dsimp [x] at h
        linarith
      · have htmem := adjoint_reflect.mp (show 1 - t ∈ adjoint q by
          convert hh using 1; dsimp [x]; ring)
        exact first_gap hq ⟨ht, htB⟩ htmem
  · have hx : (1 / 2 : ℝ) ∈ adjoint q := middle_mem hq hqhalf ⟨by linarith, by linarith⟩
    rcases H _ hx with hl | hh
    · linarith [hl.1.1]
    · linarith [hh.1.2]

private def intersectionBand (q : ℝ) : Set ℝ :=
  ({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q ((1 - q) / 2)) ∩
    (Icc 0 (1 / 2 - q) ∪ (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q)

private theorem side_test {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hb : q - q ^ 2 ≤ d) (hD : d ≤ (1 - q) / 2) :
    sidePredicate q d ↔ d ∈ ({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q ((1 - q) / 2)) := by
  by_cases hd : d ≤ q
  · rw [lower_band_iff_third hq hq' hb hd]
    constructor
    · rintro (he | ⟨n, he⟩)
      · exact Or.inl (Or.inl he)
      · exact Or.inl (Or.inr ⟨n, he.symm⟩)
    · rintro ((he | ⟨n, he⟩) | he)
      · exact Or.inl he
      · exact Or.inr ⟨n, he.symm⟩
      · exact Or.inl (le_antisymm hd he.1)
  · constructor
    · intro _
      exact Or.inr ⟨le_of_not_ge hd, hD⟩
    · intro _ x hx hxq
      exact Or.inr (middle_mem hq (by linarith) ⟨by linarith [hx.1.1], by linarith⟩)

private theorem central_test {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd : 0 ≤ d) (hD : d ≤ (1 - q) / 2) :
    centralPredicate q d ↔ d ∈ (Icc 0 (1 / 2 - q) ∪
      (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q) := by
  by_cases hh : d ≤ 1 / 2 - q
  · exact ⟨fun _ => Or.inl ⟨hd, hh⟩, fun _ => central_small hq hq' hd hh⟩
  · have hI : 2 * (d - (1 / 2 - q)) / q ∈ Icc 0 1 :=
      ⟨div_nonneg (by linarith) hq.le, (div_le_iff₀ hq).mpr (by linarith)⟩
    rw [central_upper_iff hq hq' (le_of_not_ge hh) hD]
    constructor
    · intro hn
      exact Or.inr ⟨_, ⟨hI, hn⟩, by field_simp; ring⟩
    · rintro (he | ⟨t, ht, rfl⟩)
      · exact (hh he.2).elim
      · have he : 2 * (1 / 2 - q + q / 2 * t - (1 / 2 - q)) / q = t := by
          field_simp
          ring
        rw [he]
        exact ht.2

private theorem intersection_bounds {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd : d ∈ intersectionBand q) : d ∈ Icc (q - q ^ 2) ((1 - q) / 2) := by
  rcases hd.1 with ((he | ⟨n, rfl⟩) | he)
  · change d = q at he
    subst d
    exact ⟨by linarith [sq_nonneg q], by linarith⟩
  · have hp : q ^ (n + 2) ≤ q ^ 2 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (sq_nonneg q) (pow_le_one₀ hq.le (by linarith))
    exact ⟨by linarith, by linarith [pow_nonneg hq.le (n + 2)]⟩
  · exact ⟨by linarith [he.1, sq_nonneg q], he.2⟩

private theorem fundamental_subset_third {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    intersectionBand q ⊆ distanceCenter (adjoint q) := by
  intro d hd
  have hb := intersection_bounds hq hq' hd
  have hr := three_sq_le hq hq'
  have hd0 : 0 ≤ d := by linarith [hb.1, sq_nonneg q]
  exact (center_iff_tests hq hq' hd0).mpr
    ⟨(side_test hq hq' hb.1 hb.2).mpr hd.1, (central_test hq hq' hd0 hb.2).mpr hd.2⟩

private theorem mem_fundamentalBand_third {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd : d ∈ distanceCenter (adjoint q)) (hbig : q ^ 2 / 2 < d) : d ∈ intersectionBand q := by
  have hb := le_of_not_gt (fun h => lower_exclusion_third hq hq' hbig h hd)
  have hD := le_of_not_gt (fun h => upper_exclusion_third hq hq' h hd)
  obtain ⟨hs, hc⟩ := (center_iff_tests hq hq' hd.1).mp hd
  exact ⟨(side_test hq hq' hb hD).mp hs, (central_test hq hq' hd.1 hD).mp hc⟩
private theorem scale_distance_third {q d : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hd : d ∈ distanceCenter (adjoint q)) : q ^ 2 * d ∈ distanceCenter (adjoint q) := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hu := le_of_not_gt (fun hu => upper_exclusion_third hq hq' hu hd)
  have he : q ^ 2 * d / q ^ 2 = d := by field_simp
  exact (small_distance_iff_third hq hq' (mul_nonneg hr.le hd.1)
    (by nlinarith [mul_le_mul_of_nonneg_left (show d ≤ 1 / 2 by linarith) hr.le])).mpr
      (he.symm ▸ hd)

/-- For ratios through one third, scale the intersection of the
    independent side and central distance bands. -/
public theorem intersection_formula (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    distanceCenter (adjoint q) =
      {0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) ''
        (({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q ((1 - q) / 2)) ∩
          (Icc 0 (1 / 2 - q) ∪ (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q)) := by
  change distanceCenter (adjoint q) =
    {0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) '' intersectionBand q
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hqr := three_sq_le hq hq'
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
        s ∈ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) '' intersectionBand q := by
      induction n generalizing s with
      | zero =>
        exfalso
        have h := le_of_not_gt (fun hh => upper_exclusion_third hq hq' hh hs)
        rw [pow_zero] at hp
        linarith
      | succ n ih =>
        by_cases hl : s ≤ q ^ 2 / 2
        · have hs' := (small_distance_iff_third hq hq' hs.1 hl).mp hs
          have hp' : (q ^ 2) ^ n < s / q ^ 2 :=
            (lt_div_iff₀ hr).mpr (by simpa only [pow_succ] using hp)
          obtain ⟨j, t, ht, he⟩ := mem_iUnion.mp (ih _ hs' hp')
          exact mem_iUnion.mpr ⟨j + 1, t, ht, by
            change (q ^ 2) ^ j * t = s / q ^ 2 at he
            change (q ^ 2) ^ (j + 1) * t = s
            rw [pow_succ, mul_right_comm, he]
            field_simp⟩
        · exact mem_iUnion.mpr ⟨0, s,
            mem_fundamentalBand_third hq hq' hs (lt_of_not_ge hl), by simp⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hdpos hr1
    exact descend n d hd hn
  · rintro (hd | hd)
    · have he : d = 0 := hd
      rw [he]
      exact ⟨le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hd
      clear hd
      induction j with
      | zero => simpa using fundamental_subset_third hq hq' ht
      | succ j ih =>
        change (q ^ 2) ^ (j + 1) * t ∈ distanceCenter (adjoint q)
        rw [pow_succ', mul_assoc]
        exact scale_distance_third hq hq' ih


public theorem literal_intersection_formula (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    distanceCenter (literalAdjoint q) =
      (fun d => (q / (1 - q)) * d) '' ({0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) ''
        (({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q ((1 - q) / 2)) ∩
          (Icc 0 (1 / 2 - q) ∪ (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q))) := by
  rw [literal_adjoint_image hq (by linarith), distance_center_image (div_pos hq (by linarith)),
    intersection_formula q hq hq']

end D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
