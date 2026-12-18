/- GID: D5/S3/Topology/Measures/AdjointCantorvalDistance/Classification
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AdjointCantorvalDistance/Classification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact normalized and literal distance centers of small-ratio adjoints. -/

module

public import D5.S3.Topology.Measures.AdjointCantorvalDistance
import all D5.S3.Topology.Measures.AdjointCantorvalDistance
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The exact center follows from side-copy scaling, symmetric truncations,
the middle interval and the compact description of the upper band. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification

open D5.S3.Topology.Measures.AdjointCantorvalDistance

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

end D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
