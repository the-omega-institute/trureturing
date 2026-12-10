/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceMidpoint
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceMidpoint
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Continuity]
   utility: none
   digest: Uniform midpoint correction for the attained weighted anchor-share gain. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The finite-tolerance midpoint correction for the attained share-transfer gain. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint

open Set Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (anchor discount endpoint endpoint_sub outer)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp
  (small_optimizer_expansion)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain
  (weighted_anchor_share_gain_sharp)

attribute [local irreducible] weightedCost

private noncomputable def depthCoefficient (t : ℝ) : ℝ :=
  (4 / (1 + Real.sqrt (1 - t))) ^ ((1 : ℝ) / 3)

private noncomputable def singularWeight (t : ℝ) : ℝ := (8 - 2 * t) * t / 4

private noncomputable def center (η t p : ℝ) : ℝ :=
  singularWeight t / (depthCoefficient t * η) + (8 - 2 * t) * outer t +
    2 * t * anchor t + singularWeight t * ((3 + (1 + p) * t / 4) / 6)

private theorem reciprocal_error {η u b x : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) (1 / 32)) (hu : u ∈ Icc (1 : ℝ) 2)
    (hb : b ∈ Icc (0 : ℝ) (7 / 12))
    (he : |x - u * η + u ^ 2 * b * η ^ 2| ≤ 182 * η ^ 3) :
    |1 / x - 1 / (u * η) - b| ≤ (182 + 196 / 3) * η ∧ x ≤ (9 / 4) * η ∧ 0 < x := by
  let s := u * η
  let e := x - s + u ^ 2 * b * η ^ 2
  have hη0 := hη.1
  have hu0 : 0 < u := zero_lt_one.trans_le hu.1
  have hs : 0 < s := mul_pos hu0 hη0
  have he' : |e| ≤ 182 * η ^ 3 := he
  have hδ : x - s = e - u ^ 2 * b * η ^ 2 := by dsimp [e]; ring
  have hsη : η ≤ s := le_mul_of_one_le_left hη0.le hu.1
  have hquad : 0 ≤ u ^ 2 * b * η ^ 2 := by have := hb.1; positivity
  have hub : u * b ≤ 7 / 6 := by
    nlinarith only [mul_le_mul hu.2 hb.2 hb.1 (by norm_num : (0 : ℝ) ≤ 2)]
  have hquad' : u ^ 2 * b * η ^ 2 ≤ (7 / 6) * s * η := by
    dsimp [s]
    nlinarith only [mul_le_mul_of_nonneg_right hub (show 0 ≤ u * η ^ 2 by positivity)]
  have hrem : 182 * η ^ 3 ≤ (182 / 32) * s * η := by
    have hη' := mul_le_mul_of_nonneg_right hη.2 (sq_nonneg η)
    have hs' := mul_le_mul_of_nonneg_right hsη hη0.le
    nlinarith only [hη', hs']
  have hd : |x - s| ≤ 7 * s * η := by
    rw [hδ]
    calc
      _ ≤ |e| + |u ^ 2 * b * η ^ 2| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le e (-(u ^ 2 * b * η ^ 2))
      _ = |e| + u ^ 2 * b * η ^ 2 := by rw [abs_of_nonneg hquad]
      _ ≤ _ := by nlinarith only [he', hquad', hrem, mul_pos hs hη0]
  have hxl : (3 / 4) * s ≤ x := by
    have hb' := (abs_le.mp hd).1
    have hwidth := mul_le_mul_of_nonneg_left hη.2 hs.le
    linarith only [hb', hwidth, hs]
  have hx0 : 0 < x := (mul_pos (by norm_num) hs).trans_le hxl
  have hxu : x ≤ (9 / 4) * η := by
    have hη₂ := pow_le_pow_left₀ hη0.le hη.2 2
    have hs' : s ≤ 2 * η := mul_le_mul_of_nonneg_right hu.2 hη0.le
    have hrem' := mul_le_mul_of_nonneg_right hη₂ hη0.le
    linarith only [(abs_le.mp he').2, hδ, hquad, hs', hrem', hη0]
  have heBound : |e| / s ^ 2 ≤ 182 * η := by
    apply (div_le_iff₀ (pow_pos hs 2)).2
    exact he'.trans (by
      have hb' := pow_le_pow_left₀ hη0.le hsη 2
      nlinarith only [mul_le_mul_of_nonneg_left hb' (show 0 ≤ 182 * η by positivity)])
  have hdBound : (x - s) ^ 2 / (s ^ 2 * x) ≤ (196 / 3) * η := by
    apply (div_le_iff₀ (by positivity)).2
    have hsx : (3 / 4) * η ≤ x :=
      (mul_le_mul_of_nonneg_left hsη (by norm_num)).trans hxl
    calc
      _ = |x - s| ^ 2 := (sq_abs _).symm
      _ ≤ (7 * s * η) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = ((196 / 3) * η * s ^ 2) * ((3 / 4) * η) := by ring
      _ ≤ ((196 / 3) * η * s ^ 2) * x := by
        exact mul_le_mul_of_nonneg_left hsx
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 196 / 3) hη0.le) (sq_nonneg s))
      _ = _ := by ring
  have hid : 1 / x - 1 / s - b = -e / s ^ 2 + (x - s) ^ 2 / (s ^ 2 * x) := by
    have he'' : e = x - s + b * s ^ 2 := by dsimp [e, s]; ring
    rw [he'']
    field_simp [hs.ne', hx0.ne']
    ring
  refine ⟨?_, hxu, hx0⟩
  change |1 / x - 1 / s - b| ≤ _
  rw [hid]
  calc
    _ ≤ |-e / s ^ 2| + |(x - s) ^ 2 / (s ^ 2 * x)| := abs_add_le _ _
    _ = |e| / s ^ 2 + (x - s) ^ 2 / (s ^ 2 * x) := by
      have hnonneg := div_nonneg (sq_nonneg (x - s)) (mul_nonneg (sq_nonneg s) hx0.le)
      rw [abs_div (-e), abs_neg, abs_of_nonneg (sq_nonneg s), abs_of_nonneg hnonneg]
    _ ≤ _ := by linarith only [heBound, hdBound]

private theorem discount_error {q γ t p : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun w => weightedCost (q * p) (q * (1 - p)) γ t w.1 w.2) legalRatios z) :
    let η := (q / γ) ^ ((1 : ℝ) / 3)
    η ≤ 1 / 32 → z.2 = 1 ∧ |discount t z.1 - center η t p| ≤ 392 * η := by
  intro η hη
  let u := depthCoefficient t
  let b := (3 + (1 + p) * t / 4) / 6
  have hη0 : 0 < η := Real.rpow_pos_of_pos (div_pos hq hγ) _
  have hden : 0 < 1 + Real.sqrt (1 - t) := by positivity
  have hsqrt : Real.sqrt (1 - t) ≤ 1 :=
    (Real.sqrt_le_left zero_le_one).2 (by linarith only [ht.1])
  have hu : u ∈ Icc (1 : ℝ) 2 := by
    have hbase : 1 ≤ 4 / (1 + Real.sqrt (1 - t)) := (le_div_iff₀ hden).2 (by linarith)
    refine ⟨Real.one_le_rpow hbase (by norm_num), ?_⟩
    have hbase' : 4 / (1 + Real.sqrt (1 - t)) ≤ (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
      exact (div_le_iff₀ hden).2 (by linarith [Real.sqrt_nonneg (1 - t)])
    have h := Real.rpow_le_rpow (by positivity) hbase' (by norm_num : 0 ≤ (1 : ℝ) / 3)
    rwa [← Real.rpow_mul (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h
  have hb : b ∈ Icc (0 : ℝ) (7 / 12) := by
    have ht0 := ht.1
    have hp' : 0 ≤ 1 + p := by linarith only [hp.1]
    have hpt := mul_le_mul (show 1 + p ≤ 2 by linarith only [hp.2]) ht.2 ht0.le
      (by norm_num : (0 : ℝ) ≤ 2)
    exact ⟨by dsimp [b]; positivity, by dsimp [b]; linarith only [hpt]⟩
  obtain ⟨hy, he⟩ := small_optimizer_expansion hq hγ ht hp hz hm hη
  change |z.1 - u * η - u ^ 2 * ((1 - (1 + p) * t / 4) - 4) / 6 * η ^ 2| ≤ _ at he
  have he' : |z.1 - u * η + u ^ 2 * b * η ^ 2| ≤ 182 * η ^ 3 := by
    convert he using 2
    dsimp [b]
    ring
  obtain ⟨hinv, hx, hx0⟩ := reciprocal_error ⟨hη0, hη⟩ hu hb he'
  have hx8 : z.1 ≤ 1 / 8 := by linarith only [hx, hη]
  have hgap : 0 < 1 - z.1 := by linarith only [hx8]
  have huη : 0 < u * η := mul_pos (zero_lt_one.trans_le hu.1) hη0
  have hP : 0 ≤ 8 - 2 * t := by linarith only [ht.2]
  have hJ : 0 ≤ singularWeight t := by unfold singularWeight; have := ht.1; positivity
  have hJ' : singularWeight t ≤ 3 / 2 := by
    unfold singularWeight
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 3 - t by linarith only [ht.2])]
  have hO : 0 ≤ outer t := by unfold outer; positivity
  have hO' : outer t ≤ 1 := by unfold outer; linarith only [hsqrt]
  have hPO : (8 - 2 * t) * outer t ≤ 8 := by
    simpa using mul_le_mul (show 8 - 2 * t ≤ 8 by linarith only [ht.1]) hO' hO
      (by norm_num : (0 : ℝ) ≤ 8)
  have hxgap : z.1 / (1 - z.1) ≤ (18 / 7) * η := by
    apply (div_le_iff₀ hgap).2
    exact hx.trans (by
      have h := mul_le_mul_of_nonneg_left (show 7 / 8 ≤ 1 - z.1 by linarith only [hx8])
        (show 0 ≤ (18 / 7) * η by positivity)
      linarith only [h])
  have hid : discount t z.1 - center η t p =
      singularWeight t * (1 / z.1 - 1 / (u * η) - b) +
      ((8 - 2 * t) * outer t) * (z.1 / (1 - z.1)) := by
    unfold discount center singularWeight
    change _ = (8 - 2 * t) * t / 4 * (1 / z.1 - 1 / (u * η) - b) + _
    change _ - ((8 - 2 * t) * t / 4 / (u * η) + (8 - 2 * t) * outer t +
      2 * t * anchor t + (8 - 2 * t) * t / 4 * b) = _
    field_simp [hx0.ne', hgap.ne', huη.ne']
    ring
  refine ⟨hy, ?_⟩
  rw [hid]
  calc
    _ ≤ |singularWeight t * (1 / z.1 - 1 / (u * η) - b)| +
        |((8 - 2 * t) * outer t) * (z.1 / (1 - z.1))| := abs_add_le _ _
    _ ≤ (3 / 2) * ((182 + 196 / 3) * η) + 8 * ((18 / 7) * η) := by
      rw [abs_mul, abs_of_nonneg hJ, abs_of_nonneg (show 0 ≤ (8 - 2 * t) * outer t *
          (z.1 / (1 - z.1)) by positivity)]
      exact add_le_add
        (mul_le_mul hJ' hinv (abs_nonneg _) (by norm_num))
        (mul_le_mul hPO hxgap (by positivity) (by norm_num))
    _ ≤ _ := by linarith only [hη0]

private theorem abs_sub_le_of_quadratic_error {F : ℝ → ℝ} {E b : ℝ}
    (h : ∀ {p r : ℝ}, p ∈ Icc (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 → p < r →
      |F r - F p| ≤ (r - p) * (E + b * (r - p)))
    {p r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hpr : p < r) :
    |F r - F p| ≤ (r - p) * E := by
  have hs : ∀ n : ℕ, ∀ {p r : ℝ}, p ∈ Icc (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 →
      p < r → |F r - F p| ≤ (r - p) * (E + b * (r - p) * (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      intro p r hp hr hpr
      simpa only [pow_zero, mul_one] using h hp hr hpr
    | succ n ih =>
      intro p r hp hr hpr
      let m := (p + r) / 2
      have hpm : p < m := by dsimp [m]; linarith
      have hmr : m < r := by dsimp [m]; linarith
      have hm : m ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hpm.le, hmr.le.trans hr.2⟩
      calc
        |F r - F p| = |(F r - F m) + (F m - F p)| := by congr 1; ring
        _ ≤ |F r - F m| + |F m - F p| := abs_add_le _ _
        _ ≤ _ := (add_le_add (ih hm hr hmr) (ih hp hm hpm)).trans_eq (by
          dsimp [m]
          rw [pow_succ]
          ring)
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlimit : Tendsto (fun n => (r - p) * (E + b * (r - p) * (1 / 2 : ℝ) ^ n))
      atTop (𝓝 ((r - p) * E)) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_const_nhds (x := E)).add (hpow.const_mul (b * (r - p)))).const_mul (r - p))
  exact ge_of_tendsto' hlimit (fun n => hs n hp hr hpr)

/-- The normalized difference of attained weighted costs has a uniform midpoint
correction, including when the share gap tends to zero and at full scale. -/
theorem weighted_anchor_share_gain_midpoint {q γ t p₁ p₂ : ℝ}
    (hq : 0 < q) (hγ : 0 < γ) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hp : p₁ < p₂) :
    let cost := fun (p : ℝ) (z : ℝ × ℝ) =>
      weightedCost (q * p) (q * (1 - p)) γ t z.1 z.2
    ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios →
      IsMinOn (cost p₁) legalRatios z₁ → IsMinOn (cost p₂) legalRatios z₂ →
      let η := (q / γ) ^ ((1 : ℝ) / 3)
      let u := (2 / outer t) ^ ((1 : ℝ) / 3)
      let J := (8 - 2 * t) * t / 4
      let G := (cost p₁ z₁ - cost p₂ z₂) / (q * (p₂ - p₁))
      let midpoint := (p₁ + p₂) / 2
      η ≤ 1 / 32 →
        |G - J / (u * η) - (8 - 2 * t) * outer t - 2 * t * anchor t -
          J * ((3 + (1 + midpoint) * t / 4) / 6)| ≤ 392 * η := by
  intro cost z₁ z₂ hz₁ hz₂ hm₁ hm₂ η u J G midpoint hη
  let M (p : ℝ) := sInf (cost p '' legalRatios)
  let b := singularWeight t * t / 48
  let P (p : ℝ) := p * center η t 0 + b * p ^ 2
  let F (p : ℝ) := M p + q * P p
  have hmin {p : ℝ} {z : ℝ × ℝ} (hz : z ∈ legalRatios)
      (hm : IsMinOn (cost p) legalRatios z) : M p = cost p z := by
    apply IsLeast.csInf_eq
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hm hw
  have hprimitive (p r : ℝ) : P r - P p = (r - p) * center η t ((p + r) / 2) := by
    dsimp [P, b, center]
    ring
  have hcenter (p r : ℝ) : center η t ((p + r) / 2) - center η t p = b * (r - p) ∧
      center η t r - center η t ((p + r) / 2) = b * (r - p) := by
    dsimp [b, center]
    constructor <;> ring
  have hstep {p r : ℝ} (hp' : p ∈ Icc (0 : ℝ) 1) (hr' : r ∈ Icc (0 : ℝ) 1) (hpr : p < r) :
      |F r - F p| ≤ (r - p) * (q * (392 * η) + (q * b) * (r - p)) := by
    obtain ⟨x, hx, hmx⟩ := (weighted_anchor_share_gain_sharp hq hγ ht).1 p hp'
    obtain ⟨y, hy, hmy⟩ := (weighted_anchor_share_gain_sharp hq hγ ht).1 r hr'
    change IsMinOn (cost p) legalRatios x at hmx
    change IsMinOn (cost r) legalRatios y at hmy
    obtain ⟨hxy, hdx⟩ := discount_error hq hγ ht hp' hx hmx hη
    obtain ⟨hyy, hdy⟩ := discount_error hq hγ ht hr' hy hmy hη
    have hscale : 0 < q * (r - p) := mul_pos hq (sub_pos.mpr hpr)
    have hsame {z : ℝ × ℝ} (hz : z ∈ legalRatios) (hy' : z.2 = 1) :
        cost p z - cost r z = q * (r - p) * discount t z.1 := by
      have hx' : z.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
      dsimp only [cost]
      rw [hy']
      exact endpoint_sub ht hp' hr' hq.le hγ.le hx'
    have hlo : q * (r - p) * discount t x.1 ≤ M p - M r := by
      rw [← hsame hx hxy, hmin hx hmx, hmin hy hmy]
      exact sub_le_sub_left (hmy hx) _
    have hhi : M p - M r ≤ q * (r - p) * discount t y.1 := by
      rw [← hsame hy hyy, hmin hx hmx, hmin hy hmy]
      exact sub_le_sub_right (hmx hy) _
    obtain ⟨hleft, hright⟩ := hcenter p r
    have hlo' : q * (r - p) * (center η t p - 392 * η) ≤ M p - M r :=
      (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hdx).1]) hscale.le).trans hlo
    have hhi' : M p - M r ≤ q * (r - p) * (center η t r + 392 * η) :=
      hhi.trans (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hdy).2]) hscale.le)
    have heq : F r - F p = q * ((r - p) * center η t ((p + r) / 2)) - (M p - M r) := by
      dsimp [F]
      rw [← hprimitive]
      ring
    rw [heq]
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left hright.le hscale.le
      nlinarith only [h, hhi']
    · have h := mul_le_mul_of_nonneg_left hleft.le hscale.le
      nlinarith only [h, hlo']
  have htotal := abs_sub_le_of_quadratic_error hstep hp₁ hp₂ hp
  have hscale : 0 < q * (p₂ - p₁) := mul_pos hq (sub_pos.mpr hp)
  have heq : F p₂ - F p₁ = -(q * (p₂ - p₁)) * (G - center η t midpoint) := by
    have hG : G * (q * (p₂ - p₁)) = cost p₁ z₁ - cost p₂ z₂ :=
      div_mul_cancel₀ _ hscale.ne'
    calc
      F p₂ - F p₁ = q * (P p₂ - P p₁) - (M p₁ - M p₂) := by dsimp [F]; ring
      _ = _ := by rw [hprimitive, hmin hz₁ hm₁, hmin hz₂ hm₂, ← hG]; ring
  have hresult : |G - center η t midpoint| ≤ 392 * η := by
    apply (mul_le_mul_iff_of_pos_left hscale).1
    calc
      _ = |F p₂ - F p₁| := by rw [heq, abs_mul, abs_neg, abs_of_pos hscale]
      _ ≤ _ := htotal.trans_eq (by ring)
  have hu : u = depthCoefficient t := by
    dsimp [u, depthCoefficient, outer]
    congr 1
    have hden : 1 + Real.sqrt (1 - t) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [hu]
  change |G - J / (depthCoefficient t * η) - (8 - 2 * t) * outer t - 2 * t * anchor t -
    J * ((3 + (1 + midpoint) * t / 4) / 6)| ≤ 392 * η
  convert hresult using 2
  dsimp [center, J, singularWeight]
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint
