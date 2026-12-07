/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingCubic
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingCubic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Determine the sharp cubic displacement of the optimal three-reading ratio. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingCubic

open AnchoredOptimalSampling (threeDesignCost)
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingRatioThreshold (threshold original_cost_threshold)
open AnchoredSamplingSlope (displacement quotient_formula)
open AnchoredSamplingQuadratic (quadraticDisplacement)

private def OriginalMinimizer (t : ℝ) (z : ℝ × ℝ) : Prop :=
  z ∈ legalRatios ∧ IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios z

private noncomputable def root (t x : ℝ) : ℝ := Real.sqrt (1 - t * x)

/-- The displacement normalized after subtracting the sharp linear and quadratic terms. -/
noncomputable def cubicDisplacement (z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  (((z t).1 - 2 / 3) - (5 / 324) * t - (199 / 23328) * t ^ 2) / t ^ 3

private noncomputable def N (x : ℝ) : ℝ := x ^ 2 * (x ^ 2 + 8 * x - 5)

private noncomputable def P (d : ℝ) : ℝ :=
  140 / 27 + (41 / 3) * d + (32 / 3) * d ^ 2 + d ^ 3

private noncomputable def linearFactor (x : ℝ) : ℝ :=
  23 / 72 + (x - 2 / 3) * (10 - (x - 2 / 3)) / 24

private noncomputable def radicalTerm (x s : ℝ) : ℝ :=
  N x / (24 * (1 + s) ^ 2)

private theorem scale_eventually_admissible :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact ⟨ht.1, ht.2.le⟩

private theorem data {z : ℝ → ℝ × ℝ} {t : ℝ} (ht : t ∈ Ioc 0 1)
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    (z t).2 = 1 ∧ (z t).1 ∈ Ioo (2 / 3) (5 / 7) ∧ threshold (z t).1 = t := by
  obtain ⟨hy, hx, hcmp⟩ := original_cost_threshold ht (hz t ht).1 (hz t ht).2
  exact ⟨hy, hx, (hcmp _ ⟨hx.1.le, hx.2.le⟩).2.mp rfl⟩

private theorem quadratic_identity {z : ℝ → ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1)
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    quadraticDisplacement z t =
      linearFactor (z t).1 * displacement z t +
        radicalTerm (z t).1 (Real.sqrt (1 - t * (z t).1)) := by
  obtain ⟨_, hx, heq⟩ := data ht hz
  let x := (z t).1
  let s := root t x
  let q := displacement z t
  have hq : q = x * (4 - 10 * (1 - x) - (1 - x) ^ 2 * s) / (12 * (1 + s)) :=
    quotient_formula ht hx heq
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hs2 : s ^ 2 = 1 - t * x :=
    Real.sq_sqrt (by linarith [mul_le_of_le_one_left hx0 ht.2, hx.2])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hspos : 0 < 1 + s := by linarith
  have hxq : x - 2 / 3 = t * q := by
    dsimp [q, displacement, x]
    field_simp [ht.1.ne']
  have hQ : quadraticDisplacement z t = (q - 5 / 324) / t := by
    dsimp [quadraticDisplacement, q, displacement]
    field_simp [ht.1.ne']
  have hrat : (1 - s) / t = x / (1 + s) := by
    apply (div_eq_div_iff ht.1.ne' hspos.ne').2
    nlinarith only [hs2]
  have hsplit : q - 5 / 324 = linearFactor x * (x - 2 / 3) +
      x * (x ^ 2 + 8 * x - 5) * (1 - s) / (24 * (1 + s)) := by
    rw [hq]
    unfold linearFactor
    field_simp [hspos.ne']
    ring
  change quadraticDisplacement z t = linearFactor x * q + radicalTerm x s
  calc
    quadraticDisplacement z t = (q - 5 / 324) / t := hQ
    _ = linearFactor x * q + (x * (x ^ 2 + 8 * x - 5) / (24 * (1 + s))) * ((1 - s) / t) := by
      rw [hsplit, hxq]
      field_simp [ht.1.ne', hspos.ne']
    _ = linearFactor x * q + radicalTerm x s := by
      rw [hrat]
      unfold radicalTerm N
      field_simp [hspos.ne']

private theorem cubic_identity_poly {z : ℝ → ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Ioc 0 1)
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    let x := (z t).1
    let d := x - 2 / 3
    let s := Real.sqrt (1 - t * x)
    let q := displacement z t
    cubicDisplacement z t =
      (23 / 72) * quadraticDisplacement z t +
      (10 - d) * q ^ 2 / 24 +
      P d * q / (24 * (1 + s) ^ 2) +
      N (2 / 3) * x * (3 + s) / (96 * (1 + s) ^ 3) := by
  intro x d s q
  obtain ⟨_, hx, _⟩ := data ht hz
  have ht0 := ht.1.ne'
  have hq : d = t * q := by
    dsimp [d, q, x, displacement]
    field_simp [ht0]
  have hQ : q - 5 / 324 = t * quadraticDisplacement z t := by
    dsimp [q, displacement, quadraticDisplacement]
    field_simp [ht0]
  have hR : cubicDisplacement z t = (quadraticDisplacement z t - 199 / 23328) / t := by
    dsimp [cubicDisplacement, quadraticDisplacement]
    field_simp [ht0]
  have hN : N x = N (2 / 3) + d * P d := by
    dsimp [d, N, P]
    ring
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsp : 0 < 1 + s := by linarith
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hs2 : s ^ 2 = 1 - t * x :=
    Real.sq_sqrt (by linarith [mul_le_of_le_one_left hx0 ht.2, hx.2])
  have hrs : 1 - s = t * x / (1 + s) := by
    apply (eq_div_iff hsp.ne').2
    nlinarith only [hs2]
  have hchange : 1 / (24 * (1 + s) ^ 2) - (1 : ℝ) / 96 =
      t * x * (3 + s) / (96 * (1 + s) ^ 3) := by
    calc
      _ = (1 - s) * (3 + s) / (96 * (1 + s) ^ 2) := by
        field_simp [hsp.ne']
        ring
      _ = _ := by rw [hrs]; field_simp [hsp.ne']
  have hquad : quadraticDisplacement z t = linearFactor x * q + radicalTerm x s :=
    quadratic_identity ht hz
  rw [hR]
  apply (div_eq_iff ht0).2
  calc
    quadraticDisplacement z t - 199 / 23328 =
        (23 / 72) * (q - 5 / 324) + (10 - d) * d * q / 24 +
        P d * d / (24 * (1 + s) ^ 2) +
        N (2 / 3) * (1 / (24 * (1 + s) ^ 2) - 1 / 96) := by
      rw [hquad]
      change (23 / 72 + d * (10 - d) / 24) * q + N x / (24 * (1 + s) ^ 2) - _ = _
      rw [hN]
      field_simp [hsp.ne']
      norm_num [N]
      ring
    _ = _ := by
      simp only [hQ, hchange]
      rw [hq]
      ring

private def factor (x s : ℝ) : ℝ :=
  4 - 10 * (1 - x) - (1 - x) ^ 2 * s

private theorem weightedSlope_strict
    {x y s r q p : ℝ} (hx : 2 / 3 ≤ x) (hxy : x < y) (hy : y ≤ 5 / 7)
    (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s) (hqp : q ≤ p)
    (hq : q = x * factor x s / (12 * (1 + s)))
    (hp : p = y * factor y r / (12 * (1 + r))) :
    (10 - (x - 2 / 3)) * q ^ 2 < (10 - (y - 2 / 3)) * p ^ 2 := by
  have hxs : 0 ≤ 1 - x := by linarith
  have hys : 0 ≤ 1 - y := by linarith
  have hs0 : 0 ≤ s := hr.trans hrs
  have hf : 0 < factor x s := by
    have hxu : 1 - x ≤ 1 / 3 := by linarith
    have hsq := pow_le_pow_left₀ hxs hxu 2
    have hm := mul_le_mul hsq hs hs0 (by norm_num : 0 ≤ (1 / 3 : ℝ) ^ 2)
    unfold factor
    linarith
  have hf' : factor x s ≤ factor y r := by
    have hsub : 1 - y ≤ 1 - x := by linarith
    have hm := mul_le_mul (pow_le_pow_left₀ hys hsub 2) hrs hr (sq_nonneg (1 - x))
    unfold factor
    linarith
  have hd : 0 < 12 * (1 + s) := by linarith
  have hd' : 0 < 12 * (1 + r) := by linarith
  have hw : (10 - (x - 2 / 3)) * x < (10 - (y - 2 / 3)) * y := by
    have hsum : 0 < 10 + (2 / 3 : ℝ) - x - y := by linarith
    nlinarith only [mul_pos (sub_pos.mpr hxy) hsum]
  have hw' : 0 ≤ (10 - (y - 2 / 3)) * y :=
    mul_nonneg (by linarith) (by linarith)
  have hn := mul_lt_mul hw hf' hf hw'
  have hn' := mul_nonneg hw' (hf.le.trans hf')
  have hweighted : (10 - (x - 2 / 3)) * q < (10 - (y - 2 / 3)) * p := by
    rw [hq, hp, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc]
    exact (div_lt_div_iff₀ hd hd').2 <|
      (mul_lt_mul_of_pos_right hn hd').trans_le
        (mul_le_mul_of_nonneg_left (by linarith) hn')
  have hq0 : 0 < q := by rw [hq]; exact div_pos (mul_pos (by linarith) hf) hd
  have hp0 : 0 ≤ (10 - (y - 2 / 3)) * p :=
    mul_nonneg (by linarith) (hq0.le.trans hqp)
  simpa only [pow_two, ← mul_assoc] using mul_lt_mul hweighted hqp hq0 hp0

private theorem quotient_le {a b c d : ℝ} (hab : a ≤ b) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (hdc : d ≤ c) : a / c ≤ b / d :=
  (div_le_div_iff₀ hc hd).2
    ((mul_le_mul_of_nonneg_right hab hd.le).trans
      (mul_le_mul_of_nonneg_left hdc hb))

private theorem cubic_order {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    StrictMonoOn (cubicDisplacement z) (Ioc 0 1) := by
  intro u hu v hv huv
  let x := (z u).1
  let y := (z v).1
  let q := displacement z u
  let p := displacement z v
  let s := Real.sqrt (1 - u * x)
  let r := Real.sqrt (1 - v * y)
  obtain ⟨_, hx, hxu⟩ := data hu hz
  obtain ⟨_, hy, hyv⟩ := data hv hz
  have hxy : x < y :=
    AnchoredSamplingScaleOrder.three_anchored_optima_strictly_ordered
      hu.1 huv hv.2 (hz u hu).1 (hz v hv).1 (hz u hu).2 (hz v hv).2
  have hx0 : 0 < x := hx.1.trans' (by norm_num)
  have hy0 : 0 < y := hx0.trans hxy
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    simpa [s] using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (mul_nonneg hu.1.le hx0.le))
  have hrs : r ≤ s := Real.sqrt_le_sqrt (by
    linarith only [mul_lt_mul huv hxy.le hx0 hv.1.le])
  have hqp : q < p :=
    (AnchoredSamplingSlope.original_minimizer_sharp_slope z hz).2.1
      hu hv huv
  have hq0 : 0 < q := by
    change 0 < ((z u).1 - 2 / 3) / u
    exact div_pos (sub_pos.mpr hx.1) hu.1
  have hfirst : (23 / 72 : ℝ) * quadraticDisplacement z u <
      (23 / 72) * quadraticDisplacement z v :=
    mul_lt_mul_of_pos_left
      ((AnchoredSamplingQuadratic.original_minimizer_sharp_quadratic
        z hz).1 hu hv huv) (by norm_num)
  have hsec : (10 - (x - 2 / 3)) * q ^ 2 / 24 <
      (10 - (y - 2 / 3)) * p ^ 2 / 24 := by
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact weightedSlope_strict hx.1.le hxy hy.2.le hs1 hr0 hrs hqp.le
      (quotient_formula hu hx hxu) (quotient_formula hv hy hyv)
  have hxgap : 0 ≤ x - 2 / 3 := sub_nonneg.mpr hx.1.le
  have hygap : 0 ≤ y - 2 / 3 := sub_nonneg.mpr hy.1.le
  have hP : P (x - 2 / 3) ≤ P (y - 2 / 3) := by
    have hd := sub_le_sub_right hxy.le (2 / 3)
    have hsq := pow_le_pow_left₀ hxgap hd 2
    have hcube := pow_le_pow_left₀ hxgap hd 3
    unfold P
    linarith only [hd, hsq, hcube]
  have hP0 : 0 ≤ P (y - 2 / 3) := by
    unfold P
    positivity
  have hspos : 0 < 1 + s := by linarith
  have hrpos : 0 < 1 + r := by linarith
  have hden₂ := pow_le_pow_left₀ hrpos.le (add_le_add_right hrs 1) 2
  have hden₃ := pow_le_pow_left₀ hrpos.le (add_le_add_right hrs 1) 3
  have hthird : P (x - 2 / 3) * q / (24 * (1 + s) ^ 2) ≤
      P (y - 2 / 3) * p / (24 * (1 + r) ^ 2) :=
    quotient_le (mul_le_mul hP hqp.le hq0.le hP0)
      (mul_nonneg hP0 (hq0.le.trans hqp.le)) (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hden₂ (by norm_num))
  have hshape : ∀ k : ℝ, 0 < 1 + k →
      (3 + k) / (1 + k) ^ 3 = 1 / (1 + k) ^ 2 + 2 / (1 + k) ^ 3 := by
    intro k hk
    field_simp [hk.ne']
    ring
  have hrad : (3 + s) / (1 + s) ^ 3 ≤ (3 + r) / (1 + r) ^ 3 := by
    rw [hshape s hspos, hshape r hrpos]
    exact add_le_add
      (quotient_le le_rfl (by norm_num) (by positivity) (by positivity) hden₂)
      (quotient_le le_rfl (by norm_num) (by positivity) (by positivity) hden₃)
  have hscale : 0 ≤ N (2 / 3) / 96 := by norm_num [N]
  have hfourth : N (2 / 3) * x * (3 + s) / (96 * (1 + s) ^ 3) ≤
      N (2 / 3) * y * (3 + r) / (96 * (1 + r) ^ 3) := by
    rw [show N (2 / 3) * x * (3 + s) / (96 * (1 + s) ^ 3) =
      (N (2 / 3) / 96) * (x * ((3 + s) / (1 + s) ^ 3)) by field_simp [hspos.ne'],
      show N (2 / 3) * y * (3 + r) / (96 * (1 + r) ^ 3) =
      (N (2 / 3) / 96) * (y * ((3 + r) / (1 + r) ^ 3)) by field_simp [hrpos.ne']]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hxy.le hrad (by positivity) hy0.le) hscale
  rw [cubic_identity_poly hu hz, cubic_identity_poly hv hz]
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
    (add_lt_add hfirst hsec) hthird) hfourth

private theorem cubic_tendsto {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    Tendsto (cubicDisplacement z) (𝓝[>] (0 : ℝ)) (𝓝 (24479 / 5038848)) := by
  let l := 𝓝[>] (0 : ℝ)
  let x : ℝ → ℝ := fun t => (z t).1
  let s : ℝ → ℝ := fun t => Real.sqrt (1 - t * x t)
  let q : ℝ → ℝ := displacement z
  have hz' : ∀ t ∈ Ioc (0 : ℝ) 1,
      z t ∈ legalRatios ∧
        IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios (z t) := by
    intro t ht
    exact hz t ht
  have hq : Tendsto q l (𝓝 (5 / 324)) := by
    simpa [q] using
      (AnchoredSamplingSlope.original_minimizer_sharp_slope z hz').2.2.1
  have hQ : Tendsto (quadraticDisplacement z) l (𝓝 (199 / 23328)) := by
    simpa using
      (AnchoredSamplingQuadratic.original_minimizer_sharp_quadratic z hz').2.1
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx : Tendsto x l (𝓝 (2 / 3)) := by
    have h := (ht.mul hq).const_add (2 / 3)
    have he : Tendsto (fun t => 2 / 3 + t * q t) l (𝓝 (2 / 3)) := by simpa using h
    apply he.congr'
    filter_upwards [scale_eventually_admissible] with t ht'
    dsimp [x, q, displacement]
    field_simp [ht'.1.ne']
    ring
  have hs : Tendsto s l (𝓝 1) := by
    simpa [s, x] using ((ht.mul hx).const_sub 1).sqrt
  have hd : Tendsto (fun t => x t - 2 / 3) l (𝓝 0) := by
    simpa using hx.sub_const (2 / 3)
  have hP : Tendsto (fun t => P (x t - 2 / 3)) l (𝓝 (140 / 27)) := by
    have h :=
      (((tendsto_const_nhds : Tendsto (fun _ : ℝ => (140 / 27 : ℝ)) l (𝓝 (140 / 27))).add
        (hd.const_mul (41 / 3))).add
        ((hd.pow 2).const_mul (32 / 3))).add (hd.pow 3)
    simpa [P] using h
  have hterm1 : Tendsto (fun t => (23 / 72) * quadraticDisplacement z t) l
      (𝓝 ((23 / 72 : ℝ) * (199 / 23328))) := hQ.const_mul _
  have hterm2 : Tendsto (fun t => (10 - (x t - 2 / 3)) * q t ^ 2 / 24) l
      (𝓝 ((10 - (0 : ℝ)) * (5 / 324) ^ 2 / 24)) := by
    have hc : Tendsto (fun t => 10 - (x t - 2 / 3)) l (𝓝 (10 : ℝ)) := by
      simpa using (tendsto_const_nhds.sub hd :
        Tendsto (fun t : ℝ => (10 : ℝ) - (x t - 2 / 3)) l (𝓝 (10 - 0)))
    simpa using (hc.mul (hq.pow 2)).div_const 24
  have hden2 : Tendsto (fun t => 24 * (1 + s t) ^ 2) l (𝓝 (24 * (1 + (1 : ℝ)) ^ 2)) := by
    simpa [mul_comm] using (((hs.const_add 1).pow 2).const_mul (24 : ℝ))
  have hterm3poly : Tendsto (fun t => P (x t - 2 / 3) * q t /
      (24 * (1 + s t) ^ 2)) l
      (𝓝 ((140 / 27) * (5 / 324) / (24 * (1 + (1 : ℝ)) ^ 2))) := by
    exact (hP.mul hq).div hden2 (by norm_num)
  have hterm4 : Tendsto (fun t => N (2 / 3) * x t * (3 + s t) /
      (96 * (1 + s t) ^ 3)) l
      (𝓝 (N (2 / 3) * (2 / 3) * (3 + (1 : ℝ)) /
        (96 * (1 + (1 : ℝ)) ^ 3))) := by
    have hnum := (hx.mul (hs.const_add 3)).const_mul (N (2 / 3))
    have hden := (((hs.const_add 1).pow 3).const_mul (96 : ℝ))
    have h := hnum.div hden (by norm_num)
    convert h using 1
    · funext t
      dsimp
      ring
    · norm_num [N]
  have hsum := ((hterm1.add hterm2).add hterm3poly).add hterm4
  have heq : (fun t => (((23 / 72 : ℝ) * quadraticDisplacement z t +
      (10 - (x t - 2 / 3)) * q t ^ 2 / 24) +
      P (x t - 2 / 3) * q t / (24 * (1 + s t) ^ 2)) +
      N (2 / 3) * x t * (3 + s t) / (96 * (1 + s t) ^ 3))
      =ᶠ[l] cubicDisplacement z := by
    filter_upwards [scale_eventually_admissible] with t ht'
    symm
    exact cubic_identity_poly ht' hz
  convert hsum.congr' heq using 1
  norm_num [N]

private theorem cubic_sharp {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, OriginalMinimizer t (z t)) :
    (∀ t ∈ Ioc (0 : ℝ) 1,
      2 / 3 + (5 / 324) * t + (199 / 23328) * t ^ 2 + (24479 / 5038848) * t ^ 3 <
        (z t).1) ∧
    IsGreatest {c : ℝ | ∀ t ∈ Ioc (0 : ℝ) 1,
      2 / 3 + (5 / 324) * t + (199 / 23328) * t ^ 2 + c * t ^ 3 ≤ (z t).1}
      (24479 / 5038848) := by
  have hmono := cubic_order hz
  have hlimit := cubic_tendsto hz
  have hlower : ∀ t ∈ Ioc (0 : ℝ) 1,
      2 / 3 + (5 / 324) * t + (199 / 23328) * t ^ 2 + (24479 / 5038848) * t ^ 3 <
        (z t).1 := by
    intro t ht
    have hhalf : t / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle : 24479 / 5038848 ≤ cubicDisplacement z (t / 2) := by
      apply le_of_tendsto hlimit
      filter_upwards [Ioo_mem_nhdsGT hhalf.1] with u hu
      exact (hmono ⟨hu.1, hu.2.le.trans hhalf.2⟩ hhalf hu.2).le
    have hlt := hle.trans_lt (hmono hhalf ht (by linarith [ht.1]))
    have hk := (lt_div_iff₀ (pow_pos ht.1 3)).mp hlt
    linarith only [hk]
  refine ⟨hlower, ⟨fun t ht => (hlower t ht).le, ?_⟩⟩
  intro c hc
  apply ge_of_tendsto hlimit
  filter_upwards [scale_eventually_admissible] with t ht
  exact (le_div_iff₀ (pow_pos ht.1 3)).2 (by linarith only [hc t ht])

/-- The sharp cubic displacement bound for minimizers of the original inverse sampling norm. -/
theorem original_minimizer_sharp_cubic (z : ℝ → ℝ × ℝ)
    (hz : ∀ t ∈ Ioc (0 : ℝ) 1, z t ∈ legalRatios ∧
      IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios (z t)) :
    let r := cubicDisplacement z
    StrictMonoOn r (Ioc (0 : ℝ) 1) ∧
    Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 (24479 / 5038848)) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1,
      2 / 3 + (5 / 324) * t + (199 / 23328) * t ^ 2 + (24479 / 5038848) * t ^ 3 <
        (z t).1) ∧
    IsGreatest {c : ℝ | ∀ t ∈ Ioc (0 : ℝ) 1,
      2 / 3 + (5 / 324) * t + (199 / 23328) * t ^ 2 + c * t ^ 3 ≤ (z t).1}
      (24479 / 5038848) :=
  ⟨cubic_order hz, cubic_tendsto hz, cubic_sharp hz⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingCubic
