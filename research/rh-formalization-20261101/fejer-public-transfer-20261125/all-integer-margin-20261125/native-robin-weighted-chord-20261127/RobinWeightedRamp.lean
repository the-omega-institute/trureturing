/- GID: D5/S3/Weil/Mertens/RobinWeightedRamp
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/RobinWeightedRamp
   mirror-E: none(waiver:analytic-integral-estimate)
   anchors: []
   utility: none
   digest: Exact weighted Mangoldt ramps and finite sampling of the Robin negative mass. -/

import D5.S3.Arith.Robin.CompleteMertensPeak
import D5.S3.Weil.Mertens.WeightedTailWindowMass

/-! Exact finite Mangoldt ramps, their upper chord, and fourth-power sampling for
the canonical Robin weighted negative mass. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Weil.Mertens.RobinWeightedRamp

open Real Set MeasureTheory Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open D5.S3.Arith.Robin.CompleteMertensPeak (psiErrorKernel complete_mertens_ledger)
open D5.S3.Weil.Mertens.WeightedTailTransport (weightedTail)
open D5.S3.Weil.Mertens.WeightedTailWindowMass (weightedNegativeMass)

noncomputable section

/-- The coordinate in which each weighted Mangoldt ramp is convex. -/
def u (x : ℝ) : ℝ := x * log x

/-- The finite weighted Mertens error after subtracting the Chebyshev endpoint term. -/
def R (x : ℝ) : ℝ := u x * Mertens.E₂Λ x - (Chebyshev.psi x - x)

private lemma u_pos {x : ℝ} (hx : 1 < x) : 0 < u x :=
  mul_pos (zero_lt_one.trans hx) (log_pos hx)

private lemma u_strictMonoOn : StrictMonoOn u (Ioi 1) := by
  intro x hx y hy hxy
  have hx' : 1 < x := hx
  have hlog := log_le_log (zero_lt_one.trans hx') hxy.le
  exact (mul_lt_mul_of_pos_right hxy (log_pos hx')).trans_le
    (mul_le_mul_of_nonneg_left hlog (by linarith))

theorem ramp_eq_neg_weightedTail {x : ℝ} (hx : 2 ≤ x) :
    R x = -u x * weightedTail psiErrorKernel x := by
  have hu := (u_pos (by linarith : 1 < x)).ne'
  unfold R
  rw [(complete_mertens_ledger hx).2.2]
  change u x * ((Chebyshev.psi x - x) / u x - weightedTail psiErrorKernel x) -
    (Chebyshev.psi x - x) = _
  field_simp [hu]
  ring

private def rampSum (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Icc 2 N, vonMangoldt n * max (s / u (n : ℝ) - 1) 0

/-- Each prime power through the common cutoff contributes a nonnegative ramp.
The term at an integer endpoint is included and its ramp vanishes there. -/
theorem ramp_eq_sum {x : ℝ} {N : ℕ} (hx : 2 ≤ x) (hN : ⌊x⌋₊ ≤ N) :
    R x = (∑ n ∈ Icc 2 N, vonMangoldt n * max (u x / u (n : ℝ) - 1) 0) -
      u x * (log (log x) + eulerMascheroniConstant) + x := by
  let f (n : ℕ) : ℝ := vonMangoldt n * (u x / u (n : ℝ) - 1)
  have hsmall : ∑ n ∈ Icc 2 ⌊x⌋₊, f n = ∑ n ∈ Ioc 0 ⌊x⌋₊, f n := by
    apply sum_subset
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact Finset.mem_Ioc.mpr ⟨by omega, hn.2⟩
    · intro n hn hnot
      rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc, not_and_or] at hnot
      have : n = 1 := by omega
      simp [f, this]
  have hsum : (∑ n ∈ Icc 2 N, vonMangoldt n * max (u x / u (n : ℝ) - 1) 0) =
      ∑ n ∈ Icc 2 ⌊x⌋₊, f n := by
    symm
    refine Eq.trans (sum_congr rfl ?_) (sum_subset ?_ ?_)
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
      have hnx := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hn.2
      have hnu := u_strictMonoOn.monotoneOn (show 1 < (n : ℝ) by linarith)
        (show 1 < x by linarith) hnx
      exact congrArg (vonMangoldt n * ·) (max_eq_left (sub_nonneg.mpr
        ((le_div_iff₀ (u_pos (by linarith))).2 (by simpa using hnu)))).symm
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, hn.2.trans hN⟩
    · intro n hn hnot
      rw [Finset.mem_Icc] at hn hnot
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
      have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt (by omega)
      have hnu := u_strictMonoOn (show 1 < x by linarith)
        (show 1 < (n : ℝ) by linarith) hxn
      rw [max_eq_right (sub_nonpos.mpr ((div_le_one (u_pos (by linarith))).2 hnu.le)),
        mul_zero]
  rw [hsum, hsmall]
  unfold R
  rw [Mertens.E₂Λ, Chebyshev.psi, Mertens.γ.eq_eulerMascheroni]
  have hterm (n : ℕ) : f n = u x * (vonMangoldt n / u (n : ℝ)) - vonMangoldt n := by
    dsimp [f]
    ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  unfold u
  ring

private lemma rampSum_chord (N : ℕ) {s t y p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) (hy : p * s + q * t = y) :
    rampSum N y ≤ p * rampSum N s + q * rampSum N t := by
  unfold rampSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  let r (v : ℝ) := v / u (n : ℝ) - 1
  have heq : r y = p * r s + q * r t := by
    dsimp [r]
    rw [← hy]
    linear_combination hs
  have hmax : max (r y) 0 ≤ p * max (r s) 0 + q * max (r t) 0 :=
    max_le (heq.le.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq))) (by positivity)
  calc
    _ ≤ vonMangoldt n * (p * max (r s) 0 + q * max (r t) 0) :=
      mul_le_mul_of_nonneg_left hmax vonMangoldt_nonneg
    _ = _ := by dsimp [r]; ring

private def smooth (z : ℝ) : ℝ :=
  u z * (log (log z) + eulerMascheroniConstant) - z

/-- The two elementary bounds for a logarithmic difference. -/
private lemma log_diff_bounds {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    z - a ≤ z * (log z - log a) ∧ log z - log a ≤ (z - a) / a := by
  have hlo := one_sub_inv_le_log_of_pos (div_pos hz ha)
  have hhi := log_le_sub_one_of_pos (div_pos hz ha)
  rw [log_div hz.ne' ha.ne', inv_div] at hlo
  rw [log_div hz.ne' ha.ne'] at hhi
  constructor
  · calc
      z - a = z * (1 - a / z) := by field_simp [hz.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hz.le
  · calc
      _ ≤ z / a - 1 := hhi
      _ = _ := by field_simp [ha.ne']

private lemma smooth_tangent_bounds {a z : ℝ} (ha : exp 1 ≤ a) (haz : a ≤ z)
    (hz : z ≤ 2 * a) :
    let T := smooth z - smooth a -
      (log (log a) + eulerMascheroniConstant) * (u z - u a)
    0 ≤ T ∧ T ≤ 3 * (z - a) ^ 2 / a := by
  dsimp
  have ha0 := (exp_pos 1).trans_le ha
  have hz0 := ha0.trans_le haz
  have hLa : 1 ≤ log a := (le_log_iff_exp_le ha0).2 ha
  have hLz := log_le_log ha0 haz
  have hLa0 : 0 < log a := by linarith
  have hLz0 := hLa0.trans_le hLz
  let d := log z - log a
  have hd0 : 0 ≤ d := sub_nonneg.mpr hLz
  have ⟨hzlo, hdhi⟩ := log_diff_bounds ha0 hz0
  have ⟨hlo, hhi⟩ := log_diff_bounds hLa0 hLz0
  have htangent : smooth z - smooth a -
      (log (log a) + eulerMascheroniConstant) * (u z - u a) =
      u z * (log (log z) - log (log a)) - (z - a) := by unfold smooth; ring
  rw [htangent]
  constructor
  · have hprod := mul_le_mul_of_nonneg_left hlo hz0.le
    unfold u
    linarith only [hzlo, hprod]
  · have hcoef : z / log a ≤ 2 * a :=
      (div_le_self hz0.le hLa).trans hz
    have hmain : z * d - (z - a) ≤ (z - a)^2 / a := calc
      _ ≤ z * ((z - a) / a) - (z - a) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hdhi hz0.le) _
      _ = _ := by field_simp [ha0.ne']
    have hquad : (z / log a) * d ^ 2 ≤ 2 * ((z - a)^2 / a) := calc
      _ ≤ (2 * a) * (((z - a) / a) ^ 2) :=
        mul_le_mul hcoef (pow_le_pow_left₀ hd0 hdhi 2) (sq_nonneg _) (by positivity)
      _ = _ := by field_simp [ha0.ne']
    calc
      _ ≤ u z * (d / log a) - (z - a) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hhi (mul_nonneg hz0.le hLz0.le)) _
      _ = (z * d - (z - a)) + (z / log a) * d ^ 2 := by
        unfold u
        dsimp [d]
        field_simp [hLa0.ne']
        ring
      _ ≤ (z - a) ^ 2 / a + 2 * ((z - a) ^ 2 / a) := add_le_add hmain hquad
      _ = _ := by ring

/-- The exact Robin ramp satisfies a second-order upper chord in the coordinate x log x. -/
theorem ramp_chord {a b x p q : ℝ} (ha : exp 1 ≤ a) (hab : a < b) (hb : b ≤ 2 * a)
    (hx : x ∈ Icc a b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (hc : p * u a + q * u b = u x) :
    R x ≤ p * R a + q * R b + 3 * (b - a) ^ 2 / a := by
  have ha2 : 2 ≤ a := Real.exp_one_gt_two.le.trans ha
  have hre (z : ℝ) (hz : z ∈ Icc a b) :
      R z = rampSum ⌊b⌋₊ (u z) - smooth z := by
    rw [ramp_eq_sum (ha2.trans hz.1) (Nat.floor_mono hz.2)]
    unfold rampSum smooth
    ring
  rw [hre x hx, hre a ⟨le_rfl, hab.le⟩, hre b ⟨hab.le, le_rfl⟩]
  have hr := rampSum_chord ⌊b⌋₊ hp hq hs hc
  let m := log (log a) + eulerMascheroniConstant
  have hlo : 0 ≤ smooth x - smooth a - m * (u x - u a) :=
    (smooth_tangent_bounds ha hx.1 (hx.2.trans hb)).1
  have hhi := mul_le_mul_of_nonneg_left (smooth_tangent_bounds ha hab.le hb).2 hq
  change q * (smooth b - smooth a - m * (u b - u a)) ≤
    q * (3 * (b - a) ^ 2 / a) at hhi
  have hq1 : q ≤ 1 := by linarith
  have herror : 0 ≤ 3 * (b - a) ^ 2 / a := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hq1 herror
  have hlinear : p * smooth a + q * smooth b - smooth x =
      q * (smooth b - smooth a - m * (u b - u a)) -
        (smooth x - smooth a - m * (u x - u a)) := by
    linear_combination (smooth a - m * u a) * hs + m * hc
  nlinarith only [hr, hlinear, hlo, hhi, hscaled]

/-- The Robin ramp has an upper chord with the uniform curvature bound at the
left endpoint in the coordinate `u`. The quadratic error vanishes at both endpoints. -/
theorem ramp_chord_sharp {a b x p q : ℝ} (ha : 2 ≤ a) (hab : a < b)
    (hx : x ∈ Icc a b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (hc : p * u a + q * u b = u x) :
    R x ≤ p * R a + q * R b + (u x - u a) * (u b - u x) / (2 * u a * (1 + log a)) := by
  have ha1 : 1 < a := by linarith
  have hLa : 0 < log a := log_pos ha1
  let D := u a * (1 + log a)
  let K := 1 / D
  have hD : 0 < D := mul_pos (u_pos ha1) (add_pos zero_lt_one hLa)
  let L (z : ℝ) := log (log z) + eulerMascheroniConstant
  let F (z : ℝ) := (K / 2) * (u z * u z) - smooth z
  let m (z : ℝ) := K * u z - L z
  have hU (z : ℝ) (hz : a ≤ z) : HasDerivAt u (log z + 1) z :=
    Real.hasDerivAt_mul_log (zero_lt_one.trans (ha1.trans_le hz)).ne'
  have hL (z : ℝ) (hz : a ≤ z) : HasDerivAt L (1 / u z) z := by
    have hz1 := ha1.trans_le hz
    have hz0 := zero_lt_one.trans hz1
    have heq : z⁻¹ / log z = 1 / u z := by
      rw [← one_div z, div_div, u]
    rw [← heq]
    exact ((Real.hasDerivAt_log hz0.ne').log (log_pos hz1).ne').add_const
      eulerMascheroniConstant
  have hS (z : ℝ) (hz : a ≤ z) : HasDerivAt smooth ((log z + 1) * L z) z := by
    have heq : (log z + 1) * L z + u z * (1 / u z) - 1 = (log z + 1) * L z := by
      rw [mul_one_div_cancel (u_pos (ha1.trans_le hz)).ne', add_sub_cancel_right]
    rw [← heq]
    exact ((hU z hz).mul (hL z hz)).sub (hasDerivAt_id' z)
  have hm (z : ℝ) (hz : a ≤ z) :
      HasDerivAt m (K * (log z + 1) - 1 / u z) z :=
    ((hU z hz).const_mul K).sub (hL z hz)
  have hF (z : ℝ) (hz : a ≤ z) : HasDerivAt F ((log z + 1) * m z) z := by
    have heq : (K / 2) * ((log z + 1) * u z + u z * (log z + 1)) -
        (log z + 1) * L z = (log z + 1) * m z := by
      dsimp only [m]
      ring
    rw [← heq]
    exact (((hU z hz).mul (hU z hz)).const_mul (K / 2)).sub (hS z hz)
  -- The derivative ratio F'/u' is increasing because the curvature of smooth
  -- in the u coordinate is bounded by K.
  have hmono : MonotoneOn m (Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun z => K * (log z + 1) - 1 / u z) (convex_Ici a)
      (fun z hz => (hm z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hm z (interior_subset hz)).hasDerivWithinAt) ?_
    intro z hz
    have haz : a ≤ z := (interior_subset hz : z ∈ Ici a)
    have hz1 := ha1.trans_le haz
    have huz := u_pos hz1
    have hden : D ≤ u z * (log z + 1) := by
      change u a * (1 + log a) ≤ u z * (log z + 1)
      rw [add_comm (1 : ℝ) (log a)]
      exact mul_le_mul (u_strictMonoOn.monotoneOn ha1 hz1 haz)
        (add_le_add (log_le_log (zero_lt_one.trans ha1) haz) le_rfl)
        (add_nonneg hLa.le zero_le_one) huz.le
    apply sub_nonneg.mpr
    change 1 / u z ≤ (1 / D) * (log z + 1)
    rw [one_div_mul_eq_div]
    apply (div_le_div_iff₀ huz hD).2
    rw [one_mul, mul_comm (log z + 1) (u z)]
    exact hden
  have hsecant {v w : ℝ} (hv : a ≤ v) (hvw : v < w) :
      ∃ z ∈ Ioo v w, F w - F v = (u w - u v) * m z := by
    obtain ⟨z, hz, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      F (fun z => (log z + 1) * m z) hvw
      (fun z hz => (hF z (hv.trans hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hF z (hv.trans hz.1.le))
      u (fun z => log z + 1)
      (fun z hz => (hU z (hv.trans hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hU z (hv.trans hz.1.le))
    have hd : 0 < log z + 1 := add_pos (log_pos (ha1.trans_le (hv.trans hz.1.le))) zero_lt_one
    refine ⟨z, hz, mul_right_cancel₀ hd.ne' ?_⟩
    calc
      (F w - F v) * (log z + 1) = (u w - u v) * ((log z + 1) * m z) := h.symm
      _ = ((u w - u v) * m z) * (log z + 1) := by ring
  have hx1 := ha1.trans_le hx.1
  have hb1 := ha1.trans hab
  have hleft : F x - F a ≤ m x * (u x - u a) := by
    rcases lt_or_eq_of_le hx.1 with hax | hax
    · obtain ⟨z, hz, heq⟩ := hsecant le_rfl hax
      have hgap := sub_nonneg.mpr (u_strictMonoOn.monotoneOn ha1 hx1 hx.1)
      have hmzx := hmono (show z ∈ Ici a from hz.1.le) (show x ∈ Ici a from hx.1) hz.2.le
      calc
        F x - F a = (u x - u a) * m z := heq
        _ = m z * (u x - u a) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hmzx hgap
    · simp [hax]
  have hright : F x - F b ≤ m x * (u x - u b) := by
    rcases lt_or_eq_of_le hx.2 with hxb | hxb
    · obtain ⟨z, hz, heq⟩ := hsecant hx.1 hxb
      have hgap := sub_nonneg.mpr (u_strictMonoOn.monotoneOn hx1 hb1 hx.2)
      have hmxz := hmono (show x ∈ Ici a from hx.1)
        (show z ∈ Ici a from hx.1.trans hz.1.le) hz.1.le
      have hright' : m x * (u b - u x) ≤ F b - F x := calc
        _ ≤ m z * (u b - u x) := mul_le_mul_of_nonneg_right hmxz hgap
        _ = (u b - u x) * m z := mul_comm _ _
        _ = F b - F x := heq.symm
      linear_combination hright'
    · simp [hxb]
  have hweights : p * (u x - u a) + q * (u x - u b) = 0 := by
    linear_combination u x * hs - hc
  have hFchord : F x ≤ p * F a + q * F b := by
    have hleft' := mul_le_mul_of_nonneg_left hleft hp
    have hright' := mul_le_mul_of_nonneg_left hright hq
    linear_combination hleft' + hright' - F x * hs + m x * hweights
  have hquad : p * (u a * u a) + q * (u b * u b) - u x * u x =
      (u x - u a) * (u b - u x) := by
    linear_combination (u a + u b) * hc - (u a * u b) * hs
  have hdiff : p * F a + q * F b - F x =
      (K / 2) * ((u x - u a) * (u b - u x)) -
        (p * smooth a + q * smooth b - smooth x) := by
    dsimp only [F]
    linear_combination (K / 2) * hquad
  have hcoef : K / 2 = 1 / (2 * u a * (1 + log a)) := by
    dsimp only [K, D]
    rw [div_div, show u a * (1 + log a) * 2 = 2 * u a * (1 + log a) by ring]
  have herror : p * smooth a + q * smooth b - smooth x ≤
      (u x - u a) * (u b - u x) / (2 * u a * (1 + log a)) := by
    have h := sub_nonneg.mpr hFchord
    rw [hdiff, hcoef, one_div_mul_eq_div] at h
    exact sub_nonneg.mp h
  have hre (z : ℝ) (hz : z ∈ Icc a b) :
      R z = rampSum ⌊b⌋₊ (u z) - smooth z := by
    rw [ramp_eq_sum (ha.trans hz.1) (Nat.floor_mono hz.2)]
    unfold rampSum smooth
    ring
  rw [hre x hx, hre a ⟨le_rfl, hab.le⟩, hre b ⟨hab.le, le_rfl⟩]
  have hr := rampSum_chord ⌊b⌋₊ hp hq hs hc
  linear_combination hr + herror

private def rampDensity (x : ℝ) : ℝ :=
  (log x / (1 + log x)) * (max (R x) 0 / (x * sqrt x))

private lemma density_eq {x : ℝ} (hx : 2 ≤ x) :
    (WeightedTailInverse.a x / sqrt x) * max (-weightedTail psiErrorKernel x) 0 =
      rampDensity x := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos (by linarith : 1 < x)
  have hs := sqrt_pos.2 hx0
  have hd : 0 < 1 + log x := by positivity
  have hu := u_pos (by linarith : 1 < x)
  have heq : max (R x) 0 = u x * max (-weightedTail psiErrorKernel x) 0 := by
    rw [mul_max_of_nonneg _ _ hu.le, mul_zero, ramp_eq_neg_weightedTail hx, mul_neg, neg_mul]
  unfold rampDensity WeightedTailInverse.a
  rw [heq]
  unfold u
  field_simp [hx0.ne', hs.ne', hd.ne']

private lemma density_continuousOn {c d : ℝ} (hc : 2 ≤ c) :
    ContinuousOn rampDensity (Icc c d) := by
  have hlog : ContinuousOn log (Icc c d) := fun x hx =>
    (continuousAt_log (by linarith [hx.1] : x ≠ 0)).continuousWithinAt
  have htail : ContinuousOn (weightedTail psiErrorKernel) (Icc c d) :=
    (complete_mertens_ledger hc).2.1.continuousOn_Ici_primitive_Ioi.mono (fun _ hx => hx.1)
  have hR : ContinuousOn R (Icc c d) := by
    apply ((continuousOn_id.mul hlog).neg.mul htail).congr
    intro x hx
    exact ramp_eq_neg_weightedTail (hc.trans hx.1)
  have hratio : ContinuousOn (fun x => log x / (1 + log x)) (Icc c d) :=
    hlog.div (hlog.const_add 1) (fun x hx =>
      ne_of_gt (by linarith [log_pos (by linarith [hx.1] : 1 < x)]))
  exact hratio.mul ((hR.sup continuousOn_const).div
    (continuousOn_id.mul continuous_sqrt.continuousOn) (fun x hx =>
      have hx0 : 0 < x := by linarith [hx.1]
      mul_ne_zero hx0.ne' (sqrt_pos.2 hx0).ne'))

/-- Endpoint samples on a full chord cell control the weighted negative mass on
every subinterval. -/
theorem mass_le_of_cell {a b c d : ℝ} (ha : exp 1 ≤ a) (hab : a < b) (hb : b ≤ 2 * a)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    weightedNegativeMass psiErrorKernel c d ≤
      (d - c) / (a * sqrt a) * (max (R a) 0 + max (R b) 0 + 3 * (b - a) ^ 2 / a) := by
  have ha2 : 2 ≤ a := Real.exp_one_gt_two.le.trans ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := ha1.trans hab
  have hdena : 0 < a * sqrt a := mul_pos ha0 (sqrt_pos.2 ha0)
  let M := max (R a) 0 + max (R b) 0 + 3 * (b - a) ^ 2 / a
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have heq : weightedNegativeMass psiErrorKernel c d = ∫ x in c..d, rampDensity x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcd]
    intro x hx
    exact density_eq (ha2.trans (hac.trans hx.1))
  rw [heq, div_mul_eq_mul_div, mul_div_assoc, ← smul_eq_mul (d - c),
    ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on hcd
    ((density_continuousOn (ha2.trans hac)).intervalIntegrable_of_Icc hcd)
    intervalIntegrable_const
  intro x hx
  have hx' : x ∈ Icc a b := ⟨hac.trans hx.1, hx.2.trans hdb⟩
  have hx1 : 1 < x := ha1.trans_le hx'.1
  have hx0 : 0 < x := ha0.trans_le hx'.1
  have habu := u_strictMonoOn ha1 hb1 hab
  have hgap := sub_pos.mpr habu
  let q := (u x - u a) / (u b - u a)
  let p := 1 - q
  have hq : 0 ≤ q :=
    div_nonneg (sub_nonneg.mpr (u_strictMonoOn.monotoneOn ha1 hx1 hx'.1)) hgap.le
  have hq1 : q ≤ 1 := (div_le_one hgap).2
    (sub_le_sub_right (u_strictMonoOn.monotoneOn hx1 hb1 hx'.2) _)
  have hp : 0 ≤ p := sub_nonneg.mpr hq1
  have hp1 : p ≤ 1 := sub_le_self _ hq
  have hsum : p + q = 1 := sub_add_cancel _ _
  have hcoord : p * u a + q * u b = u x := by
    have hmul : q * (u b - u a) = u x - u a := div_mul_cancel₀ _ hgap.ne'
    dsimp only [p]
    linarith only [hmul]
  have hr := ramp_chord ha hab hb hx' hp hq hsum hcoord
  have hap : p * R a ≤ max (R a) 0 := calc
    _ ≤ p * max (R a) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hp
    _ ≤ _ := mul_le_of_le_one_left (le_max_right _ _) hp1
  have hbp : q * R b ≤ max (R b) 0 := calc
    _ ≤ q * max (R b) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hq
    _ ≤ _ := mul_le_of_le_one_left (le_max_right _ _) hq1
  have hR : max (R x) 0 ≤ M := max_le (by dsimp [M]; linarith only [hr, hap, hbp]) hM
  have hden : a * sqrt a ≤ x * sqrt x :=
    mul_le_mul hx'.1 (sqrt_le_sqrt hx'.1) (sqrt_nonneg _) hx0.le
  have hl := log_pos hx1
  have hratio : log x / (1 + log x) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  change rampDensity x ≤ M / (a * sqrt a)
  calc
    _ ≤ max (R x) 0 / (x * sqrt x) :=
      mul_le_of_le_one_left (div_nonneg (le_max_right _ _) (by positivity)) hratio
    _ ≤ M / (a * sqrt a) :=
      (div_le_div_of_nonneg_right hR (by positivity)).trans
        (div_le_div_of_nonneg_left hM hdena hden)

private lemma quartic_cell_bounds {n : ℝ} (hn : 6 ≤ n) :
    exp 1 ≤ n ^ 4 ∧ n ^ 4 < (n + 1) ^ 4 ∧ (n + 1) ^ 4 ≤ 2 * n ^ 4 ∧
      (n + 1) ^ 4 - n ^ 4 ≤ 15 * n ^ 3 := by
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  refine ⟨Real.exp_one_lt_three.le.trans ?_, ?_, ?_, ?_⟩
  · exact (by norm_num : (3 : ℝ) ≤ 6 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) hn 4)
  · exact pow_lt_pow_left₀ (by linarith) hn0.le (by decide)
  · calc
      (n + 1) ^ 4 ≤ ((7 / 6 : ℝ) * n) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = (7 / 6 : ℝ) ^ 4 * n ^ 4 := mul_pow _ _ _
      _ ≤ 2 * n ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg n),
      mul_nonneg (sub_nonneg.mpr hn1) hn0.le]

/-- On a partial fourth-power cell, the weighted negative mass is bounded by
its relative length times the sum of the normalized endpoint data and the curvature allowance. -/
theorem quartic_mass_le {n : ℕ} (hn : 6 ≤ n) {c d : ℝ}
    (hc : (n : ℝ) ^ 4 ≤ c) (hcd : c ≤ d) (hd : d ≤ ((n : ℝ) + 1) ^ 4) :
    weightedNegativeMass psiErrorKernel c d ≤
      (d - c) / (n : ℝ) ^ 4 *
        ((max (R ((n : ℝ) ^ 4)) 0 + max (R (((n : ℝ) + 1) ^ 4)) 0) / (n : ℝ) ^ 2 + 675) := by
  have hn' : 6 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  obtain ⟨ha, hab, hb, hw⟩ := quartic_cell_bounds hn'
  have herror : 3 * (((n : ℝ) + 1) ^ 4 - (n : ℝ) ^ 4) ^ 2 / (n : ℝ) ^ 4 ≤
      675 * (n : ℝ) ^ 2 := by
    apply (div_le_iff₀ (pow_pos hn0 4)).2
    calc
      _ ≤ 3 * (15 * (n : ℝ) ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hab.le) hw 2) (by norm_num)
      _ = _ := by ring
  have hsqrt : sqrt ((n : ℝ) ^ 4) = (n : ℝ) ^ 2 := by
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, sqrt_sq (sq_nonneg _)]
  have hm := mass_le_of_cell ha hab hb hc hcd hd
  rw [hsqrt] at hm
  refine hm.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) herror)
    (by positivity)) ?_)
  apply le_of_eq
  field_simp [hn0.ne']

/-- The normalized ramp on a fourth-power cell is bounded by the larger
normalized endpoint plus five. -/
theorem quartic_ramp_le_sharp {n : ℕ} (hn : 6 ≤ n) {x : ℝ}
    (hx' : x ∈ Icc ((n : ℝ) ^ 4) (((n : ℝ) + 1) ^ 4)) :
    max (R x) 0 ≤
      (max (max (R ((n : ℝ) ^ 4)) 0 / (n : ℝ) ^ 2)
        (max (R (((n : ℝ) + 1) ^ 4)) 0 / ((n : ℝ) + 1) ^ 2) + 5) * sqrt x := by
  let a : ℝ := (n : ℝ) ^ 4
  let b : ℝ := ((n : ℝ) + 1) ^ 4
  let M := max (max (R a) 0 / (n : ℝ) ^ 2) (max (R b) 0 / ((n : ℝ) + 1) ^ 2)
  have hn' : 6 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hn']
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨ha, hab, hb, _⟩ := quartic_cell_bounds hn'
  change exp 1 ≤ a at ha
  change a < b at hab
  change b ≤ 2 * a at hb
  have ha2 : 2 ≤ a := Real.exp_one_gt_two.le.trans ha
  have ha1 : 1 < a := by linarith only [ha2]
  have hb1 : 1 < b := ha1.trans hab
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hb0 : 0 < b := ha0.trans hab
  have hloga : 0 < log a := log_pos ha1
  have hua : 0 < u a := u_pos ha1
  have hwidth : 0 < b - a := sub_pos.mpr hab
  have hgap : 0 < u b - u a := sub_pos.mpr (u_strictMonoOn ha1 hb1 hab)
  have hsqrta : sqrt a = (n : ℝ) ^ 2 := by
    change sqrt ((n : ℝ) ^ 4) = _
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, sqrt_sq (sq_nonneg _)]
  have hsqrtb : sqrt b = ((n : ℝ) + 1) ^ 2 := by
    change sqrt (((n : ℝ) + 1) ^ 4) = _
    rw [show ((n : ℝ) + 1) ^ 4 = (((n : ℝ) + 1) ^ 2) ^ 2 by ring,
      sqrt_sq (sq_nonneg _)]
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hRa : R a ≤ M * sqrt a := calc
    _ ≤ max (R a) 0 := le_max_left _ _
    _ ≤ _ := by
      rw [hsqrta]
      exact (div_le_iff₀ (pow_pos hn0 2)).mp (le_max_left _ _)
  have hRb : R b ≤ M * sqrt b := calc
    _ ≤ max (R b) 0 := le_max_left _ _
    _ ≤ _ := by
      rw [hsqrtb]
      exact (div_le_iff₀ (pow_pos hn1 2)).mp (le_max_right _ _)
  have hcurvature : (u b - u a) ^ 2 ≤ 5 * sqrt a * (8 * u a * (1 + log a)) := by
    have hlog7 : 7 ≤ log a := calc
      7 ≤ log ((6 : ℝ) ^ 4) := by
        rw [Real.log_pow, show (6 : ℝ) = 2 * 3 by norm_num,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num only [Nat.cast_ofNat]
        linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9]
      _ ≤ log a := log_le_log (by norm_num) (pow_le_pow_left₀ (by norm_num) hn' 4)
    have hlogb : 1 + log b ≤ (9 / 8 : ℝ) * (1 + log a) := by
      have h := log_le_log hb0 hb
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha0.ne'] at h
      linarith only [h, hlog7, Real.log_two_lt_d9]
    have hgap_slope : u b - u a ≤ (b - a) * (1 + log b) := by
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope u (fun z => log z + 1) hab
        Real.continuous_mul_log.continuousOn
        (fun z hz => Real.hasDerivAt_mul_log (ha0.trans_le hz.1.le).ne')
      have hzlog := log_le_log (ha0.trans_le hz.1.le) hz.2.le
      calc
        _ = (log z + 1) * (b - a) := ((eq_div_iff hwidth.ne').mp hslope).symm
        _ ≤ (1 + log b) * (b - a) :=
          mul_le_mul_of_nonneg_right (by linarith only [hzlog]) hwidth.le
        _ = _ := mul_comm _ _
    have hwidth_bound : b - a ≤ (31 / 6 : ℝ) * (n : ℝ) ^ 3 := by
      change ((n : ℝ) + 1) ^ 4 - (n : ℝ) ^ 4 ≤ _
      have h6 := sub_nonneg.mpr hn'
      nlinarith only [mul_nonneg h6 (sq_nonneg (n : ℝ)), mul_nonneg h6 hn0.le, hn']
    have hgap_bound : u b - u a ≤
        ((31 / 6 : ℝ) * (n : ℝ) ^ 3) * ((9 / 8 : ℝ) * (1 + log a)) :=
      hgap_slope.trans (mul_le_mul hwidth_bound hlogb
        (add_nonneg zero_le_one (log_pos hb1).le) (by positivity))
    have hlog_sq : (1 + log a) ^ 2 ≤ (8 / 7 : ℝ) * (log a * (1 + log a)) := calc
      _ = (1 + log a) * (1 + log a) := pow_two _
      _ ≤ ((8 / 7 : ℝ) * log a) * (1 + log a) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlog7]) (by positivity)
      _ = _ := mul_assoc _ _ _
    calc
      _ ≤ (((31 / 6 : ℝ) * (n : ℝ) ^ 3) * ((9 / 8 : ℝ) * (1 + log a))) ^ 2 :=
        pow_le_pow_left₀ hgap.le hgap_bound 2
      _ = ((31 / 6 : ℝ) * (9 / 8)) ^ 2 * (n : ℝ) ^ 6 * (1 + log a) ^ 2 := by ring
      _ ≤ ((31 / 6 : ℝ) * (9 / 8)) ^ 2 * (n : ℝ) ^ 6 *
          ((8 / 7 : ℝ) * (log a * (1 + log a))) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = (((31 / 6 : ℝ) * (9 / 8)) ^ 2 * (8 / 7)) *
          ((n : ℝ) ^ 6 * (log a * (1 + log a))) := by ring
      _ ≤ 40 * ((n : ℝ) ^ 6 * (log a * (1 + log a))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by
        rw [hsqrta, u]
        change 40 * ((n : ℝ) ^ 6 * (log a * (1 + log a))) =
          5 * (n : ℝ) ^ 2 * (8 * ((n : ℝ) ^ 4 * log a) * (1 + log a))
        ring
  have hx1 : 1 < x := ha1.trans_le hx'.1
  have hx0 : 0 < x := ha0.trans_le hx'.1
  let q := (u x - u a) / (u b - u a)
  let p := 1 - q
  have hq : 0 ≤ q := div_nonneg
    (sub_nonneg.mpr (u_strictMonoOn.monotoneOn ha1 hx1 hx'.1)) hgap.le
  have hq1 : q ≤ 1 := (div_le_one hgap).2
    (sub_le_sub_right (u_strictMonoOn.monotoneOn hx1 hb1 hx'.2) _)
  have hp : 0 ≤ p := sub_nonneg.mpr hq1
  have hsum : p + q = 1 := sub_add_cancel _ _
  have hcoord : p * u a + q * u b = u x := by
    have hmul : q * (u b - u a) = u x - u a := div_mul_cancel₀ _ hgap.ne'
    dsimp only [p]
    linear_combination hmul
  have hmix : p * a + q * b ≤ x := by
    have hleft : a ≤ p * a + q * b := calc
      a = p * a + q * a := by rw [← add_mul, hsum, one_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hab.le hq)
    have hconvex : ConvexOn ℝ (Ici (0 : ℝ)) u := Real.convexOn_mul_log
    have hconv : u (p * a + q * b) ≤ p * u a + q * u b := by
      simpa only [smul_eq_mul] using hconvex.2
        (show a ∈ Ici (0 : ℝ) from ha0.le) (show b ∈ Ici (0 : ℝ) from hb0.le) hp hq hsum
    exact (u_strictMonoOn.le_iff_le (ha1.trans_le hleft) hx1).1 (hconv.trans_eq hcoord)
  have hroot : p * sqrt a + q * sqrt b ≤ sqrt x := by
    refine le_of_sq_le_sq ?_ (sqrt_nonneg x)
    calc
      _ = p * a + q * b - p * q * (sqrt a - sqrt b) ^ 2 := by
        linear_combination (p * (sqrt a) ^ 2 + q * (sqrt b) ^ 2) * hsum +
          p * (sq_sqrt ha0.le) + q * (sq_sqrt hb0.le)
      _ ≤ p * a + q * b := sub_le_self _ (by positivity)
      _ ≤ x := hmix
      _ = _ := (sq_sqrt hx0.le).symm
  have hend : p * R a + q * R b ≤ M * sqrt x := calc
    _ ≤ p * (M * sqrt a) + q * (M * sqrt b) :=
      add_le_add (mul_le_mul_of_nonneg_left hRa hp) (mul_le_mul_of_nonneg_left hRb hq)
    _ = M * (p * sqrt a + q * sqrt b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot hM
  have hquad : (u x - u a) * (u b - u x) ≤ (u b - u a) ^ 2 / 4 := by
    nlinarith only [sq_nonneg ((u x - u a) - (u b - u x))]
  have hden : 0 < 2 * u a * (1 + log a) := by positivity
  have hcurve : (u x - u a) * (u b - u x) / (2 * u a * (1 + log a)) ≤
      5 * sqrt x := by
    apply (div_le_iff₀ hden).2
    calc
      _ ≤ (u b - u a) ^ 2 / 4 := hquad
      _ ≤ (5 * sqrt a * (8 * u a * (1 + log a))) / 4 :=
        div_le_div_of_nonneg_right hcurvature (by norm_num)
      _ = (5 * sqrt a) * (2 * u a * (1 + log a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx'.1) (by norm_num)) hden.le
  refine max_le ?_ (by positivity)
  have hr := ramp_chord_sharp ha2 hab hx' hp hq hsum hcoord
  simpa only [add_mul] using hr.trans (add_le_add hend hcurve)

/-- On a partial fourth-power cell, the normalized endpoint maximum and a
curvature allowance of five control the weighted negative mass. -/
theorem quartic_mass_le_sharp {n : ℕ} (hn : 6 ≤ n) {c d : ℝ}
    (hc : (n : ℝ) ^ 4 ≤ c) (hcd : c ≤ d) (hd : d ≤ ((n : ℝ) + 1) ^ 4) :
    weightedNegativeMass psiErrorKernel c d ≤
      (d - c) / (n : ℝ) ^ 4 *
        (max (max (R ((n : ℝ) ^ 4)) 0 / (n : ℝ) ^ 2)
          (max (R (((n : ℝ) + 1) ^ 4)) 0 / ((n : ℝ) + 1) ^ 2) + 5) := by
  let a : ℝ := (n : ℝ) ^ 4
  let b : ℝ := ((n : ℝ) + 1) ^ 4
  let M := max (max (R a) 0 / (n : ℝ) ^ 2) (max (R b) 0 / ((n : ℝ) + 1) ^ 2)
  have hn' : 6 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hn']
  have ha2 : 2 ≤ a := Real.exp_one_gt_two.le.trans (quartic_cell_bounds hn').1
  have ha0 : 0 < a := by linarith only [ha2]
  have hdensity (x : ℝ) (hx : x ∈ Icc c d) : rampDensity x ≤ (M + 5) / a := by
    have hx' : x ∈ Icc a b := ⟨hc.trans hx.1, hx.2.trans hd⟩
    have hx1 : 1 < x := by linarith only [ha2, hx'.1]
    have hx0 : 0 < x := ha0.trans_le hx'.1
    have hR : max (R x) 0 ≤ (M + 5) * sqrt x := quartic_ramp_le_sharp hn hx'
    have hlogx := log_pos hx1
    have hratio : log x / (1 + log x) ≤ 1 :=
      (div_le_one (add_pos zero_lt_one hlogx)).2 (by linarith only)
    calc
      rampDensity x ≤ max (R x) 0 / (x * sqrt x) :=
        mul_le_of_le_one_left (div_nonneg (le_max_right _ _) (by positivity)) hratio
      _ ≤ (M + 5) * sqrt x / (x * sqrt x) :=
        div_le_div_of_nonneg_right hR (by positivity)
      _ = (M + 5) / x := mul_div_mul_right _ _ (sqrt_pos.2 hx0).ne'
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) ha0 hx'.1
  have hc2 : 2 ≤ c := ha2.trans hc
  have heq : weightedNegativeMass psiErrorKernel c d = ∫ x in c..d, rampDensity x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcd]
    intro x hx
    exact density_eq (hc2.trans hx.1)
  change weightedNegativeMass psiErrorKernel c d ≤ (d - c) / a * (M + 5)
  calc
    _ = ∫ x in c..d, rampDensity x := heq
    _ ≤ ∫ _ in c..d, (M + 5) / a := intervalIntegral.integral_mono_on hcd
      ((density_continuousOn hc2).intervalIntegrable_of_Icc hcd) intervalIntegrable_const hdensity
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end
end D5.S3.Weil.Mertens.RobinWeightedRamp

#print axioms D5.S3.Weil.Mertens.RobinWeightedRamp.ramp_chord_sharp
#print axioms D5.S3.Weil.Mertens.RobinWeightedRamp.quartic_mass_le_sharp
