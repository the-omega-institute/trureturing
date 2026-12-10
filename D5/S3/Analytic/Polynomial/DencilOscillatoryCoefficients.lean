/- GID: D5/S3/Analytic/Polynomial/DencilOscillatoryCoefficients
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Dencil oscillatory coefficients on the disk and real arc. -/

module

public import D5.S3.Analytic.Polynomial.DencilOscillatoryDisk
import all D5.S3.Analytic.Polynomial.DencilOscillatoryDisk
import all D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
import all D5.S3.Analytic.Polynomial.DencilSmoothDisk
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The radial beta moments bound the complex oscillatory coefficients, their removable quotients,
and their derivatives, and give a positive real cross coefficient at angle zero.
-/

open Set Filter MeasureTheory intervalIntegral Complex
open scoped ComplexConjugate Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

public noncomputable section

private theorem normalizedBetaG_conj_of_im_ne_zero (t : ℝ) (k : ℕ) {r : ℂ}
    (hr : r.im ≠ 0) : conj (normalizedBetaG t k r) = normalizedBetaG t k (conj r) := by
  simp only [normalizedBetaG, map_mul, map_inv₀, map_add, map_one, conj_ofReal, map_div₀]
  congr 2
  unfold complexBetaLeft
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y _
  have hs : (y : ℂ) + r ∈ slitPlane := mem_slitPlane_iff.mpr (.inr (by simpa using hr))
  have hp := conj_cpow ((y : ℂ) + r) (t : ℂ) (slitPlane_arg_ne_pi hs)
  simp only [conj_ofReal] at hp
  rw [map_mul, conj_ofReal, ← hp, map_add, conj_ofReal]

private theorem normalizedBetaH_conj (t : ℝ) (k : ℕ) {r : ℂ}
    (hr : 0 ≤ r.re ∨ r.im ≠ 0) : conj (normalizedBetaH t k r) = normalizedBetaH t k (conj r) := by
  simp only [normalizedBetaH, map_mul, map_inv₀, map_add, map_one, conj_ofReal, map_div₀]
  congr 2
  unfold complexBetaRight
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
  have hs : 1 + r * (y : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im, zero_add,
      mul_zero, sub_zero]
    exact hr.imp (fun h => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h hy.1.le))
      (fun h => mul_ne_zero h hy.1.ne')
  have hp := conj_cpow (1 + r * (y : ℂ)) ((-t : ℝ) : ℂ) (slitPlane_arg_ne_pi hs)
  simp only [conj_ofReal] at hp
  rw [map_mul, conj_ofReal, ← hp, map_add, map_mul, map_one, conj_ofReal]

private theorem betaRadialMoment_conj_of_im_ne_zero {f : ℂ → ℂ} {w : ℝ → ℝ}
    (hf : ∀ v : ℂ, v.im ≠ 0 → conj (f v) = f (conj v)) {r : ℂ} (hr : r.im ≠ 0) :
    conj (betaRadialMoment f r (fun s => (w s : ℂ))) =
        betaRadialMoment f (conj r) (fun s => (w s : ℂ)) := by
  unfold betaRadialMoment
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  rw [map_mul, conj_ofReal, hf _ (by simpa [mul_im] using mul_ne_zero hs.1.ne' hr),
    map_mul, conj_ofReal]

private theorem betaGRadial_conj_of_im_ne_zero (t : ℝ) (k : ℕ) {r : ℂ} (hr : r.im ≠ 0)
    (w : ℝ → ℝ) :
    conj (normalizedBetaGRadial t k r (fun s => (w s : ℂ))) =
      normalizedBetaGRadial t k (conj r) (fun s => (w s : ℂ)) := by
  change conj (r * betaRadialMoment (normalizedBetaG t k) r (fun s => (w s : ℂ))) = _
  rw [map_mul, betaRadialMoment_conj_of_im_ne_zero
    (fun _ => normalizedBetaG_conj_of_im_ne_zero t k) hr]
  rfl

private theorem betaHRadial_conj_of_im_ne_zero (t : ℝ) (k : ℕ) {r : ℂ} (hr : r.im ≠ 0)
    (w : ℝ → ℝ) :
    conj (normalizedBetaHRadial t k r (fun s => (w s : ℂ))) =
      normalizedBetaHRadial t k (conj r) (fun s => (w s : ℂ)) := by
  have h (v : ℂ) : normalizedBetaHRadial t k v (fun s => (w s : ℂ)) =
      ((k : ℂ) + 2) * betaRadialMoment (normalizedBetaH t k) v
        (fun s => ((w s * s ^ ((k : ℝ) + 1 + t) : ℝ) : ℂ)) := by
    simp only [normalizedBetaHRadial, betaRadialMoment, ofReal_mul]
  rw [h, map_mul, h, betaRadialMoment_conj_of_im_ne_zero
    (fun v hv => normalizedBetaH_conj t k (r := v) (.inr hv)) hr]
  simp only [map_add, map_natCast, map_ofNat]

private theorem complexBetaAngle_real_im (u : ℝ) : (complexBetaAngle (u : ℂ)).im = -Real.sin u := by
  rw [complexBetaAngle, ← ofReal_neg, exp_ofReal_mul_I]
  simp only [Real.cos_neg, ofReal_cos, Real.sin_neg, ofReal_neg, ofReal_sin, neg_mul,
    add_im, cos_ofReal_im, neg_im, mul_im, I_im, mul_one, sin_ofReal_im, I_re, mul_zero,
    add_zero, zero_add, neg_inj]
  rw [← ofReal_sin, ofReal_re]

/-- At interior real angles the cross coefficient and quadratic quotient
are the factors in `Q_div_eq_normalizedBetaCorrelation`. -/
theorem complexBetaOscillatory_real {t u : ℝ} {k : ℕ} (hu : 0 < u) (huπ : u < Real.pi) :
    let r := exp (-(u : ℂ) * I)
    let H₁ := normalizedBetaHRadial t k r (fun _ => 1)
    let H₂ := normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))
    let y := 1 + (t : ℂ) * normalizedBetaGRadial t k r (fun _ => 1)
    let b := 1 + (t : ℂ) * normalizedBetaGRadial t k r (fun s => 1 - (s : ℂ))
    complexBetaOscillatoryK t k (u : ℂ) = H₁ * conj b - H₂ * conj y ∧
    complexBetaOscillatoryJ t k (u : ℂ) = (((H₁ * conj H₂).im / Real.sin u : ℝ) : ℂ) := by
  dsimp only
  let r := complexBetaAngle (u : ℂ)
  have hr : r.im ≠ 0 := by
    rw [complexBetaAngle_real_im]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hu huπ).ne'
  have hG₁ := betaGRadial_conj_of_im_ne_zero t k hr (fun _ => 1)
  have hG₂ := betaGRadial_conj_of_im_ne_zero t k hr (fun s => 1 - s)
  have hH₁ := betaHRadial_conj_of_im_ne_zero t k hr (fun _ => 1)
  have hH₂ := betaHRadial_conj_of_im_ne_zero t k hr (fun s => 1 - s)
  simp only [ofReal_one, ofReal_sub] at hG₁ hG₂ hH₁ hH₂
  constructor
  · dsimp only [complexBetaOscillatoryK, complexBetaOscillatoryH]
    rw [← conj_complexBetaAngle, ← hG₁, ← hG₂]
    simp only [map_add, map_mul, map_one, conj_ofReal]
    rfl
  · rw [betaOscillatoryJ_eq_quotient t k (ofReal_ne_zero.mpr hu.ne'), betaQuadraticNumerator]
    dsimp only [complexBetaOscillatoryH]
    rw [← conj_complexBetaAngle, ← hH₁, ← hH₂, ofReal_div, ofReal_sin]
    congr 1
    let a := normalizedBetaHRadial t k r (fun _ => 1)
    let b := normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))
    change (a * conj b - conj a * b) / (2 * I) = ↑(a * conj b).im
    have he : a * conj b - conj a * b = (2 * I) * ↑(a * conj b).im := by
      apply Complex.ext
      · simp [mul_re, mul_im]
      · simp [mul_re, mul_im]
        ring
    rw [he]
    field_simp [I_ne_zero]

private theorem norm_complexBetaAngle_real (u : ℝ) : ‖complexBetaAngle (u : ℂ)‖ = 1 :=
  betaAngle_norm u

private theorem radial_denominator_of_real_angle_strong {u : ℝ} (hc : |Real.cos u| ≤ 3 / 4)
    (a : ℝ) : (661 / 1000 : ℝ) ≤ ‖1 + complexBetaAngle (u : ℂ) * (a : ℂ)‖ := by
  let r := complexBetaAngle (u : ℂ)
  have hr : r.re = Real.cos u := betaAngle_re u
  have hcs : (Real.cos u) ^ 2 ≤ (3 / 4) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  have hq : ‖1 + r * (a : ℂ)‖ ^ 2 = 1 + 2 * a * r.re + a ^ 2 := by
    have hN : ‖r‖ ^ 2 = 1 := by rw [norm_complexBetaAngle_real]; norm_num
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im,
      ofReal_re, ofReal_im, mul_re, mul_im, mul_zero, sub_zero, zero_add] at hN ⊢
    linear_combination a ^ 2 * hN
  change (661 / 1000 : ℝ) ^ 2 ≤ ‖1 + r * (a : ℂ)‖ ^ 2
  rw [hq, hr]
  nlinarith only [hcs, sq_nonneg (a + Real.cos u)]

private theorem radial_denominator_of_real_angle {u : ℝ} (hc : |Real.cos u| ≤ 3 / 4)
    (a : ℝ) : (33 / 50 : ℝ) ≤ ‖1 + complexBetaAngle (u : ℂ) * (a : ℂ)‖ := (by norm_num : (33/50 : ℝ) ≤ 661/1000).trans (radial_denominator_of_real_angle_strong hc a)

private theorem norm_oscillatoryH_radial_real {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) (hc : |Real.cos u| ≤ 3 / 4) (s : ℝ) :
    ‖normalizedBetaH t k ((s : ℂ) * complexBetaAngle (u : ℂ))‖ ≤ 23 / 10 := by
  refine (norm_normalizedBetaH_le_of_denominator ht ht₁ k (B := 33 / 50)
    (by norm_num) (by norm_num) (fun y _ => ?_)).trans (by norm_num)
  have he : (s : ℂ) * complexBetaAngle (u : ℂ) * (y : ℂ) =
      complexBetaAngle (u : ℂ) * ((s * y : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  exact radial_denominator_of_real_angle hc _

private theorem norm_oscillatoryG_radial_real_of_bound {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {E G : ℝ}
    (he : (1 - t) / (k : ℝ) ≤ E)
    (hG₀ : 1 + E ≤ G)
    (hG₁ : (1 : ℝ) / (661 / 1000) + E * (1 / (661 / 1000) ^ 2) ≤ G) (hsin : Real.sin u ≠ 0) (hc : |Real.cos u| ≤ 3 / 4)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖normalizedBetaG t k ((s : ℂ) * complexBetaAngle (u : ℂ))‖ ≤ G := by
  have hk₀ := hk
  have hE : 0 ≤ E := (by positivity : 0 ≤ (1-t)/(k:ℝ)).trans he
  rcases hs.1.eq_or_lt with h | h
  · have hs₀ : s = 0 := h.symm
    rw [hs₀, ofReal_zero, zero_mul]
    exact (norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀ (z := 0) (by simp)).trans (by linarith only [he, hG₀])
  · have hslit : (s : ℂ) * complexBetaAngle (u : ℂ) ∈ slitPlane := by
      refine mem_slitPlane_iff.mpr (.inr ?_)
      simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, complexBetaAngle_real_im]
      exact mul_ne_zero h.ne' (neg_ne_zero.mpr hsin)
    have hden := radial_denominator_of_real_angle_strong hc s
    rw [mul_comm] at hden
    have hG := norm_normalizedBetaG_le_of_denominator ht ht₁ hk₀ hslit
      (B := 661 / 1000) (by norm_num) (by norm_num) hden
    rw [norm_mul, norm_complexBetaAngle_real, norm_real, Real.norm_of_nonneg hs.1, mul_one] at hG
    refine hG.trans ?_
    calc
      _ ≤ (1 : ℝ) / (661 / 1000) + (E) * (1 / (661 / 1000) ^ 2) := by
        gcongr
        exact hs.2
      _ ≤ _ := hG₁

private theorem norm_oscillatoryG_radial_real {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 65 ≤ k) (hsin : Real.sin u ≠ 0) (hc : |Real.cos u| ≤ 3 / 4)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖normalizedBetaG t k ((s : ℂ) * complexBetaAngle (u : ℂ))‖ ≤ 155 / 100 := by
  have hkR : (65 : ℝ) ≤ k := by exact_mod_cast hk
  exact norm_oscillatoryG_radial_real_of_bound ht ht₁ (by omega) (E := 1/65)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by norm_num) (by norm_num) hsin hc hs

private theorem norm_oscillatoryG_radial_real_ge_61 {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) (hsin : Real.sin u ≠ 0) (hc : |Real.cos u| ≤ 3 / 4)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖normalizedBetaG t k ((s : ℂ) * complexBetaAngle (u : ℂ))‖ ≤ 156 / 100 := by
  have hkR : (59 : ℝ) ≤ k := by exact_mod_cast hk
  exact norm_oscillatoryG_radial_real_of_bound ht ht₁ (by omega) (E := 1/59)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by norm_num) (by norm_num) hsin hc hs

private theorem abs_smooth_error_le_on_middle_arc_of_bound {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) {G B₀ : ℝ}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ‖normalizedBetaG t k ((s : ℂ) * complexBetaAngle (u : ℂ))‖ ≤ G)
    (hB₀ : 0 ≤ B₀)
    (hbudget : (23/10 : ℝ) / 3 + (23/10) / 2 * (G / 2) + (152/100) * ((23/10) / 6) +
      (152/400 + 1/6) * (23/10) ≤ B₀ * (33/50)) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤ B₀ * ((1 - t) / k) := by
  let r := complexBetaAngle (u : ℂ)
  let J := fun f => betaRadialMoment f r (fun _ => 1)
  let W := fun f => betaRadialMoment f r (fun s => 1 - (s : ℂ))
  let T := fun f => betaRadialMoment f r (fun s => (s : ℂ))
  let g := normalizedBetaG t k
  let L := limitingBetaG t
  let η := normalizedBetaError t k
  let d : ℂ := betaD t k
  let e := (1 - t) / (k : ℝ)
  let b : ℝ := 23 / 10
  have hk₀ : 0 < k := by omega
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hδ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have hs' : 33 / 50 ≤ Real.sin u := by
    have hcs : Real.cos u ^ 2 ≤ (3 / 4) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 33 / 50 + Real.sin u by positivity)
    nlinarith only [hcs, hsq, Real.sin_sq_add_cos_sq u]
  have hr : r.im ≠ 0 := by
    dsimp [r]
    rw [complexBetaAngle_real_im]
    exact neg_ne_zero.mpr hs.ne'
  have hUnit : ‖r‖ = 1 := norm_complexBetaAngle_real u
  have hslit (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ((s : ℂ) * r).re ∨ ((s : ℂ) * r).im ≠ 0 := by
    rcases hs.eq_or_lt with h | h
    · simp [← h]
    · exact .inr (by simpa [mul_im] using mul_ne_zero h.ne' hr)
  have hden (s : ℝ) : (33 / 50 : ℝ) ≤ ‖1 + (s : ℂ) * r‖ := by
    rw [mul_comm]
    exact radial_denominator_of_real_angle hc s
  have hden' (s a : ℝ) : (33 / 50 : ℝ) ≤ ‖1 + (s : ℂ) * r * (a : ℂ)‖ := by
    rw [mul_right_comm, ← ofReal_mul]
    exact hden (s * a)
  have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖(s : ℂ) * r‖ = s := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs, hUnit, mul_one]
  have hη (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖η ((s : ℂ) * r)‖ ≤ b * e * s := by
    have h := norm_normalizedBetaError_le_of_radial_denominator ht ht₁ hk₀ (hslit s hs.1)
      (by norm_num) (by norm_num) (fun a _ => hden' s a)
    rw [hnorm s hs.1] at h
    refine h.trans ?_
    change e * (s / ‖1 + (s : ℂ) * r‖ / (33 / 50)) ≤ b * e * s
    calc
      _ ≤ e * (s / (33 / 50) / (33 / 50)) := by
        gcongr
        · exact hs.1
        · exact hden s
      _ = (1 / (33 / 50 : ℝ) ^ 2) * e * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num [b]) he) hs.1
  have hprofile (p s : ℝ) (hp : -2 ≤ p) (hp₀ : p ≤ 0) :
      ‖(1 + (s : ℂ) * r) ^ (p : ℂ)‖ ≤ (33 / 50 : ℝ) ^ p := by
    rw [norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (hden s) hp₀
  have hL (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) : ‖L ((s : ℂ) * r)‖ ≤ 152 / 100 := by
    refine (hprofile (t - 1) s (by linarith) (by linarith)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (33 / 50 : ℝ))
      (by norm_num) (show (-1 : ℝ) ≤ t - 1 by linarith)).trans ?_
    rw [Real.rpow_neg_one]
    norm_num
  have hLd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖L ((s : ℂ) * r) - 1‖ ≤ (b * (1 - t)) * s := by
    have hPr := radial_cpow_primitive (hslit s hs.1) (t - 1)
    change _ = L ((s : ℂ) * r) - 1 at hPr
    rw [← hPr, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr ht₁), neg_sub, hnorm s hs.1]
    have hM :
        ‖betaRadialMoment (limitingBetaG (t - 1)) ((s : ℂ) * r) (fun _ => 1)‖ ≤ b := by
      apply (norm_radial_moment_le (w := fun _ => 1) (B := fun _ => b)
        continuous_const continuous_const (by simp) ?_).trans_eq (by simp)
      intro v _
      unfold limitingBetaG
      rw [← mul_assoc, ← ofReal_mul]
      refine (hprofile (t - 1 - 1) (v * s) (by linarith) (by linarith)).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (33 / 50 : ℝ))
        (by norm_num) (show (-2 : ℝ) ≤ t - 1 - 1 by linarith)).trans ?_
      rw [Real.rpow_neg (by norm_num : 0 ≤ (33 / 50 : ℝ))]
      norm_num [b]
    calc
      _ ≤ (1 - t) * s * b := mul_le_mul_of_nonneg_left hM (mul_nonneg hδ hs.1)
      _ = _ := by ring
  obtain ⟨hJL, _, hCenter⟩ := norm_limiting_moments_of_bounds (.inr hr) hL hLd
  have hw : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
  have hw₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have he' : Continuous (fun s : ℝ => b * e * s) := continuous_id.const_mul _
  have hJη : ‖J η‖ ≤ b * e / 2 := by
    have h := norm_radial_moment_le (w := fun _ => 1) continuous_const he' (by simp) hη
    simp only [one_mul] at h
    rw [show (∫ s : ℝ in 0..1, b * e * s) = b * e * (∫ s : ℝ in 0..1, s) from
      intervalIntegral.integral_const_mul (b * e) id, integral_id] at h
    exact h.trans_eq (by norm_num; ring)
  have hWη : ‖W η‖ ≤ b * e / 6 := by
    have h := norm_radial_moment_le hw he' hw₀ hη
    rw [show (fun s : ℝ => (1 - s) * (b * e * s)) = fun s => (b * e) * (s - s ^ 2) by
          funext s
          ring, intervalIntegral.integral_const_mul] at h
    have hInt : (∫ s : ℝ in 0..1, s - s ^ 2) = 1 / 6 := by
      rw [intervalIntegral.integral_sub
        (f := fun s : ℝ => s) (g := fun s : ℝ => s ^ 2)
        (continuous_id.intervalIntegrable (μ := volume) 0 1)
        ((continuous_id.pow 2).intervalIntegrable (μ := volume) 0 1), integral_id, integral_pow]
      norm_num
    rw [hInt] at h
    norm_num at h
    simpa only [W, ofReal_sub, ofReal_one] using h.trans_eq (by ring)
  have hTη : ‖T η‖ ≤ b * e / 3 := by
    have h := norm_radial_moment_le (w := fun s => s) continuous_id he' (fun _ hs => hs.1) hη
    rw [show (fun s : ℝ => s * (b * e * s)) = fun s => (b * e) * s ^ 2 by
          funext s
          ring, intervalIntegral.integral_const_mul, integral_pow] at h
    norm_num at h
    exact h.trans_eq (by ring)
  have hWg : ‖W g‖ ≤ G / 2 := by
    have h := norm_radial_moment_le hw (continuous_const (y := G)) hw₀
      hG
    rw [intervalIntegral.integral_mul_const, integral_one_sub_unit] at h
    simpa only [W, ofReal_sub, ofReal_one, mul_comm, div_eq_mul_inv, one_mul] using h
  have hEInt := radial_error_integrable_of_bound ht ht₁ (.inr hr) (exp_ne_zero _)
    (B := b * e) (fun s hsv => (hη s (Ioo_subset_Icc_self hsv)).trans
      (mul_le_of_le_one_right (by positivity) hsv.2.le))
  have hExact := smooth_error_eq_of_radial_integrable ht ht₁ hs.ne' (.inr hr) hEInt
  let A := r * T η
  let B := J η * conj (W g)
  let E := d * J L * conj (W η)
  let F := (t : ℂ) * d * (d - 1) * (J L * conj (W L) - (1 / 2 : ℂ))
  have hd : ‖d‖ ≤ 1 := by
    dsimp [d]
    rw [norm_real, Real.norm_of_nonneg (by unfold betaD; positivity)]
    exact (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hA : ‖A‖ ≤ b * e / 3 := by simpa [A, hUnit] using hTη
  have hB : ‖B‖ ≤ (b * e / 2) * (G / 2) := by
    simp only [B, norm_mul, norm_conj]
    gcongr
  have hE : ‖E‖ ≤ (152 / 100) * (b * e / 6) := by
    simp only [E, norm_mul, norm_conj]
    have h := mul_le_mul hd hJL (norm_nonneg _) zero_le_one
    rw [one_mul] at h
    exact mul_le_mul h hWη (norm_nonneg _) (by norm_num)
  have hF : ‖F‖ ≤ (152 / 400 + 1 / 6) * b * e := by
    dsimp only [F]
    rw [norm_mul]
    calc
      _ ≤ (1 / (k : ℝ)) * ((152 / 100 / 4 + 1 / 6) * (b * (1 - t))) :=
        mul_le_mul (betaD_sub_one_bound ht ht₁ hk₀) hCenter (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [e]; ring
  have hIm :
      (A + (t : ℂ) * (B + E) + (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im =
        (A + (t : ℂ) * (B + E) + F).im := by
    have hReal : ((t : ℂ) * d * (d - 1) * (1 / 2 : ℂ)).im = 0 := by
      dsimp only [d]
      have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hh, ← ofReal_one, ← ofReal_sub, ← ofReal_mul, ← ofReal_mul,
        ← ofReal_mul, ofReal_im]
    rw [show (t : ℂ) * d * (d - 1) * (J L * conj (W L)) =
      F + (t : ℂ) * d * (d - 1) * (1 / 2 : ℂ) by dsimp only [F]; ring,
      ← add_assoc, add_im, hReal, add_zero]
  change _ = Neg.neg (A + (t : ℂ) * (B + E) +
    (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im / Real.sin u at hExact
  rw [hExact, hIm, abs_div, abs_neg, abs_of_pos hs]
  apply (div_le_iff₀ hs).mpr
  have hProd : ‖(t : ℂ) * (B + E)‖ ≤ ‖B‖ + ‖E‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht₁.le).trans (norm_add_le _ _)
  have hAB : ‖A + (t : ℂ) * (B + E)‖ ≤ ‖A‖ + (‖B‖ + ‖E‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl hProd)
  have hBound := (abs_im_le_norm (A + (t : ℂ) * (B + E) + F)).trans
    ((norm_add_le _ _).trans (add_le_add hAB le_rfl))
  change _ ≤ B₀ * e * Real.sin u
  dsimp only [b] at hA hB hE hF
  have hbudgetE := mul_le_mul_of_nonneg_right hbudget he
  linarith only [hBound, hA, hB, hE, hF, he, hbudgetE,
    mul_le_mul_of_nonneg_left hs' (mul_nonneg hB₀ he)]

private theorem abs_smooth_error_le_on_middle_arc_of_degree {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 65 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤ (53 / 10) * ((1 - t) / k) := by
  exact abs_smooth_error_le_on_middle_arc_of_bound ht ht₁ (by omega : 59 ≤ k) hu huπ hc
    (G := 155/100) (fun s hs => norm_oscillatoryG_radial_real ht ht₁ hk
      (Real.sin_pos_of_pos_of_lt_pi hu huπ).ne' hc hs) (by norm_num) (by norm_num)

private theorem abs_smooth_error_le_on_middle_arc_ge_61 {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤ (531 / 100) * ((1 - t) / k) := by
  exact abs_smooth_error_le_on_middle_arc_of_bound ht ht₁ hk hu huπ hc
    (G := 156/100) (fun s hs => norm_oscillatoryG_radial_real_ge_61 ht ht₁ hk
      (Real.sin_pos_of_pos_of_lt_pi hu huπ).ne' hc hs) (by norm_num) (by norm_num)

private theorem abs_smooth_error_le_on_middle_arc {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 111 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u)| ≤ (53 / 10) * ((1 - t) / k) :=
  abs_smooth_error_le_on_middle_arc_of_degree ht ht₁ (by omega : 65 ≤ k) hu huπ hc

private theorem oscillatory_real_arc_bounds {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    ‖(complexBetaOscillatoryH t k (u : ℂ)).1‖ ≤ 23 / 10 ∧
    ‖(complexBetaOscillatoryH t k (u : ℂ)).2‖ ≤ (23 / 10) / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryK t k (u : ℂ)‖ < 42 / 10 ∧
    ‖complexBetaOscillatoryJ t k (u : ℂ)‖ < (82 / 10) / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryL t k (u : ℂ)‖ < 13 := by
  let n : ℝ := (k : ℝ) + 2
  have hkR : (59 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 < n := by unfold n; positivity
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have hsin : 13 / 20 < Real.sin u := by
    have hcs : Real.cos u ^ 2 ≤ (3 / 4) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 13 / 20 + Real.sin u by positivity)
    nlinarith only [hcs, hsq, Real.sin_sq_add_cos_sq u]
  have hG (s : ℝ) (h : s ∈ Icc (0 : ℝ) 1) :
      ‖normalizedBetaG t k ((s : ℂ) * complexBetaAngle (-(u : ℂ)))‖ ≤ 156 / 100 := by
    rw [← ofReal_neg]
    exact norm_oscillatoryG_radial_real_ge_61 ht ht₁ hk (by simpa [Real.sin_neg] using hs.ne')
      (by simpa [Real.cos_neg] using hc) h
  have h := norm_betaOscillatory_coefficients ht ht₁ (k := k) (z := (u : ℂ)) (B := 23 / 10)
    (G := 156 / 100) (R := 1) (by norm_num) (by norm_num)
    (by rw [← ofReal_neg, norm_complexBetaAngle_real])
    (fun s _ => norm_oscillatoryH_radial_real ht ht₁ k hc s) hG
  have hHNeg : ‖(complexBetaOscillatoryH t k (-(u : ℂ))).1‖ ≤ 23 / 10 ∧
      ‖(complexBetaOscillatoryH t k (-(u : ℂ))).2‖ ≤ (23 / 10) / n := by
    exact norm_betaHRadial_le ht k (by norm_num) (fun s _ => by
      rw [← ofReal_neg]
      exact norm_oscillatoryH_radial_real ht ht₁ k (by simpa [Real.cos_neg] using hc) s)
  have hK : ‖complexBetaOscillatoryK t k (u : ℂ)‖ < 42 / 10 := by
    refine h.2.2.trans_lt ?_
    have hInv : (23 / 10) / n ≤ (23 / 10) / 61 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by unfold n; linarith)
    change (23 / 10) * (1 + 1 * ((156 / 100) / 2)) + (23 / 10) / n * (1 + 1 * (156 / 100)) < _
    linarith
  refine ⟨h.1, h.2.1, hK, ?_, ?_⟩
  · have hN := norm_betaQuadraticNumerator_le (by norm_num) h.1 h.2.1 hHNeg.1 hHNeg.2
    rw [betaOscillatoryJ_eq_quotient t k (ofReal_ne_zero.mpr hu.ne'), norm_div,
      ← ofReal_sin, norm_real, Real.norm_of_nonneg hs.le]
    apply (div_lt_iff₀ hs).mpr
    refine hN.trans_lt ?_
    change ((23 / 10) ^ 2) / n < ((82 / 10) / n) * Real.sin u
    field_simp
    linarith
  · have hK₀ := (norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk (z := 0) (by simp)).2.2
    rw [complexBetaOscillatoryL, dslope_div_sin_eq_quotient _ (ofReal_ne_zero.mpr hu.ne'),
      norm_div, ← ofReal_sin, norm_real, Real.norm_of_nonneg hs.le]
    apply (div_lt_iff₀ hs).mpr
    exact (norm_sub_le _ _).trans_lt (by linarith)

private theorem normalizedBetaH_ofReal_lower {t s : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ c : ℝ, normalizedBetaH t k (s : ℂ) = (c : ℂ) ∧ betaD t k / 4 ≤ c := by
  let w (y : ℝ) := y ^ k * (1 - y) ^ t
  let f (y : ℝ) := w y * (1 + s * y) ^ (-t)
  let M := realBetaIntegral ((k : ℝ) + 1) (1 + t)
  have hM : 0 < M := by
    unfold M
    rw [realBetaIntegral_eq_gamma (by positivity) (by positivity)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity))
  have hmass : (∫ y : ℝ in 0..1, w y) = M := by
    simp [w, M, realBetaIntegral, Real.rpow_natCast, add_comm 1 t]
  have hf : complexBetaRight t k (s : ℂ) = ((∫ y in 0..1, f y : ℝ) : ℂ) := by
    rw [complexBetaRight, ← intervalIntegral.integral_ofReal]
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    dsimp only
    have hs₀ := hs.1
    have hy₀ := hy.1.le
    rw [show 1 + (s : ℂ) * (y : ℂ) = ((1 + s * y : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 1 + s * y)]
    simp only [f, w, ofReal_mul]
  have hI : M / 2 ≤ ∫ y in 0..1, f y := by
    have hw : Continuous w :=
      (continuous_id.pow k).mul ((Real.continuous_rpow_const ht.le).comp
        (continuous_const.sub continuous_id))
    have hb : ContinuousOn (fun y : ℝ => 1 + s * y) (Icc 0 1) := by fun_prop
    have hfi : ContinuousOn f (Icc 0 1) :=
      hw.continuousOn.mul (hb.rpow_const (fun y hy => .inl
        (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1 hy.1)))))
    rw [← hmass, div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hw.mul_const _).intervalIntegrable 0 1)
      (hfi.intervalIntegrable_of_Icc zero_le_one)
    intro y hy
    have h₁ : 1 ≤ 1 + s * y := by have := mul_nonneg hs.1 hy.1; linarith
    have h₂ : 1 + s * y ≤ 2 := by nlinarith [mul_le_mul hs.2 hy.2 hy.1 zero_le_one]
    have hp : (2 : ℝ)⁻¹ ≤ (1 + s * y) ^ (-t) := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -1 ≤ -t)).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) h₂ (by linarith))
    exact mul_le_mul_of_nonneg_left hp
      (mul_nonneg (pow_nonneg hy.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _))
  use betaD t k * (1 + s)⁻¹ * ((∫ y in 0..1, f y) / M)
  constructor
  · rw [normalizedBetaH, hf]
    push_cast
    rfl
  · have hd : 0 ≤ betaD t k := by unfold betaD; positivity
    have hs' : (2 : ℝ)⁻¹ ≤ (1 + s)⁻¹ := inv_anti₀ (by linarith [hs.1]) (by linarith [hs.2])
    have hI' : 1 / 2 ≤ (∫ y in 0..1, f y) / M := (le_div_iff₀ hM).mpr (by linarith)
    calc
      _ = betaD t k * (2 : ℝ)⁻¹ * (1 / 2) := by ring
      _ ≤ _ := by gcongr

private theorem normalizedBetaG_ofReal_nonneg {t s : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (k : ℕ) (hs : 0 ≤ s) : 0 ≤ (normalizedBetaG t k (s : ℂ)).re := by
  let F (y : ℝ) := y ^ k * (1 - y) ^ (-t) * (y + s) ^ t
  have h : complexBetaLeft t k (s : ℂ) = ((∫ y in (0 : ℝ)..1, F y : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, complexBetaLeft]
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    have hyS : 0 ≤ y + s := add_nonneg hy.1.le hs
    simp only [F, ofReal_mul, ofReal_cpow hyS, ofReal_add]
  have hM : 0 < realBetaIntegral ((k : ℝ) + 1 + t) (1 - t) := by
    rw [realBetaIntegral_eq_gamma (by positivity) (by linarith)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by positivity))
  have hI : 0 ≤ ∫ y in (0 : ℝ)..1, F y := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro y hy
    exact mul_nonneg (mul_nonneg (pow_nonneg hy.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _))
      (Real.rpow_nonneg (add_nonneg hy.1 hs) _)
  rw [normalizedBetaG, h, show 1 + (s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_inv, ← ofReal_div, ← ofReal_mul, ← ofReal_mul, ofReal_re]
  unfold betaD
  positivity

private theorem oscillatoryK_zero_bounds {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) :
    (complexBetaOscillatoryK t k 0).im = 0 ∧ 207 / 1000 < (complexBetaOscillatoryK t k 0).re ∧
      (111 ≤ k → 7 / 32 < (complexBetaOscillatoryK t k 0).re) := by
  let n : ℝ := (k : ℝ) + 2
  let p : ℝ := (k : ℝ) + 1 + t
  let d := betaD t k
  let h := normalizedBetaH t k
  let g := normalizedBetaG t k
  have hd : 0 ≤ d := by unfold d betaD; positivity
  have hkR : (59 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 61 ≤ n := by unfold n; linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hH {w : ℝ → ℝ} :
      normalizedBetaHRadial t k 1 (fun s => (w s : ℂ)) =
        ((n * ∫ s in (0 : ℝ)..1, (w s * s ^ p) * (h (s : ℂ)).re : ℝ) : ℂ) := by
    rw [ofReal_mul, ← intervalIntegral.integral_ofReal]
    have hnC : (n : ℂ) = (k : ℂ) + 2 := by simp [n]
    rw [hnC, normalizedBetaHRadial]
    congr 1
    apply integral_congr_Ioo_of_le zero_le_one
    intro s hs
    obtain ⟨c, hc, _⟩ := normalizedBetaH_ofReal_lower ht ht₁ k ⟨hs.1.le, hs.2.le⟩
    simp [p, h, hc]
  have hG {w : ℝ → ℝ} :
      1 + (t : ℂ) * normalizedBetaGRadial t k 1 (fun s => (w s : ℂ)) =
        ((1 + t * ∫ s in (0 : ℝ)..1, w s * (g (s : ℂ)).re : ℝ) : ℂ) := by
    simp only [normalizedBetaGRadial, one_mul, ofReal_add, ofReal_one, ofReal_mul]
    congr 2
    rw [← intervalIntegral.integral_ofReal]
    apply integral_congr_Ioo_of_le zero_le_one
    intro s hs
    obtain ⟨a, ha⟩ := normalizedBetaG_real t k hs.1.le
    simp [g, ha]
  let H₁ := n * ∫ s in (0 : ℝ)..1, ((1 : ℝ) * s ^ p) * (h (s : ℂ)).re
  let H₂ := n * ∫ s in (0 : ℝ)..1, ((1 - s) * s ^ p) * (h (s : ℂ)).re
  let y := 1 + t * ∫ s in (0 : ℝ)..1, (1 : ℝ) * (g (s : ℂ)).re
  let b := 1 + t * ∫ s in (0 : ℝ)..1, (1 - s) * (g (s : ℂ)).re
  have hH₁ : normalizedBetaHRadial t k 1 (fun _ => 1) = (H₁ : ℂ) := by
    simpa only [H₁, ofReal_one] using (hH (w := fun _ => 1))
  have hH₂ : normalizedBetaHRadial t k 1 (fun s => 1 - (s : ℂ)) = (H₂ : ℂ) := by
    simpa only [H₂, ofReal_sub, ofReal_one] using (hH (w := fun s => 1 - s))
  have hy : 1 + (t : ℂ) * normalizedBetaGRadial t k 1 (fun _ => 1) = (y : ℂ) := by
    simpa only [y, ofReal_one] using (hG (w := fun _ => 1))
  have hb : 1 + (t : ℂ) * normalizedBetaGRadial t k 1 (fun s => 1 - (s : ℂ)) = (b : ℂ) := by
    simpa only [b, ofReal_sub, ofReal_one] using (hG (w := fun s => 1 - s))
  have hb₁ : 1 ≤ b := by
    have hI : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * (g (s : ℂ)).re :=
      intervalIntegral.integral_nonneg zero_le_one (fun s hs =>
        mul_nonneg (sub_nonneg.mpr hs.2) (normalizedBetaG_ofReal_nonneg ht ht₁ k hs.1))
    exact le_add_of_nonneg_right (mul_nonneg ht.le hI)
  have hy_bound : |y| ≤ 21 / 10 := by
    have hy' := (norm_betaGRadial_le (t := t) (k := k) (r := 1) (B := 60 / 59)
      (fun s hs => by
        simp only [mul_one]
        have hk₀ : 0 < k := by omega
        have h := norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀
          (z := (s : ℂ)) (by simpa using hs.1)
        exact h.trans (by
          have hε : (1 - t) / (k : ℝ) ≤ 1 / 59 :=
            (div_le_iff₀ (by positivity)).mpr (by linarith)
          linarith))).1
    rw [norm_one, one_mul] at hy'
    have hY := norm_add_le (1 : ℂ) ((t : ℂ) * normalizedBetaGRadial t k 1 (fun _ => 1))
    rw [hy, norm_real, Real.norm_eq_abs, norm_one, norm_mul, norm_real,
      Real.norm_of_nonneg ht.le] at hY
    have hprod := mul_le_of_le_one_left
      (norm_nonneg (normalizedBetaGRadial t k 1 (fun _ => 1))) ht₁.le
    linarith
  have hH₂' : |H₂| ≤ 1 / n := by
    have hs := (norm_complexBetaOscillatoryCoefficients_disk ht ht₁ hk (z := 0) (by simp)).2.1
    simpa only [complexBetaOscillatoryH, complexBetaAngle, neg_zero, zero_mul, exp_zero,
      hH₂, norm_real, Real.norm_eq_abs] using hs
  have hH₁' : (d / 4) * (n / (p + 1)) ≤ H₁ := by
    have hI : (∫ s in (0 : ℝ)..1, (d / 4) * s ^ p) ≤
        ∫ s in (0 : ℝ)..1, 1 * s ^ p * (h (s : ℂ)).re := by
      have hw : Continuous (fun s : ℝ => s ^ p) := Real.continuous_rpow_const hp
      have hcont : ContinuousOn (fun s : ℝ => (h (s : ℂ)).re) (Ioo 0 1) := by
        intro s hs
        have hc := (differentiableAt_normalizedBetaH ht k (z := (s : ℂ))
          (by simpa using hs.1)).continuousAt
        have hre := continuous_re.continuousAt.comp (hc.comp continuous_ofReal.continuousAt)
        exact hre.continuousWithinAt
      have hInt : IntervalIntegrable (fun s : ℝ => 1 * s ^ p * (h (s : ℂ)).re) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        have hwInt := hw.intervalIntegrable (μ := volume) 0 1
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hwInt
        apply hwInt.mono' (((continuousOn_const.mul hw.continuousOn).mul hcont).aestronglyMeasurable
          measurableSet_Ioo)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
        have hS := norm_normalizedBetaH_le_one ht ht₁ k (r := (s : ℂ)) (by simpa using hs.1.le)
        have hre := (abs_re_le_norm (h (s : ℂ))).trans hS
        change ‖1 * s ^ p * (h (s : ℂ)).re‖ ≤ s ^ p
        rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _) hre
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((hw.const_mul _).intervalIntegrable 0 1) hInt
      intro s hs
      obtain ⟨c, hc, hdc⟩ := normalizedBetaH_ofReal_lower ht ht₁ k ⟨hs.1.le, hs.2.le⟩
      simpa only [h, hc, ofReal_re, one_mul, mul_comm (d / 4)] using
        mul_le_mul_of_nonneg_left hdc (Real.rpow_nonneg hs.1.le p)
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p)),
      Real.zero_rpow (by positivity : p + 1 ≠ 0), Real.one_rpow, sub_zero] at hI
    have hmul := mul_le_mul_of_nonneg_left hI (by linarith : 0 ≤ n)
    linarith only [hmul, show n * (d / 4 * (1 / (p + 1))) = d / 4 * (n / (p + 1)) by ring]
  have hK : complexBetaOscillatoryK t k 0 = ((H₁ * b - H₂ * y : ℝ) : ℂ) := by
    dsimp only [complexBetaOscillatoryK, complexBetaOscillatoryH]
    simp only [complexBetaAngle, neg_zero, zero_mul, exp_zero, hH₁, hH₂, hy, hb,
      ofReal_sub, ofReal_mul]
  rw [hK, ofReal_im, ofReal_re]
  refine ⟨rfl, ?_⟩
  have hH₁₀ : 0 ≤ H₁ := (by positivity : 0 ≤ (d / 4) * (n / (p + 1))).trans hH₁'
  have hA := le_mul_of_one_le_right hH₁₀ hb₁
  have hB : H₂ * y ≤ (1 / n) * (21 / 10) := by
    calc
      _ ≤ |H₂ * y| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; gcongr
  have estimates {q : ℝ} (hq : q ≤ (n - 1) / n) (hmq : q ≤ n / (p + 1))
      (hq₀ : 0 ≤ q) : q / 4 * q - (21 / 10) / n ≤ H₁ * b - H₂ * y := by
    have hd' : q ≤ d := by
      have heq : n - 1 = (k : ℝ) + 1 := by dsimp [n]; ring
      rw [heq] at hq
      exact hq.trans (beta_normalizer_bounds t ht ht₁ k).1.le
    have hC : q / 4 * q ≤ d / 4 * (n / (p + 1)) := by gcongr
    have heq : (21 / 10 : ℝ) / n = (1 / n) * (21 / 10) := by ring
    rw [heq]
    linarith only [hC, hH₁', hA, hB]
  constructor
  · have h := estimates (q := 60 / 61) (by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith) (by
      apply (le_div_iff₀ (by positivity)).mpr
      dsimp [p, n] at *
      linarith) (by norm_num)
    have hInv : (21 / 10 : ℝ) / n ≤ (21 / 10) / 61 := by gcongr
    linarith only [h, hInv]
  · intro hk'
    have hn' : 113 ≤ n := by
      have h : (111 : ℝ) ≤ k := by exact_mod_cast hk'
      dsimp [n]
      linarith
    have h := estimates (q := 99 / 100) (by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith) (by
      apply (le_div_iff₀ (by positivity)).mpr
      dsimp [p, n] at *
      linarith) (by norm_num)
    have hInv : (21 / 10 : ℝ) / n ≤ (21 / 10) / 113 := by gcongr
    linarith only [h, hInv]

private theorem oscillatoryK_zero_bound {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 111 ≤ k) :
    (complexBetaOscillatoryK t k 0).im = 0 ∧ 7 / 32 < (complexBetaOscillatoryK t k 0).re :=
  let h := oscillatoryK_zero_bounds ht ht₁ (show 59 ≤ k by omega)
  ⟨h.1, h.2.2 hk⟩

/-- The removable cross and quadratic quotients obey the reviewed unit disk bounds. -/
theorem norm_complexBetaOscillatoryQuotients_disk {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 129 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexBetaOscillatoryL t k z‖ < 6 ∧
    ‖complexBetaOscillatoryJ t k z‖ ≤ (5 / 4) / ((k : ℝ) + 2) := by
  exact oscillatoryQuotients_disk_bounds ht ht₁ (by omega : 59 ≤ k) hz

/-- The two right moments, cross coefficient and quadratic quotient
on the middle real arc, `-3/4 ≤ -cos u ≤ 3/4`. -/
theorem norm_complexBetaOscillatory_real_arc {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 129 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    ‖(complexBetaOscillatoryH t k (u : ℂ)).1‖ ≤ 23 / 10 ∧
    ‖(complexBetaOscillatoryH t k (u : ℂ)).2‖ ≤ (23 / 10) / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryK t k (u : ℂ)‖ < 42 / 10 ∧
    ‖complexBetaOscillatoryJ t k (u : ℂ)‖ < (82 / 10) / ((k : ℝ) + 2) ∧
    ‖complexBetaOscillatoryL t k (u : ℂ)‖ < 13 := by
  exact oscillatory_real_arc_bounds ht ht₁ (by omega : 59 ≤ k) hu huπ hc

/-- Cauchy bounds for the first short arc. -/
theorem norm_complexBetaOscillatory_derivatives {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 129 ≤ k) (hu : 0 ≤ u) (hu' : u ≤ 2 / ((k : ℝ) + 2 + t)) :
    ‖deriv (complexBetaOscillatoryL t k) (u : ℂ)‖ ≤ 12 ∧
    ‖iteratedDeriv 2 (complexBetaOscillatoryL t k) (u : ℂ)‖ ≤ 48 ∧
    ‖iteratedDeriv 2 (complexBetaOscillatoryJ t k) (u : ℂ)‖ ≤ 10 / ((k : ℝ) + 2) := by
  obtain ⟨hL, hL₂, hJ₂⟩ := oscillatory_derivative_bounds ht ht₁ (by omega : 59 ≤ k) hu
    (hu'.trans (by gcongr; norm_num))
  exact ⟨hL.trans (by norm_num), hL₂.trans (by norm_num), hJ₂⟩

/-- The endpoint cross coefficient is real and strictly larger than `1/5`. -/
theorem complexBetaOscillatoryK_zero {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 129 ≤ k) :
    (complexBetaOscillatoryK t k 0).im = 0 ∧ 1 / 5 < (complexBetaOscillatoryK t k 0).re := by
  obtain ⟨hreal, hgain⟩ := oscillatoryK_zero_bound ht ht₁
    (by omega : 111 ≤ k)
  exact ⟨hreal, (by norm_num : (1 / 5 : ℝ) ≤ 7 / 32).trans_lt hgain⟩

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
