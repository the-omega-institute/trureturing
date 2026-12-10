/- GID: D5/S3/Analytic/Polynomial/DencilSmoothDisk
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The holomorphic disk bound and short-arc estimate for the Dencil smooth error. -/

module

public import D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
import all D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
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
The even holomorphic continuation bounds the difference from the removable endpoint.
-/

open Set Filter MeasureTheory intervalIntegral Complex
open scoped ComplexConjugate Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

public noncomputable section

private theorem norm_sub_le_of_even_disk_map {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (heven : Function.Even f)
    (hF : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1)
    {p C : ℝ} (hp : p < 1) (hC : 1 + (C*p)^2/4 ≤ C)
    {z : ℂ} (hz : ‖z‖ ^ 2 ≤ p) :
    ‖f z - f 0‖ ≤ C * ‖z‖ ^ 2 := by
  let a := f 0
  let b := ‖a‖
  let ρ := ‖z‖ ^ 2
  let D (w : ℂ) := 1 - conj a * f w
  let F (w : ℂ) := (f w - a) / D w
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hzB : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith
  have hb : b < 1 := hF 0 h0
  have hD (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) : D w ≠ 0 := by
    have h : ‖conj a * f w‖ < 1 := by
      rw [norm_mul, norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb.le).trans_lt (hF w hw)
    intro he
    have he' : conj a * f w = 1 := by
      exact (sub_eq_zero.mp (show 1 - conj a * f w = 0 from he)).symm
    rw [he', norm_one] at h
    exact (lt_irrefl _) h
  have hF₀ : F 0 = 0 := by simp [F, a]
  have hFdiff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    (hf.sub_const a).div ((differentiableOn_const (c := (1 : ℂ))).sub (hf.const_mul (conj a))) hD
  have hFmap : MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.closedBall (F 0) 1) := by
    intro w hw
    rw [hF₀, Metric.mem_closedBall, dist_zero_right]
    unfold F
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hD w hw))]
    have hIdentity : ‖D w‖ ^ 2 - ‖f w - a‖ ^ 2 =
        (1 - b ^ 2) * (1 - ‖f w‖ ^ 2) := by
      simp only [D, b, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re,
        one_im, mul_re, mul_im, conj_re, conj_im]
      ring
    have h₁ : 0 ≤ 1 - b ^ 2 := by
      have hb₀ : 0 ≤ b := norm_nonneg _
      nlinarith
    have h₂ : 0 ≤ 1 - ‖f w‖ ^ 2 := by nlinarith [hF w hw, norm_nonneg (f w)]
    have h := mul_nonneg h₁ h₂
    rw [← hIdentity, sub_nonneg] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hf₀ := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).hasDerivAt
  have hneg' : HasDerivAt f (-deriv f 0) 0 := by
    have hAt : HasDerivAt f (deriv f 0) (-(0 : ℂ)) := by simpa only [neg_zero] using hf₀
    have h := hAt.comp (0 : ℂ) (hasDerivAt_neg 0)
    have hFun : (fun x => f (-x)) = f := funext heven
    simpa only [Function.comp_def, neg_zero, hFun, mul_neg, mul_one] using h
  have hfzero : HasDerivAt f 0 0 := by
    have h : -deriv f 0 = deriv f 0 := hneg'.deriv.symm
    have h' : deriv f 0 = 0 := by linear_combination -h / 2
    simpa only [h'] using hf₀
  have hFzero : HasDerivAt F 0 0 := by
    change HasDerivAt ((fun x => f x - a) / fun x => 1 - conj a * f x) 0 0
    simpa only [zero_mul, mul_zero, sub_zero, zero_sub, neg_zero, zero_div] using
      (hfzero.sub_const a).div ((hfzero.const_mul (conj a)).const_sub 1) (hD 0 h0)
  have hsmall : (fun w => F w - F 0) =o[𝓝 (0 : ℂ)] (fun w => ‖w - (0 : ℂ)‖ ^ (1 : ℕ)) := by
    simp only [sub_zero, pow_one]
    apply Asymptotics.isLittleO_norm_right.mpr
    simpa only [zero_add, smul_zero, sub_zero] using
      (hasDerivAt_iff_isLittleO_nhds_zero.mp hFzero)
  have hS := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hFdiff hFmap hsmall hzB
  have hQ : ‖F z‖ ≤ ρ := by simpa [ρ, hF₀, dist_zero_right] using hS
  have hden : 0 < ‖D z‖ := norm_pos_iff.mpr (hD z hzB)
  have hΔ : ‖f z - a‖ ≤ ρ * ‖D z‖ := by
    unfold F at hQ
    rw [norm_div, div_le_iff₀ hden] at hQ
    exact hQ
  have hA : conj a * a = ((b ^ 2 : ℝ) : ℂ) := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
  have hb₀ : 0 ≤ b := norm_nonneg _
  have hb₂ : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hden' : ‖D z‖ ≤ (1 - b ^ 2) + b * ‖f z - a‖ := by
    have hEq : D z = (((1 - b ^ 2 : ℝ)) : ℂ) - conj a * (f z - a) := by
      rw [ofReal_sub, ofReal_one, ← hA]
      unfold D
      ring
    rw [hEq]
    exact (norm_sub_le _ _).trans_eq (by
      rw [norm_mul, norm_conj, norm_real, Real.norm_of_nonneg hb₂])
  have hρ : 0 ≤ ρ := sq_nonneg _
  have hρ' : ρ ≤ p := hz
  have hΔ' : (1 - (p) * b) * ‖f z - a‖ ≤ ρ * (1 - b ^ 2) := by
    have h := hΔ.trans (mul_le_mul_of_nonneg_left hden' hρ)
    have hρb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hρ' hb₀) (norm_nonneg (f z - a))
    linarith only [h, hρb]
  have hquad : 1 - b ^ 2 ≤ C * (1 - (p) * b) := by
    nlinarith only [sq_nonneg (b - C * (p) / 2), hC]
  have hbden : 0 < 1 - (p) * b := by nlinarith only [hb, mul_le_mul_of_nonneg_right hp.le hb₀]
  apply le_of_mul_le_mul_left _ hbden
  exact hΔ'.trans (by
    convert mul_le_mul_of_nonneg_left hquad hρ using 1
    ring)

private theorem sq_le_short_arc_cos_gap {u : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ 9/10) :
    u ^ 2 ≤ (215 / 100) * (1 - Real.cos u) := by
  have h := Real.sin_ge_sub_cube (x := u / 2) (by positivity)
  have h₀ : 0 ≤ u / 2 := by positivity
  have h₁ : u / 2 ≤ (9/10)/2 := by linarith
  have h₂ : (u / 2)^2 ≤ ((9/10)/2 : ℝ)^2 := by gcongr
  have h₃ : (966/1000) * (u / 2) ≤ Real.sin (u / 2) := by
    have hcoef : (u / 2)^2 / 6 ≤ 34/1000 := by linarith only [h₂]
    have hmul := mul_le_mul_of_nonneg_left hcoef h₀
    nlinarith only [h, hmul]
  have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ (966/1000) * (u / 2)) h₃ 2
  rw [Real.sin_sq_eq_half_sub] at h₄
  ring_nf at h₄
  nlinarith

/-- A disk bound for an even holomorphic continuation of the smooth error implies
the quadratic estimate needed for the short angular arc. -/
private theorem abs_normalizedBetaSmoothError_sub_endpoint_le_of_disk
    {t u : ℝ} (_ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 59 ≤ k) {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hu : 0 < u) (hu' : u ≤ 9/10)
    {p C : ℝ} (hp : p < 1) (huSq : u^2 ≤ p) (hC : 1 + (C*p)^2/4 ≤ C) (hC0 : 0 ≤ C)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hEven : Function.Even F)
    (hBound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ < (M₀) * ((1 - t) / (k : ℝ)))
    (hZero : F 0 = (normalizedBetaSmoothErrorAtZero t k : ℂ))
    (hReal : F (u : ℂ) = ((normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) : ℝ) : ℂ)) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) -
        normalizedBetaSmoothErrorAtZero t k| ≤
      (C * (215/100) * (M₀)) * ((1 - t) / (k : ℝ)) * (1 - Real.cos u) := by
  let e := (1 - t) / (k : ℝ)
  let M := (M₀) * e
  have he : 0 < e := div_pos (sub_pos.mpr ht₁) (Nat.cast_pos.mpr (by omega))
  have hM : 0 < M := by dsimp [M]; positivity
  let f (z : ℂ) := F z / (M : ℂ)
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := hF.div_const _
  have hfEven : Function.Even f := fun z => by simp only [f, hEven z]
  have hfB : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1 := by
    intro z hz
    rw [show f z = F z / (M : ℂ) from rfl, norm_div, norm_real, Real.norm_of_nonneg hM.le,
      div_lt_one hM]
    exact hBound z hz
  have hU : ‖(u : ℂ)‖ ^ 2 ≤ p := by
    rw [norm_real, Real.norm_of_nonneg hu.le]
    exact huSq
  have hs := norm_sub_le_of_even_disk_map hf hfEven hfB hp hC hU
  simp only [f, ← sub_div, hZero, hReal, ← ofReal_sub, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hM.le, abs_of_nonneg hu.le] at hs
  have h := (div_le_iff₀ hM).mp hs
  change _ ≤ (C * (215/100) * (M₀)) * e * (1 - Real.cos u)
  calc
    _ ≤ C * u ^ 2 * M := h
    _ ≤ C * ((215 / 100) * (1 - Real.cos u)) * M := by
      gcongr
      exact sq_le_short_arc_cos_gap hu.le hu'
    _ ≤ _ := by
      unfold M
      nlinarith only [mul_nonneg he.le (sub_nonneg.mpr (Real.cos_le_one u))]

private def complexBetaAngle (z : ℂ) : ℂ := exp (-z * I)

private theorem re_complexBetaAngle_pos {z : ℂ} (hz : ‖z‖ < Real.pi / 2) :
    0 < (complexBetaAngle z).re := by
  rw [complexBetaAngle, exp_re, mul_im, neg_re, neg_im, I_re, I_im, mul_one, mul_zero, add_zero,
    Real.cos_neg]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_le_of_lt (abs_re_le_norm z) hz)))

private theorem conj_complexBetaAngle (u : ℝ) :
    conj (complexBetaAngle (u : ℂ)) = complexBetaAngle (-(u : ℂ)) := by
  simp [complexBetaAngle, ← exp_conj]

private theorem cpow_real_conj_of_re_pos {v : ℂ} (hv : 0 < v.re) (p : ℝ) :
    conj (v ^ (p : ℂ)) = conj v ^ (p : ℂ) := by
  rw [conj_cpow _ _ (slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (.inl hv))), conj_ofReal]

private theorem limitingBetaG_conj (t : ℝ) {v : ℂ} (hv : 0 < v.re) :
    conj (limitingBetaG t v) = limitingBetaG t (conj v) := by
  unfold limitingBetaG
  rw [cpow_real_conj_of_re_pos (by simp; linarith), map_add, map_one]

private theorem normalizedBetaG_conj (t : ℝ) (k : ℕ) {v : ℂ} (hv : 0 < v.re) :
    conj (normalizedBetaG t k v) = normalizedBetaG t k (conj v) := by
  simp only [normalizedBetaG, map_mul, map_inv₀, map_add, map_one, conj_ofReal, map_div₀]
  congr 2
  unfold complexBetaLeft
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
  rw [map_mul, conj_ofReal, cpow_real_conj_of_re_pos (by simpa using add_pos hy.1 hv),
    map_add, conj_ofReal]

private theorem normalizedBetaError_conj (t : ℝ) (k : ℕ) {v : ℂ} (hv : 0 < v.re) :
    conj (normalizedBetaError t k v) = normalizedBetaError t k (conj v) := by
  change conj (normalizedBetaG t k v - (betaD t k : ℂ) * limitingBetaG t v) =
    normalizedBetaG t k (conj v) - (betaD t k : ℂ) * limitingBetaG t (conj v)
  rw [map_sub, map_mul, conj_ofReal, normalizedBetaG_conj t k hv, limitingBetaG_conj t hv]

private theorem betaRadialMoment_conj {f : ℂ → ℂ} {w : ℝ → ℝ}
    (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) {r : ℂ} (hr : 0 < r.re) :
    conj (betaRadialMoment f r (fun s => (w s : ℂ))) =
        betaRadialMoment f (conj r) (fun s => (w s : ℂ)) := by
  unfold betaRadialMoment
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  have hpos : 0 < ((s : ℂ) * r).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hs.1 hr
  rw [map_mul, conj_ofReal, hf _ hpos, map_mul, conj_ofReal]

private def complexErrorNumerator (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  let M f w v := betaRadialMoment f (complexBetaAngle v) w
  let J f v := M f (fun _ => 1) v
  let W f v := M f (fun s => 1 - (s : ℂ)) v
  let T f v := M f (fun s => (s : ℂ)) v
  let g := normalizedBetaG t k
  let L := limitingBetaG t
  let η := normalizedBetaError t k
  let d : ℂ := betaD t k
  complexBetaAngle z * T η z + (t : ℂ) * (J η z * W g (-z) + d * J L z * W η (-z)) +
    (t : ℂ) * d * (d - 1) * (J L z * W L (-z))

private theorem complexErrorNumerator_differentiableOn {t : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 0 < k) :
    DifferentiableOn ℂ (complexErrorNumerator t k) (Metric.ball 0 (Real.pi / 2)) := by
  let M f w v := betaRadialMoment f (complexBetaAngle v) w
  have hM {f : ℂ → ℂ} {B : ℝ} (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
      (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B) {w : ℝ → ℂ} (hw : Continuous w)
      {z : ℂ} (hz : ‖z‖ < Real.pi / 2) : DifferentiableAt ℂ (M f w) z :=
    ((radial_moment_hasDerivAt hf hB hw (re_complexBetaAngle_pos hz)).2.differentiableAt.comp z
      (by unfold complexBetaAngle; fun_prop))
  intro z hz
  have hz' : ‖z‖ < Real.pi / 2 := by simpa [Metric.mem_ball] using hz
  have hη {w : ℝ → ℂ} (hw : Continuous w) {v : ℂ} (hv : ‖v‖ < Real.pi / 2) :=
    hM (fun _ hp => differentiableAt_normalizedBetaError ht₁ k hp)
      (fun _ hp => norm_normalizedBetaError_le_eps ht ht₁ hk hp.le) hw hv
  have hL {w : ℝ → ℂ} (hw : Continuous w) {v : ℂ} (hv : ‖v‖ < Real.pi / 2) :=
    hM (fun _ hp => differentiableAt_limitingBetaG t hp)
      (fun _ hp => norm_limitingBetaG_le_one hp.le ht₁) hw hv
  have hg {w : ℝ → ℂ} (hw : Continuous w) {v : ℂ} (hv : ‖v‖ < Real.pi / 2) :=
    hM (fun _ hp => differentiableAt_normalizedBetaG ht₁ k hp)
      (fun _ hp => norm_normalizedBetaG_le_one_add_eps ht ht₁ hk hp.le) hw hv
  have hn : ‖-z‖ < Real.pi / 2 := by rwa [norm_neg]
  have hw : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have h1 : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  have hA : DifferentiableAt ℂ complexBetaAngle z := by unfold complexBetaAngle; fun_prop
  have hneg : DifferentiableAt ℂ (fun v : ℂ => -v) z := differentiableAt_id.neg
  exact (hA.mul (hη continuous_ofReal hz') |>.add
    (((hη h1 hz').mul ((hg hw hn).comp z hneg)).add
      (((hL h1 hz').const_mul (betaD t k : ℂ)).mul ((hη hw hn).comp z hneg))
      |>.const_mul (t : ℂ)) |>.add
    (((hL h1 hz').mul ((hL hw hn).comp z hneg)).const_mul
      ((t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1)))).differentiableWithinAt

private theorem complexErrorNumerator_real {t : ℝ} {k : ℕ} {u : ℝ}
    (hu : 0 < Real.cos u) :
    complexErrorNumerator t k (u : ℂ) = angularErrorNumerator t k u := by
  have hWr {f : ℂ → ℂ} (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) :
      betaRadialMoment f (complexBetaAngle (-(u : ℂ))) (fun s => 1 - (s : ℂ)) =
        conj (betaRadialMoment f (betaAngle u) (fun s => 1 - (s : ℂ))) := by
    have h := betaRadialMoment_conj (w := fun s => 1 - s) hf (r := betaAngle u)
      (by rwa [betaAngle_re])
    rw [show betaAngle u = complexBetaAngle (u : ℂ) from rfl] at h ⊢
    rw [conj_complexBetaAngle] at h
    simpa only [ofReal_sub, ofReal_one] using h.symm
  simp only [complexErrorNumerator, angularErrorNumerator]
  rw [hWr (fun _ => normalizedBetaG_conj t k), hWr (fun _ => normalizedBetaError_conj t k),
    hWr (fun _ => limitingBetaG_conj t)]
  rfl

private theorem complexErrorNumerator_neg_real {t : ℝ} {k : ℕ} {u : ℝ}
    (hu : 0 < Real.cos u) :
    complexErrorNumerator t k (-(u : ℂ)) = conj (complexErrorNumerator t k (u : ℂ)) := by
  have hR : 0 < (complexBetaAngle (u : ℂ)).re := by
    change 0 < (betaAngle u).re
    rwa [betaAngle_re]
  have hR' : 0 < (complexBetaAngle (-(u : ℂ))).re := by
    rw [← conj_complexBetaAngle, conj_re]
    exact hR
  have hI {f : ℂ → ℂ} (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) :
      conj (betaRadialMoment f (complexBetaAngle (u : ℂ)) (fun _ => 1)) =
        betaRadialMoment f (complexBetaAngle (-(u : ℂ))) (fun _ => 1) := by
    simpa only [ofReal_one, conj_complexBetaAngle] using
      betaRadialMoment_conj (w := fun _ => 1) hf hR
  have hT {f : ℂ → ℂ} (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) :
      conj (betaRadialMoment f (complexBetaAngle (u : ℂ)) (fun s => (s : ℂ))) =
        betaRadialMoment f (complexBetaAngle (-(u : ℂ))) (fun s => (s : ℂ)) := by
    simpa only [conj_complexBetaAngle] using betaRadialMoment_conj (w := fun s => s) hf hR
  have hW {f : ℂ → ℂ} (hf : ∀ v : ℂ, 0 < v.re → conj (f v) = f (conj v)) :
      conj (betaRadialMoment f (complexBetaAngle (-(u : ℂ))) (fun s => 1 - (s : ℂ))) =
        betaRadialMoment f (complexBetaAngle (u : ℂ)) (fun s => 1 - (s : ℂ)) := by
    have h := betaRadialMoment_conj (w := fun s => 1 - s) hf hR'
    rw [← conj_complexBetaAngle, conj_conj] at h
    simpa only [ofReal_sub, ofReal_one, conj_complexBetaAngle] using h
  simp only [complexErrorNumerator, neg_neg, map_add, map_mul, map_sub, map_one, conj_ofReal,
    conj_complexBetaAngle, hI (fun _ => normalizedBetaError_conj t k), hI (fun _ => limitingBetaG_conj t),
    hT (fun _ => normalizedBetaError_conj t k), hW (fun _ => normalizedBetaG_conj t k),
    hW (fun _ => normalizedBetaError_conj t k), hW (fun _ => limitingBetaG_conj t)]

private def oddErrorNumerator (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  I / 2 * (complexErrorNumerator t k z - complexErrorNumerator t k (-z))

/-- The even holomorphic continuation of the smooth error near the unit disk. -/
def complexSmoothError (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  dslope (oddErrorNumerator t k) 0 z / dslope Complex.sin 0 z

private theorem sin_ne_zero_of_norm_lt_pi {z : ℂ} (hz : ‖z‖ < Real.pi) (hne : z ≠ 0) :
    Complex.sin z ≠ 0 := by
  intro hsin
  obtain ⟨m, hEq⟩ := Complex.sin_eq_zero_iff.mp hsin
  have hm : m ≠ 0 := by rintro rfl; exact hne (by simpa using hEq)
  have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hs : Real.pi ≤ ‖z‖ := by
    rw [hEq, ← ofReal_intCast, norm_mul, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    exact (le_mul_of_one_le_left Real.pi_pos.le habs)
  exact (not_lt_of_ge hs) hz

private theorem differentiableOn_dslope_div_sin {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 (Real.pi / 2))) :
    DifferentiableOn ℂ (fun z => dslope f 0 z / dslope Complex.sin 0 z)
      (Metric.ball 0 (Real.pi / 2)) := by
  let U : Set ℂ := Metric.ball 0 (Real.pi / 2)
  have hU : U ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ Real.pi_div_two_pos
  refine ((Complex.differentiableOn_dslope hU).mpr hf).div
    ((Complex.differentiableOn_dslope hU).mpr Complex.differentiable_sin.differentiableOn) ?_
  intro z hz
  by_cases hne : z = 0
  · simp [hne, dslope_same]
  · have hs := sin_ne_zero_of_norm_lt_pi
        (lt_trans (by simpa [U, Metric.mem_ball] using hz : ‖z‖ < Real.pi / 2)
          (by linarith [Real.pi_pos])) hne
    simp [dslope_of_ne _ hne, slope, hne, hs]

private theorem dslope_div_sin_eq_quotient (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    dslope f 0 z / dslope Complex.sin 0 z = (f z - f 0) / Complex.sin z := by
  simp only [dslope_of_ne _ hz, slope, sub_zero, Complex.sin_zero, smul_eq_mul, vsub_eq_sub]
  by_cases hs : Complex.sin z = 0
  · simp [hs]
  · field_simp

private theorem complexSmoothError_differentiableOn {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    DifferentiableOn ℂ (complexSmoothError t k) (Metric.ball 0 (Real.pi / 2)) := by
  have hN := complexErrorNumerator_differentiableOn ht ht₁ hk
  have hNeg : MapsTo (fun z : ℂ => -z) (Metric.ball 0 (Real.pi / 2))
      (Metric.ball 0 (Real.pi / 2)) := by
    intro z hz
    simpa [Metric.mem_ball] using hz
  exact differentiableOn_dslope_div_sin
    ((hN.sub (hN.comp differentiable_neg.differentiableOn hNeg)).const_mul (I / 2))

private theorem complexSmoothError_eq_quotient (t : ℝ) (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    complexSmoothError t k z = oddErrorNumerator t k z / Complex.sin z := by
  unfold complexSmoothError
  rw [dslope_div_sin_eq_quotient _ hz]
  simp [oddErrorNumerator, neg_zero]

private theorem complexSmoothError_even (t : ℝ) (k : ℕ) : Function.Even (complexSmoothError t k) := by
  intro z
  by_cases hz : z = 0
  · simp [hz]
  rw [complexSmoothError_eq_quotient t k (neg_ne_zero.mpr hz), complexSmoothError_eq_quotient t k hz,
    Complex.sin_neg, oddErrorNumerator, oddErrorNumerator, neg_neg, ← neg_sub (complexErrorNumerator t k z),
    mul_neg, neg_div_neg_eq]

private theorem complexSmoothError_real {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) (hne : u ≠ 0) (hsin : Real.sin u ≠ 0) (hcos : 0 < Real.cos u) :
    complexSmoothError t k (u : ℂ) = ((normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) : ℝ) : ℂ) := by
  rw [complexSmoothError_eq_quotient t k (ofReal_ne_zero.mpr hne), oddErrorNumerator,
    complexErrorNumerator_neg_real hcos, complexErrorNumerator_real hcos,
    ← ofReal_sin, smooth_error_eq_of_sin_ne_zero ht ht₁ hk hsin hcos.le]
  change _ / _ = ((-(angularErrorNumerator t k u).im / Real.sin u : ℝ) : ℂ)
  rw [ofReal_div]
  congr 1
  apply Complex.ext
  all_goals simp [mul_re, mul_im, sub_re, sub_im]
  all_goals ring

private theorem complexSmoothError_zero {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    complexSmoothError t k 0 = (normalizedBetaSmoothErrorAtZero t k : ℂ) := by
  have hF := (complexSmoothError_differentiableOn ht ht₁ hk).differentiableAt
    (Metric.ball_mem_nhds 0 Real.pi_div_two_pos)
  have hAt : ContinuousAt (fun u : ℝ => complexSmoothError t k (u : ℂ)) 0 := by
    apply ContinuousAt.comp_of_eq hF.continuousAt continuous_ofReal.continuousAt
    simp
  have h₁ := hAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have h₂ := (continuous_ofReal.tendsto (normalizedBetaSmoothErrorAtZero t k)).comp
    (tendsto_normalizedBetaSmoothError_endpoint ht ht₁ hk)
  refine tendsto_nhds_unique (by simpa using h₁) (h₂.congr' ?_)
  have hcos : ∀ᶠ u : ℝ in 𝓝[≠] 0, 0 < Real.cos u :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Real.continuous_cos).mem_nhds (by simp))
  have hπ : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  filter_upwards [hcos, hπ, self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with u hc hπ hne
  have hsin : Real.sin u ≠ 0 := fun h => hne ((Real.sin_eq_zero_iff_of_lt_of_lt hπ.1 hπ.2).mp h)
  exact (complexSmoothError_real ht ht₁ hk hne hsin hc).symm

private theorem complexBetaAngle_disk_geometry {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexBetaAngle z‖ ≤ 11 / 4 ∧ ‖complexBetaAngle z‖ / 2 ≤ (complexBetaAngle z).re := by
  have hnorm : ‖complexBetaAngle z‖ = Real.exp z.im := by
    rw [complexBetaAngle, norm_exp]
    simp [mul_re]
  have hre : (complexBetaAngle z).re = Real.exp z.im * Real.cos z.re := by
    rw [complexBetaAngle, exp_re]
    simp [mul_re, mul_im]
  rw [hnorm, hre]
  constructor
  · exact ((Real.exp_le_exp.mpr ((im_le_norm z).trans hz)).trans Real.exp_one_lt_d9.le).trans
      (by norm_num)
  · have hsq : z.re ^ 2 ≤ 1 := by
      have h := abs_re_le_norm z |>.trans hz
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.re) h 2
    have hcos := Real.one_sub_sq_div_two_le_cos (x := z.re)
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.cos z.re by linarith)
      (Real.exp_pos z.im).le]

private theorem radial_disk_geometry {r : ℂ} (hr : ‖r‖ ≤ 11 / 4) (hre : ‖r‖ / 2 ≤ r.re)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖(s : ℂ) * r‖ ≤ (11 / 4) * s ∧ ‖(s : ℂ) * r‖ / 2 ≤ ((s : ℂ) * r).re := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hs]
  exact ⟨(mul_le_mul_of_nonneg_left hr hs).trans_eq (mul_comm _ _), by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith only [mul_le_mul_of_nonneg_left hre hs]⟩

private def diskProfileDeviation (s : ℝ) : ℝ := (11 / 4) * s - (121 / 152) * s ^ 2

private theorem norm_limitingBetaG_sub_one_disk {t : ℝ} (ht₁ : t < 1) {R : ℂ} {s : ℝ}
    (hR : ‖R‖ ≤ (11 / 4) * s) (hRe : ‖R‖ / 2 ≤ R.re) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖limitingBetaG t R - 1‖ ≤ (1 - t) * diskProfileDeviation s := by
  have hRe₀ : 0 ≤ R.re := (by positivity : 0 ≤ ‖R‖ / 2).trans hRe
  let L (a : ℝ) := limitingBetaG (t - 1) ((a : ℂ) * R)
  let f (a : ℝ) := (1 + (a : ℂ) * R) ^ ((t - 1 : ℝ) : ℂ)
  have hF (a : ℝ) (ha : a ∈ uIcc 0 1) :
      HasDerivAt f (((t - 1 : ℝ) : ℂ) * R * L a) a :=
    radial_cpow_hasDerivAt (.inl hRe₀) (t - 1) ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ha).1)
  have hL : ContinuousOn L (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_limitingBetaG (.inl hRe₀) _
  have hInt := integral_eq_sub_of_hasDerivAt hF
    ((hL.const_mul (((t - 1 : ℝ) : ℂ) * R)).intervalIntegrable)
  have hEq : (∫ a : ℝ in 0..1, ((t - 1 : ℝ) : ℂ) * R * L a) =
      limitingBetaG t R - 1 := by
    simpa [f, limitingBetaG] using hInt
  rw [← hEq]
  let A (a : ℝ) := (1 - t) * (((11 / 4) * s) - a * ((121 / 76) * s ^ 2))
  have hA : Continuous A := by unfold A; fun_prop
  have hNorm : ‖∫ a : ℝ in 0..1, ((t - 1 : ℝ) : ℂ) * R * L a‖ ≤ ∫ a in (0 : ℝ)..1, A a := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (hA.intervalIntegrable 0 1)
    apply Eventually.of_forall
    intro a ha
    have ha₀ := ha.1.le
    have hbase : 1 + a * ‖R‖ / 2 ≤ ‖1 + (a : ℂ) * R‖ := by
      refine le_trans ?_ (re_le_norm _)
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      linarith only [mul_le_mul_of_nonneg_left hRe ha₀]
    have hbase₀ : 0 < 1 + a * ‖R‖ / 2 := by positivity
    have hbase₁ : (1 : ℝ) ≤ ‖1 + (a : ℂ) * R‖ :=
      (by linarith [mul_nonneg ha₀ (norm_nonneg R)] : 1 ≤ 1 + a * ‖R‖ / 2).trans hbase
    have hLnorm : ‖L a‖ ≤ 1 / (1 + a * ‖R‖ / 2) := by
      unfold L limitingBetaG
      rw [norm_cpow_real]
      calc
        _ ≤ ‖1 + (a : ℂ) * R‖ ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase₁ (by linarith)
        _ = 1 / ‖1 + (a : ℂ) * R‖ := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hbase₀ hbase
    have hs₀ := hs.1
    have hMono : ‖R‖ / (1 + a * ‖R‖ / 2) ≤ ((11 / 4) * s) / (1 + a * ((11 / 4) * s) / 2) := by
      rw [div_le_div_iff₀ hbase₀ (by positivity)]
      linarith only [hR]
    let b := (11 / 8) * s
    have hb : 0 ≤ b := by unfold b; positivity [hs.1]
    have hden : 0 < 1 + a * b := by positivity
    have hLinear : 1 / (1 + a * b) ≤ 1 - a * b / (1 + 11 / 8) := by
      rw [div_le_iff₀ hden]
      have hab : a * b ≤ 11 / 8 := by
        have hb' : b ≤ 11 / 8 := by dsimp [b]; linarith [hs.2]
        exact (mul_le_of_le_one_left hb ha.2).trans hb'
      have hprod := mul_nonneg (mul_nonneg ha₀ hb) (sub_nonneg.mpr hab)
      calc
        1 ≤ 1 + (a * b * (11 / 8 - a * b)) / (19 / 8) :=
          le_add_of_nonneg_right (div_nonneg hprod (by norm_num))
        _ = _ := by ring
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht₁), neg_sub]
    calc
      _ ≤ (1 - t) * (‖R‖ * (1 / (1 + a * ‖R‖ / 2))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLnorm (norm_nonneg R))
          (sub_nonneg.mpr ht₁.le)
      _ ≤ (1 - t) * (((11 / 4) * s) / (1 + a * ((11 / 4) * s) / 2)) := by
        rw [mul_one_div]
        exact mul_le_mul_of_nonneg_left hMono (sub_nonneg.mpr ht₁.le)
      _ ≤ (1 - t) * (((11 / 4) * s) * (1 - a * b / (1 + 11 / 8))) := by
        rw [show 1 + a * ((11 / 4) * s) / 2 = 1 + a * b by unfold b; ring, ← mul_one_div]
        gcongr
      _ = A a := by unfold A b; ring
  have hAeq : (∫ a : ℝ in 0..1, A a) = (1 - t) * diskProfileDeviation s := by
    unfold A diskProfileDeviation
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
    · congr 1
      norm_num
      ring
    · exact continuous_const.intervalIntegrable 0 1
    · exact (continuous_id.mul_const _).intervalIntegrable 0 1
  exact hNorm.trans_eq hAeq

private theorem norm_sin_ge_on_unit_sphere {z : ℂ} (hz : ‖z‖ = 1) :
    (82 / 100 : ℝ) ≤ ‖Complex.sin z‖ := by
  have h := Complex.sin_bound hz.le
  rw [hz] at h
  have h₁ := norm_sub_norm_le z (z ^ 3 / 6)
  rw [hz, norm_div, norm_pow, hz] at h₁
  norm_num at h₁
  have h₂ := norm_sub_norm_le (z - z ^ 3 / 6) (Complex.sin z)
  rw [norm_sub_rev (z - z ^ 3 / 6) (Complex.sin z)] at h₂
  linarith

private theorem diskProfileDeviation_integrals :
    (∫ s in (0 : ℝ)..1, diskProfileDeviation s) = 11 / 8 - 121 / 456 ∧
    (∫ s in (0 : ℝ)..1, (1 - s) * diskProfileDeviation s) = 11 / 24 - 121 / 1824 := by
  have hId : IntervalIntegrable (fun s : ℝ => s) volume 0 1 := continuous_id.intervalIntegrable _ _
  have hSq : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hCube : IntervalIntegrable (fun s : ℝ => s ^ 3) volume 0 1 :=
    (continuous_id.pow 3).intervalIntegrable _ _
  constructor
  · unfold diskProfileDeviation
    rw [intervalIntegral.integral_sub (hId.const_mul _) (hSq.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
  · simp only [diskProfileDeviation, show ∀ s : ℝ, (1 - s) * ((11 / 4) * s - (121 / 152) * s^2) =
        (11 / 4) * (s - s^2) - (121 / 152) * (s^2 - s^3) by intro s; ring]
    rw [intervalIntegral.integral_sub ((hId.sub hSq).const_mul _) ((hSq.sub hCube).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hId hSq, intervalIntegral.integral_sub hSq hCube,
      integral_id, integral_pow, integral_pow]
    norm_num

private theorem integral_one_sub_unit : (∫ s : ℝ in 0..1, 1 - s) = 1 / 2 := by
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, integral_id]
  · norm_num
  · exact continuous_const.intervalIntegrable 0 1
  · exact continuous_id.intervalIntegrable 0 1

private theorem integral_one_sub_mul_id :
    (∫ s in (0 : ℝ)..1, (1 - s) * s) = 1 / 6 := by
  simp_rw [sub_mul, one_mul, ← pow_two]
  have hSq : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hId : IntervalIntegrable (fun s : ℝ => s) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hId hSq, integral_id, integral_pow]
  norm_num

private theorem norm_limiting_product_disk {t : ℝ} (ht₁ : t < 1) {r q : ℂ}
    (hr : ‖r‖ ≤ 11 / 4) (hr' : ‖r‖ / 2 ≤ r.re)
    (hq : ‖q‖ ≤ 11 / 4) (hq' : ‖q‖ / 2 ≤ q.re)
    (hsmall : ‖r‖ ≤ 1 ∨ ‖q‖ ≤ 1) :
    let J := betaRadialMoment (limitingBetaG t) r (fun _ => 1)
    let W := betaRadialMoment (limitingBetaG t) q (fun s => 1 - (s : ℂ))
    ‖J‖ ≤ 1 ∧ ‖W‖ ≤ 1 / 2 ∧
      ‖J * W - (1 / 2 : ℂ)‖ ≤ (73 / 100) * (1 - t) := by
  dsimp only
  let J := betaRadialMoment (limitingBetaG t) r (fun _ => 1)
  let W := betaRadialMoment (limitingBetaG t) q (fun s => 1 - (s : ℂ))
  let w (s : ℝ) := 1 - s
  have hw : Continuous w := continuous_const.sub continuous_id
  have hw₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ w s := sub_nonneg.mpr hs.2
  have h₀ {v : ℂ} (hv : ‖v‖ / 2 ≤ v.re) : 0 ≤ v.re := (by positivity : 0 ≤ ‖v‖ / 2).trans hv
  have hV {v : ℂ} (hv : ‖v‖ / 2 ≤ v.re) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖limitingBetaG t ((s : ℂ) * v)‖ ≤ 1 :=
    norm_limitingBetaG_le_one (radial_re_nonneg (h₀ hv) hs.1) ht₁
  have hJ : ‖J‖ ≤ 1 := by
    simpa [J] using norm_radial_moment_le (w := fun _ => 1) (B := fun _ => 1)
      continuous_const continuous_const (by simp) (hV hr')
  have hW : ‖W‖ ≤ 1 / 2 := by
    have h := norm_radial_moment_le (B := fun _ => 1) hw continuous_const hw₀ (hV hq')
    simpa only [W, w, ofReal_sub, ofReal_one, mul_one, integral_one_sub_unit] using h
  have hC : Continuous (fun s => (1 - t) * diskProfileDeviation s) := by
    unfold diskProfileDeviation
    fun_prop
  have hpoint {v : ℂ} (hv : ‖v‖ ≤ 11 / 4) (hv' : ‖v‖ / 2 ≤ v.re)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖limitingBetaG t ((s : ℂ) * v) - 1‖ ≤ (1 - t) * diskProfileDeviation s :=
    let h := radial_disk_geometry hv hv' hs.1
    norm_limitingBetaG_sub_one_disk ht₁ h.1 h.2 hs
  have hSub {v : ℂ} (hv : ‖v‖ / 2 ≤ v.re) {b : ℝ → ℝ} (hb : Continuous b) :
      betaRadialMoment (fun z => limitingBetaG t z - 1) v (fun s => (b s : ℂ)) =
        betaRadialMoment (limitingBetaG t) v (fun s => (b s : ℂ)) -
          ((∫ s : ℝ in 0..1, b s : ℝ) : ℂ) := by
    have hbC : Continuous (fun s : ℝ => (b s : ℂ)) := continuous_ofReal.comp hb
    have hL := continuousOn_limitingBetaG (.inl (h₀ hv)) t
    rw [← uIcc_of_le zero_le_one] at hL
    unfold betaRadialMoment
    simp only [mul_sub, mul_one]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_ofReal]
    · exact (hbC.continuousOn.mul hL).intervalIntegrable
    · exact hbC.intervalIntegrable 0 1
  have hJ' : ‖J - 1‖ ≤ (1 - t) * (11 / 8 - 121 / 456) := by
    have h := norm_radial_moment_le (f := fun z => limitingBetaG t z - 1) (r := r)
      (w := fun _ => 1) continuous_const hC (by simp) (hpoint hr hr')
    rw [hSub hr' continuous_const] at h
    simpa [J, intervalIntegral.integral_const_mul, diskProfileDeviation_integrals.1] using h
  have hW' : ‖W - (1 / 2 : ℂ)‖ ≤ (1 - t) * (11 / 24 - 121 / 1824) := by
    have h := norm_radial_moment_le (f := fun z => limitingBetaG t z - 1) (r := q)
      hw hC hw₀ (hpoint hq hq')
    rw [hSub hq' hw] at h
    simp only [w, ofReal_sub, ofReal_one, integral_one_sub_unit,
      show ∀ s : ℝ, (1 - s) * ((1 - t) * diskProfileDeviation s) =
        (1 - t) * ((1 - s) * diskProfileDeviation s) by intro s; ring,
      intervalIntegral.integral_const_mul, diskProfileDeviation_integrals.2, ofReal_div] at h
    exact h
  have hSmall {v : ℂ} (hv : ‖v‖ / 2 ≤ v.re) (hv₁ : ‖v‖ ≤ 1)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖limitingBetaG t ((s : ℂ) * v) - 1‖ ≤ (1 - t) * s := by
    refine (norm_limitingBetaG_sub_one_le ht₁ (radial_re_nonneg (h₀ hv) hs.1)).trans ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]
    gcongr
    exact mul_le_of_le_one_right hs.1 hv₁
  have hSmallC : Continuous (fun s : ℝ => (1 - t) * s) := by fun_prop
  have hSmallJ (hr₁ : ‖r‖ ≤ 1) : ‖J - 1‖ ≤ (1 - t) * (1 / 2) := by
    have h := norm_radial_moment_le (f := fun z => limitingBetaG t z - 1) (r := r)
      (w := fun _ => 1) continuous_const hSmallC (by simp) (hSmall hr' hr₁)
    rw [hSub hr' continuous_const] at h
    have hOne : (∫ _ : ℝ in 0..1, (1 : ℝ)) = 1 := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [hOne] at h
    simp only [ofReal_one, one_mul] at h
    rw [intervalIntegral.integral_const_mul, integral_id] at h
    norm_num at h ⊢
    exact h
  have hSmallW (hq₁ : ‖q‖ ≤ 1) : ‖W - (1 / 2 : ℂ)‖ ≤ (1 - t) * (1 / 6) := by
    have h := norm_radial_moment_le (f := fun z => limitingBetaG t z - 1) (r := q)
      hw hSmallC hw₀ (hSmall hq' hq₁)
    rw [hSub hq' hw] at h
    simp only [w, ofReal_sub, ofReal_one, integral_one_sub_unit,
      show ∀ s : ℝ, (1 - s) * ((1 - t) * s) = (1 - t) * ((1 - s) * s) by intro s; ring,
      intervalIntegral.integral_const_mul, integral_one_sub_mul_id, ofReal_div] at h
    exact h
  refine ⟨hJ, hW, ?_⟩
  change ‖J * W - (1 / 2 : ℂ)‖ ≤ _
  rw [show J * W - (1 / 2 : ℂ) = (J - 1) * W + (W - 1 / 2) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hδ : 0 ≤ 1 - t := by linarith
  rcases hsmall with hr₁ | hq₁
  · have h := add_le_add (mul_le_mul (hSmallJ hr₁) hW (norm_nonneg _) (by positivity)) hW'
    exact h.trans (by nlinarith)
  · have h := add_le_add (mul_le_mul hJ' hW (norm_nonneg _) (by positivity)) (hSmallW hq₁)
    exact h.trans (by nlinarith)

private theorem norm_smooth_kernel_error_le_affine {t R b : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 0 < k) {r : ℂ} (hr : ‖r‖ / 2 ≤ r.re)
    (hR : ‖r‖ ≤ R) (hb : 0 ≤ b) {s : ℝ} (hs : 0 ≤ s) :
    ‖normalizedBetaError t k ((s : ℂ) * r)‖ ≤
      ((1 - t) / (k : ℝ)) * ((7 / 6) * (b ^ 2 + R * s) / (1 + b) ^ 2) := by
  let v := (s : ℂ) * r
  have hvnorm : ‖v‖ = s * ‖r‖ := by simp [v, Real.norm_of_nonneg hs]
  have hvre : ‖v‖ / 2 ≤ v.re := by
    rw [hvnorm]
    simp only [v, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hr hs]
  have hv₀ : 0 ≤ v.re := (by positivity : 0 ≤ ‖v‖ / 2).trans hvre
  have hnorm : ‖1 + v‖ ^ 2 = 1 + 2 * v.re + ‖v‖ ^ 2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, zero_add]
    ring
  have hDen : (6 / 7) * (1 + ‖v‖) ≤ ‖1 + v‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [hnorm]
    nlinarith only [hvre, sq_nonneg (‖v‖ - 1), norm_nonneg v]
  have hDen₀ : 0 < (6 / 7 : ℝ) * (1 + ‖v‖) := by positivity
  have hTangent : ‖v‖ / (1 + ‖v‖) ≤ (b ^ 2 + R * s) / (1 + b) ^ 2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hV : ‖v‖ ≤ R * s := by
      rw [hvnorm, mul_comm R]
      exact mul_le_mul_of_nonneg_left hR hs
    nlinarith only [sq_nonneg (‖v‖ - b), mul_le_mul_of_nonneg_right hV
      (show 0 ≤ 1 + ‖v‖ by positivity)]
  refine (norm_normalizedBetaError_le ht ht₁ hk hv₀).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖v‖ / ((6 / 7) * (1 + ‖v‖)) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hDen₀ hDen
    _ = (7 / 6) * (‖v‖ / (1 + ‖v‖)) := by
      rw [div_mul_eq_div_div]
      ring
    _ ≤ _ := by rw [mul_div_assoc]; gcongr

private theorem norm_disk_centered_numerator {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {T₀ : ℝ} (hT₀ : t ≤ T₀) {k : ℕ} (hk : 59 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {R S b c : ℝ} (hR : ‖complexBetaAngle z‖ ≤ R) (hS : ‖complexBetaAngle (-z)‖ ≤ S)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsmall : ‖complexBetaAngle z‖ ≤ 1 ∨ ‖complexBetaAngle (-z)‖ ≤ 1) :
    let A := (7 / 6) * b ^ 2 / (1 + b) ^ 2
    let B := (7 / 6) * R / (1 + b) ^ 2
    let C := (7 / 6) * c ^ 2 / (1 + c) ^ 2
    let D := (7 / 6) * S / (1 + c) ^ 2
    let coeff := (t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1)
    ‖complexErrorNumerator t k z - coeff * (1 / 2)‖ ≤
      (R * (A / 2 + B / 3) + T₀ * ((A + B / 2) * (30 / 59) + (C / 2 + D / 6)) + (73 / 100) * T₀^2) *
        ((1 - t) / (k : ℝ)) := by
  let A := (7 / 6) * b ^ 2 / (1 + b) ^ 2
  let B := (7 / 6) * R / (1 + b) ^ 2
  let C := (7 / 6) * c ^ 2 / (1 + c) ^ 2
  let D := (7 / 6) * S / (1 + c) ^ 2
  let e := (1 - t) / (k : ℝ)
  let r := complexBetaAngle z
  let q := complexBetaAngle (-z)
  let η := normalizedBetaError t k
  let L := limitingBetaG t
  let g := normalizedBetaG t k
  let d : ℂ := betaD t k
  let coeff := (t : ℂ) * d * (d - 1)
  let J f := betaRadialMoment f r (fun _ => 1)
  let W f := betaRadialMoment f q (fun s => 1 - (s : ℂ))
  let T f := betaRadialMoment f r (fun s => (s : ℂ))
  have hr := complexBetaAngle_disk_geometry hz
  have hq := complexBetaAngle_disk_geometry (z := -z) (by rwa [norm_neg])
  have hk₀ : 0 < k := by omega
  have hkR : (59 : ℝ) ≤ k := by exact_mod_cast hk
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  have hS₀ : 0 ≤ S := (norm_nonneg _).trans hS
  have he : 0 < e := by dsimp [e]; positivity
  have heSmall : e ≤ 1 / 59 := by
    unfold e
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hηR (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖η ((s : ℂ) * r)‖ ≤ e * (A + B * s) := by
    have h := norm_smooth_kernel_error_le_affine ht ht₁ hk₀ hr.2 hR hb hs.1
    convert h using 1
    unfold A B e
    ring
  have hηQ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖η ((s : ℂ) * q)‖ ≤ e * (C + D * s) := by
    have h := norm_smooth_kernel_error_le_affine ht ht₁ hk₀ hq.2 hS hc hs.1
    convert h using 1
    unfold C D e
    ring
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖g ((s : ℂ) * q)‖ ≤ 60 / 59 := by
    have hq₀ : 0 ≤ q.re := (by positivity : 0 ≤ ‖q‖ / 2).trans hq.2
    exact (norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀
      (radial_re_nonneg hq₀ hs.1)).trans (by linarith)
  have hCR : Continuous (fun s : ℝ => e * (A + B * s)) := by fun_prop
  have hCQ : Continuous (fun s : ℝ => e * (C + D * s)) := by fun_prop
  have hI : IntervalIntegrable (fun s : ℝ => s) volume 0 1 := continuous_id.intervalIntegrable _ _
  have hS₁ : IntervalIntegrable (fun s : ℝ => 1 - s) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hSW : IntervalIntegrable (fun s : ℝ => (1 - s) * s) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_id).intervalIntegrable _ _
  have hJη : ‖J η‖ ≤ e * (A + B / 2) := by
    have h := norm_radial_moment_le (w := fun _ => 1) continuous_const hCR (by simp) hηR
    change ‖J η‖ ≤ ∫ s : ℝ in 0..1, 1 * (e * (A + B * s)) at h
    simp only [one_mul] at h
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hI.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id] at h
    exact h.trans_eq (by ring)
  have hWη : ‖W η‖ ≤ e * (C / 2 + D / 6) := by
    have h := norm_radial_moment_le (w := fun s => 1 - s) (continuous_const.sub continuous_id)
      hCQ (fun _ hs => sub_nonneg.mpr hs.2) hηQ
    simp only [ofReal_sub, ofReal_one] at h
    change ‖W η‖ ≤ ∫ s : ℝ in 0..1, (1 - s) * (e * (C + D * s)) at h
    simp_rw [show ∀ s : ℝ, (1 - s) * (e * (C + D * s)) =
      e * (C * (1 - s) + D * ((1 - s) * s)) by intro s; ring] at h
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hS₁.const_mul _) (hSW.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_sub_unit, integral_one_sub_mul_id] at h
    exact h.trans_eq (by ring)
  have hWg : ‖W g‖ ≤ 30 / 59 := by
    have h := norm_radial_moment_le (w := fun s => 1 - s) (B := fun _ => 60 / 59)
      (continuous_const.sub continuous_id) continuous_const (fun _ hs => sub_nonneg.mpr hs.2) hG
    rw [intervalIntegral.integral_mul_const, integral_one_sub_unit] at h
    simp only [ofReal_sub, ofReal_one] at h
    change ‖W g‖ ≤ _ at h
    exact h.trans_eq (by norm_num)
  have hTη : ‖T η‖ ≤ e * (A / 2 + B / 3) := by
    have h := norm_radial_moment_le (w := id) continuous_id hCR (fun _ hs => hs.1) hηR
    change ‖T η‖ ≤ ∫ s : ℝ in 0..1, s * (e * (A + B * s)) at h
    simp_rw [show ∀ s : ℝ, s * (e * (A + B * s)) = e * (A * s + B * s ^ 2) by
      intro s; ring] at h
    have hSq : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 :=
      (continuous_id.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hI.const_mul _) (hSq.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow] at h
    exact h.trans_eq (by ring)
  have hL := norm_limiting_product_disk ht₁ hr.1 hr.2 hq.1 hq.2 hsmall
  have hJL : ‖J L‖ ≤ 1 := hL.1
  have hTnonneg : 0 ≤ T₀ := ht.le.trans hT₀
  have htN : ‖(t : ℂ)‖ ≤ T₀ := by rw [norm_real, Real.norm_of_nonneg ht.le]; exact hT₀
  have hdN : ‖d‖ ≤ 1 := by
    dsimp only [d]
    rw [norm_real, Real.norm_of_nonneg (by unfold betaD; positivity)]
    exact (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hCoeff : ‖coeff‖ ≤ T₀^2 / (k : ℝ) := betaD_sub_one_bound_tsq ht ht₁ hT₀ hk₀
  have hA : ‖r * T η‖ ≤ R * (A / 2 + B / 3) * e := by
    rw [norm_mul]
    exact (mul_le_mul hR hTη (norm_nonneg _) hR₀).trans_eq (by ring)
  have hB : ‖(t : ℂ) * (J η * W g + d * J L * W η)‖ ≤
      T₀ * ((A + B / 2) * (30 / 59) + (C / 2 + D / 6)) * e := by
    rw [norm_mul]
    refine (mul_le_mul htN (norm_add_le _ _) (norm_nonneg _) (ht.le.trans hT₀)).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ T₀ * ((e * (A + B / 2)) * (30 / 59) + 1 * 1 * (e * (C / 2 + D / 6))) := by gcongr
      _ = _ := by ring
  have hC : ‖coeff * (J L * W L - 1 / 2)‖ ≤ (73 / 100) * T₀^2 * e := by
    rw [norm_mul]
    calc
      _ ≤ (T₀^2 / (k : ℝ)) * ((73 / 100) * (1 - t)) :=
        mul_le_mul hCoeff hL.2.2 (norm_nonneg _) (by positivity)
      _ = _ := by unfold e; ring
  have hEq : complexErrorNumerator t k z - coeff * (1 / 2) =
      r * T η + (t : ℂ) * (J η * W g + d * J L * W η) + coeff * (J L * W L - 1 / 2) := by
    simp only [complexErrorNumerator, r, q, J, W, T, η, L, d, coeff, g]
    ring
  change ‖complexErrorNumerator t k z - coeff * (1 / 2)‖ ≤
    (R * (A / 2 + B / 3) + T₀ * ((A + B / 2) * (30 / 59) + (C / 2 + D / 6)) + (73 / 100) * T₀^2) * e
  rw [hEq]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC)).trans_eq (by ring)

private theorem norm_complexSmoothError_on_unit_sphere_of_bound {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (low : Bool) (hT : t ≤ if low then 17 / 20 else 1) {k : ℕ}
    (hk : 59 ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖complexSmoothError t k z‖ ≤ (if low then 174 / 100 else 2064 / 1000) * ((1 - t) / (k : ℝ)) := by
  let e := (1 - t)/(k : ℝ)
  let N := complexErrorNumerator t k
  let C := (t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1) * (1 / 2)
  have he : 0 < e := by dsimp [e]; positivity
  have hnorm (w : ℂ) : ‖complexBetaAngle w‖ = Real.exp w.im := by
    rw [complexBetaAngle, norm_exp]; simp [mul_re]
  have hsum (w : ℂ) (hw : ‖w‖ = 1) (hwi : 0 ≤ w.im) :
      ‖N w-C‖ + ‖N (-w)-C‖ ≤ 2 * ((if low then 174/100 else 2064/1000) * (82/100)) * e := by
    let r := ‖complexBetaAngle w‖
    let s := ‖complexBetaAngle (-w)‖
    have hs : s ≤ 1 := by
      dsimp only [s]; rw [hnorm, Complex.neg_im, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrs : r*s = 1 := by dsimp [r,s]; rw [hnorm, hnorm, neg_im, ← Real.exp_add]; simp
    have hs0 : 0 ≤ s := norm_nonneg _
    have hbig : r ≤ 68/25 := by
      dsimp only [r]; rw [hnorm]
      exact ((Real.exp_le_exp.mpr ((im_le_norm w).trans hw.le)).trans Real.exp_one_lt_d9.le).trans (by norm_num)
    have hbound (R S : ℝ) (hR : r ≤ R) (hS : s ≤ S) (hR0 : 0 ≤ R) (hS0 : 0 ≤ S) :=
      And.intro
        (norm_disk_centered_numerator ht ht₁ hT hk hw.le hR hS
           (b := R/2) (c := S/2) (by positivity) (by positivity) (.inr hs))
        (norm_disk_centered_numerator ht ht₁ hT hk (z := -w) (by rw [norm_neg, hw]) hS
           (by simpa only [neg_neg] using hR) (b := S/2) (c := R/2) (by positivity) (by positivity) (.inl hs))
    by_cases h₁ : r ≤ 8/5
    · obtain ⟨ha,hb⟩ := hbound (8/5) 1 h₁ hs (by norm_num) (by norm_num)
      dsimp only at ha hb
      change ‖N w - C‖ ≤ _ at ha
      change ‖N (-w) - C‖ ≤ _ at hb
      cases low <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha hb ⊢ <;> linarith only [ha,hb,he]
    have hs₁ : s ≤ 5/8 := by
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h₁) hs0, hrs]
    by_cases h₂ : r ≤ 23/10
    · obtain ⟨ha,hb⟩ := hbound (23/10) (5/8) h₂ hs₁ (by norm_num) (by norm_num)
      dsimp only at ha hb
      change ‖N w - C‖ ≤ _ at ha
      change ‖N (-w) - C‖ ≤ _ at hb
      cases low <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha hb ⊢ <;> linarith only [ha,hb,he]
    have hs₂ : s ≤ 10/23 := by
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h₂) hs0, hrs]
    obtain ⟨ha,hb⟩ := hbound (68/25) (10/23) hbig hs₂ (by norm_num) (by norm_num)
    dsimp only at ha hb
    change ‖N w - C‖ ≤ _ at ha
    change ‖N (-w) - C‖ ≤ _ at hb
    cases low <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha hb ⊢ <;> linarith only [ha,hb,he]
  have hN : ‖N z - C‖ + ‖N (-z) - C‖ ≤ 2 * ((if low then 174/100 else 2064/1000) * (82/100)) * e := by
    rcases le_total 0 z.im with h|h
    · exact hsum z hz h
    · simpa only [neg_neg, add_comm] using hsum (-z) (by simpa using hz) (by simpa using h)
  have hz' : z ≠ 0 := by intro hz'; simp [hz'] at hz
  have hsin := norm_sin_ge_on_unit_sphere hz
  have hNum : ‖oddErrorNumerator t k z‖ ≤ ((if low then 174/100 else 2064/1000) * (82/100)) * e := by
    unfold oddErrorNumerator
    change ‖I / 2 * (N z - N (-z))‖ ≤ _
    have hHalf : ‖I / (2 : ℂ)‖ = (1 / 2 : ℝ) := by rw [norm_div, norm_I]; norm_num
    rw [show N z - N (-z) = (N z - C) - (N (-z) - C) by ring, norm_mul, hHalf]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans hN) (by norm_num)).trans_eq (by ring)
  rw [complexSmoothError_eq_quotient t k hz', norm_div, div_le_iff₀ (by linarith)]
  change _ ≤ ((if low then 174/100 else 2064/1000)) * e * ‖sin z‖
  cases low <;> simp only [Bool.false_eq_true, ↓reduceIte] at hNum ⊢ <;>
    nlinarith only [hNum, mul_le_mul_of_nonneg_right hsin he.le]

private theorem norm_complexSmoothError_on_unit_sphere_low {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hT : t ≤ 17 / 20) {k : ℕ}
    (hk : 59 ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖complexSmoothError t k z‖ ≤ (174 / 100) * ((1 - t) / (k : ℝ)) := by
  simpa using norm_complexSmoothError_on_unit_sphere_of_bound ht ht₁ true hT hk hz

private theorem norm_complexSmoothError_on_unit_sphere_all {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hT : t ≤ 1) {k : ℕ}
    (hk : 59 ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖complexSmoothError t k z‖ ≤ (2064 / 1000) * ((1 - t) / (k : ℝ)) := by
  simpa using norm_complexSmoothError_on_unit_sphere_of_bound ht ht₁ false hT hk hz

private theorem norm_complexSmoothError_lt_of_sphere {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) {B M : ℝ} (hBM : B < M)
    {k : ℕ} (hk : 59 ≤ k)
    (hSphere : ∀ w : ℂ, ‖w‖ = 1 → ‖complexSmoothError t k w‖ ≤ B * ((1 - t) / (k : ℝ)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖complexSmoothError t k z‖ < M * ((1 - t) / (k : ℝ)) := by
  have hk₀ : 0 < k := by omega
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hd := (complexSmoothError_differentiableOn ht ht₁ hk₀).mono
    (Metric.closedBall_subset_ball (x := (0 : ℂ)) hπ)
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hd.diffContOnCl_ball subset_rfl)
    (C := B * ((1 - t) / (k : ℝ)))
    (fun w hw => hSphere w (by
      have h := Metric.frontier_ball_subset_sphere hw
      simpa [Metric.mem_sphere] using h)) (subset_closure hz)
  exact hm.trans_lt (mul_lt_mul_of_pos_right hBM (by positivity))

private theorem norm_complexSmoothError_lt_low {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hT : t ≤ 17 / 20)
    {k : ℕ} (hk : 59 ≤ k) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖complexSmoothError t k z‖ < (7 / 4) * ((1 - t) / (k : ℝ)) := by
  exact norm_complexSmoothError_lt_of_sphere ht ht₁ (by norm_num : (174/100 : ℝ) < 7/4) hk
    (fun _ h => norm_complexSmoothError_on_unit_sphere_low ht ht₁ hT hk h) hz

private theorem norm_complexSmoothError_lt_all {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hT : t ≤ 1)
    {k : ℕ} (hk : 59 ≤ k) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖complexSmoothError t k z‖ < (413 / 200) * ((1 - t) / (k : ℝ)) := by
  exact norm_complexSmoothError_lt_of_sphere ht ht₁ (by norm_num : (2064/1000 : ℝ) < 413/200) hk
    (fun _ h => norm_complexSmoothError_on_unit_sphere_all ht ht₁ hT hk h) hz

private theorem smooth_error_sub_endpoint_bound_of_disk_bound
    {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 59 ≤ k) {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hu : 0 < u) (hu' : u ≤ 9/10)
    {p C : ℝ} (hp : p < 1) (huSq : u^2 ≤ p) (hC : 1 + (C*p)^2/4 ≤ C) (hC0 : 0 ≤ C)
    (hBound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖complexSmoothError t k z‖ < M₀ * ((1 - t) / (k : ℝ))) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) -
        normalizedBetaSmoothErrorAtZero t k| ≤
      (C * (215/100) * (M₀)) * ((1 - t) / (k : ℝ)) * (1 - Real.cos u) := by
  have hk₀ : 0 < k := by omega
  have hπ : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : Real.sin u ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hu (by linarith)).ne'
  exact abs_normalizedBetaSmoothError_sub_endpoint_le_of_disk ht ht₁ hk hM₀ hu hu' hp huSq hC hC0
    ((complexSmoothError_differentiableOn ht ht₁ hk₀).mono
      (Metric.ball_subset_ball hπ.le))
    (complexSmoothError_even t k) hBound
    (complexSmoothError_zero ht ht₁ hk₀)
    (complexSmoothError_real ht ht₁ hk₀ hu.ne' hsin hcos)

private theorem smooth_error_sub_endpoint_bound
    {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 65 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 9/10)
    {p C : ℝ} (hp : p < 1) (huSq : u^2 ≤ p) (hC : 1 + (C*p)^2/4 ≤ C) (hC0 : 0 ≤ C) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) -
        normalizedBetaSmoothErrorAtZero t k| ≤
      (C * (215/100) * (413/200)) * ((1 - t) / (k : ℝ)) * (1 - Real.cos u) := by
  exact smooth_error_sub_endpoint_bound_of_disk_bound ht ht₁ (by omega : 59 ≤ k)
    (by norm_num : (0 : ℝ) < 413/200) hu hu' hp huSq hC hC0
    (fun _ hz => norm_complexSmoothError_lt_all ht ht₁ ht₁.le (by omega : 59 ≤ k) hz)

private theorem smooth_error_sub_endpoint_bound_ge_113
    {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 111 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 73 / 100) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) -
        normalizedBetaSmoothErrorAtZero t k| ≤
      (41 / 5) * ((1 - t) / (k : ℝ)) * (1 - Real.cos u) := by
  have h := smooth_error_sub_endpoint_bound ht ht₁ (by omega : 65 ≤ k) hu
    (by linarith : u ≤ 9/10) (p := (81/100)^2) (C := 115/100) (by norm_num)
    (by gcongr; linarith) (by norm_num) (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (sub_nonneg.mpr (Real.cos_le_one u)))

/-- The short-arc difference from the removable endpoint is at most
  `8.2 ε (1-cos u)`. -/
theorem abs_normalizedBetaSmoothError_sub_endpoint_le
    {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 129 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 73 / 100) :
    |normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u) -
        normalizedBetaSmoothErrorAtZero t k| ≤
      (41 / 5) * ((1 - t) / (k : ℝ)) * (1 - Real.cos u) := by
  exact smooth_error_sub_endpoint_bound_ge_113 ht ht₁ (by omega : 111 ≤ k) hu hu'

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
