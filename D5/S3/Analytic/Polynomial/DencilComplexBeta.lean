/- GID: D5/S3/Analytic/Polynomial/DencilComplexBeta
   generality: P
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilComplexBeta
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Holomorphic continuation of the two Euler beta kernels. -/

module

public import D5.S3.Analytic.Polynomial.DencilBetaIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# The complex Euler beta split for Dencil's terminating polynomial

The real split in [Section 20.1](https://arxiv.org/html/2612.04540v1#S20.SS1)
extends to the slit plane by differentiation under the integral and the identity theorem.
The beta weights contain all endpoint singularities on each compact parameter disk.
-/

open Set MeasureTheory intervalIntegral Complex Polynomial Filter
open scoped Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

/-- The first unnormalized beta kernel integral from Dencil, Section 20.1,
in the equivalent form that absorbs the positive power of the integration variable. -/
def complexBetaLeft (t : ℝ) (m : ℕ) (r : ℂ) : ℂ :=
  ∫ y : ℝ in 0..1, ((y ^ m * (1 - y) ^ (-t) : ℝ) : ℂ) *
    ((y : ℂ) + r) ^ (t : ℂ)

/-- The second unnormalized beta kernel integral, with principal complex power. -/
def complexBetaRight (t : ℝ) (m : ℕ) (r : ℂ) : ℂ :=
  ∫ y : ℝ in 0..1, ((y ^ m * (1 - y) ^ t : ℝ) : ℂ) *
    (1 + r * (y : ℂ)) ^ ((-t : ℝ) : ℂ)

private theorem add_real_mem_slit {r : ℂ} (hr : r ∈ slitPlane) {y : ℝ}
    (hy : 0 ≤ y) : (y : ℂ) + r ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hr ⊢
  simp only [add_re, add_im, ofReal_re, ofReal_im, zero_add]
  exact hr.imp (fun h => add_pos_of_nonneg_of_pos hy h) id

private theorem one_add_mul_real_mem_slit {r : ℂ} (hr : r ∈ slitPlane) {y : ℝ}
    (hy : 0 ≤ y) : 1 + r * (y : ℂ) ∈ slitPlane := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  rw [mem_slitPlane_iff] at hr ⊢
  simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re,
    ofReal_im, mul_zero, sub_zero, zero_add]
  exact hr.imp (fun h => by positivity) (fun h => mul_ne_zero h hy.ne')

private theorem weight_intervalIntegrable (s : ℝ) (hs : -1 < s) (m : ℕ) :
    IntervalIntegrable (fun y : ℝ => y ^ m * (1 - y) ^ s) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hs).comp_sub_left 1
  have h' : IntervalIntegrable (fun y : ℝ => (1 - y) ^ s) volume 0 1 := by
    simpa using h.symm
  exact h'.continuousOn_mul (continuous_id.pow m).continuousOn

-- A continuous kernel and its complex derivative are bounded on a common compact
-- parameter disk times the closed integration interval. The resulting dominator
-- is a constant times the norm of the integrable weight.
private theorem weighted_kernel_hasDerivAt
    (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 1)
    (K D : ℂ × ℝ → ℂ) {r : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hK : ContinuousOn K (Metric.closedBall r ε ×ˢ Icc 0 1))
    (hD : ContinuousOn D (Metric.closedBall r ε ×ˢ Icc 0 1))
    (hd : ∀ z ∈ Metric.closedBall r ε, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun z => K (z, y)) (D (z, y)) z) :
    HasDerivAt (fun z => ∫ y : ℝ in 0..1, (w y : ℂ) * K (z, y))
      (∫ y : ℝ in 0..1, (w y : ℂ) * D (r, y)) r := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hwi : Integrable w μ := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hw
  have hc : IsCompact (Metric.closedBall r ε ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall r ε).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hc.bddAbove_image hK.norm
  obtain ⟨L, hL⟩ := hc.bddAbove_image hD.norm
  have hr : r ∈ Metric.closedBall r ε := Metric.mem_closedBall_self hε.le
  have hmeas (F : ℂ × ℝ → ℂ)
      (hF : ContinuousOn F (Metric.closedBall r ε ×ˢ Icc 0 1))
      (z : ℂ) (hz : z ∈ Metric.closedBall r ε) :
      AEStronglyMeasurable (fun y : ℝ => (w y : ℂ) * F (z, y)) μ := by
    apply (Complex.continuous_ofReal.comp_aestronglyMeasurable hwi.aestronglyMeasurable).mul
    exact (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨hz, hy⟩)).aestronglyMeasurable measurableSet_Icc
  have hFint : Integrable (fun y : ℝ => (w y : ℂ) * K (r, y)) μ := by
    apply (hwi.norm.mul_const (max M 0)).mono' (hmeas K hK r hr)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left ((hM ⟨(r, y), ⟨hr, hy⟩, rfl⟩).trans (le_max_left _ _))
      (norm_nonneg _)
  have hnhds : Metric.closedBall r ε ∈ 𝓝 r := Metric.closedBall_mem_nhds r hε
  have h := _root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Metric.closedBall r ε) (x₀ := r)
    (F := fun z y => (w y : ℂ) * K (z, y))
    (F' := fun z y => (w y : ℂ) * D (z, y))
    (bound := fun y => ‖w y‖ * max L 0)
    hnhds
    (Filter.eventually_of_mem hnhds (hmeas K hK))
    hFint (hmeas D hD r hr)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy z hz
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left
        ((hL ⟨(z, y), ⟨hz, hy⟩, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
    (hwi.norm.mul_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy z hz
      exact (hd z hz y hy).const_mul (w y : ℂ))
  simpa only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, μ]
    using h.2

private theorem weighted_affine_cpow_hasDerivAt
    (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 1)
    (a b : ℝ → ℂ) (ha : Continuous a) (hb : Continuous b) (p : ℂ)
    (hslit : ∀ z ∈ slitPlane, ∀ y ∈ Icc (0 : ℝ) 1, a y + z * b y ∈ slitPlane)
    {r : ℂ} (hr : r ∈ slitPlane) :
    HasDerivAt (fun z => ∫ y : ℝ in 0..1, (w y : ℂ) * (a y + z * b y) ^ p)
      (∫ y : ℝ in 0..1, (w y : ℂ) * (p * (a y + r * b y) ^ (p - 1) * b y)) r := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_slitPlane.mem_nhds hr)
  have hhalf : 0 < δ / 2 := by positivity
  have hsub : Metric.closedBall r (δ / 2) ⊆ slitPlane := fun z hz =>
    hball (Metric.closedBall_subset_ball (by linarith) hz)
  let A : ℂ × ℝ → ℂ := fun q => a q.2 + q.1 * b q.2
  have hA : Continuous A :=
    (ha.comp continuous_snd).add (continuous_fst.mul (hb.comp continuous_snd))
  have hpow (c : ℂ) : ContinuousOn (fun q => A q ^ c)
      (Metric.closedBall r (δ / 2) ×ˢ Icc (0 : ℝ) 1) := by
    intro q hq
    have hqslit : A q ∈ slitPlane := hslit q.1 (hsub hq.1) q.2 hq.2
    exact ((continuousAt_cpow_const (b := c) hqslit).comp hA.continuousAt).continuousWithinAt
  exact weighted_kernel_hasDerivAt w hw (fun q => A q ^ p)
    (fun q => p * A q ^ (p - 1) * b q.2) hhalf (hpow p)
    ((continuousOn_const.mul (hpow (p - 1))).mul (hb.comp continuous_snd).continuousOn)
    (fun z hz y hy => by
      exact ((hasDerivAt_const z (a y)).add ((hasDerivAt_id z).mul_const (b y))).cpow_const
        (hslit z (hsub hz) y hy) |>.congr_deriv (by simp [A]))

/-- The first kernel is holomorphic at every point of the slit plane. -/
theorem hasDerivAt_complexBetaLeft (t : ℝ) (ht : t < 1) (m : ℕ)
    {r : ℂ} (hr : r ∈ slitPlane) :
    HasDerivAt (complexBetaLeft t m)
      (∫ y : ℝ in 0..1, ((y ^ m * (1 - y) ^ (-t) : ℝ) : ℂ) *
        ((t : ℂ) * ((y : ℂ) + r) ^ ((t : ℂ) - 1))) r := by
  unfold complexBetaLeft
  simpa only [mul_one] using
    (weighted_affine_cpow_hasDerivAt (fun y => y ^ m * (1 - y) ^ (-t))
      (weight_intervalIntegrable (-t) (by linarith) m)
      (fun y => (y : ℂ)) (fun _ => 1) continuous_ofReal continuous_const (t : ℂ)
      (fun z hz y hy => by simpa using add_real_mem_slit hz hy.1) hr)

/-- The second kernel is holomorphic at every point of the slit plane. -/
theorem hasDerivAt_complexBetaRight (t : ℝ) (ht : -1 < t) (m : ℕ)
    {r : ℂ} (hr : r ∈ slitPlane) :
    HasDerivAt (complexBetaRight t m)
      (∫ y : ℝ in 0..1, ((y ^ m * (1 - y) ^ t : ℝ) : ℂ) *
        (((-t : ℝ) : ℂ) * (1 + r * (y : ℂ)) ^ (((-t : ℝ) : ℂ) - 1) * (y : ℂ))) r := by
  exact weighted_affine_cpow_hasDerivAt (fun y => y ^ m * (1 - y) ^ t)
    (weight_intervalIntegrable t ht m) (fun _ => 1) (fun y => (y : ℂ))
    continuous_const continuous_ofReal ((-t : ℝ) : ℂ)
    (fun z hz y hy => one_add_mul_real_mem_slit hz hy.1) hr

/-- The first integral also has the beta-density form in equation (20.2).
The variable (y) is positive almost everywhere, so scaling the principal power
by (y) uses the logarithm law for a positive real multiplier. -/
theorem complexBetaLeft_eq_principal (t : ℝ) (m : ℕ) {r : ℂ} (hr : r ∈ slitPlane) :
    complexBetaLeft t m r =
      ∫ y : ℝ in 0..1, ((y ^ ((m : ℝ) + t) * (1 - y) ^ (-t) : ℝ) : ℂ) *
        (1 + r / (y : ℂ)) ^ (t : ℂ) := by
  unfold complexBetaLeft
  apply integral_congr_Ioo_of_le zero_le_one
  intro y hy
  dsimp only
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.1.ne'
  have hbase : (y : ℂ) + r ≠ 0 := slitPlane_ne_zero (add_real_mem_slit hr hy.1.le)
  have hmul : (y : ℂ) * (1 + r / (y : ℂ)) = (y : ℂ) + r := by
    field_simp
  have hne : 1 + r / (y : ℂ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hbase hmul.symm
  have hpow : ((y : ℂ) + r) ^ (t : ℂ) =
      (y : ℂ) ^ (t : ℂ) * (1 + r / (y : ℂ)) ^ (t : ℂ) := by
    rw [← hmul, Complex.cpow_def_of_ne_zero (mul_ne_zero hy' hne),
      Complex.log_ofReal_mul hy.1 hne, add_mul, Complex.exp_add,
      Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hy',
      Complex.ofReal_log hy.1.le]
  rw [hpow, ← Complex.ofReal_cpow hy.1.le, Real.rpow_add hy.1,
    Real.rpow_natCast, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  ring


private theorem complexBetaLeft_ofReal (t : ℝ) (m : ℕ) {R : ℝ} (hR : 0 < R) :
    complexBetaLeft t m (R : ℂ) =
      ((∫ y : ℝ in 0..1, y ^ ((m : ℝ) + t) * (1 - y) ^ (-t) * (1 + R / y) ^ t : ℝ) : ℂ) := by
  rw [complexBetaLeft, ← intervalIntegral.integral_ofReal]
  apply integral_congr_Ioo_of_le zero_le_one
  intro y hy
  dsimp only
  have hy₀ := hy.1
  have hyR : 0 ≤ y + R := by positivity
  have hyRatio : 0 ≤ 1 + R / y := by positivity
  rw [← Complex.ofReal_add, ← Complex.ofReal_cpow hyR, ← Complex.ofReal_mul]
  congr 1
  rw [Real.rpow_add hy.1, Real.rpow_natCast, show
    (y + R) ^ t = y ^ t * (1 + R / y) ^ t by
      rw [← Real.mul_rpow hy.1.le hyRatio]
      congr 1
      field_simp]
  ring

private theorem complexBetaRight_ofReal (t : ℝ) (m : ℕ) {R : ℝ} (hR : 0 < R) :
    complexBetaRight t m (R : ℂ) =
      ((∫ y : ℝ in 0..1, y ^ m * (1 - y) ^ t * (1 + R * y) ^ (-t) : ℝ) : ℂ) := by
  rw [complexBetaRight, ← intervalIntegral.integral_ofReal]
  apply integral_congr_Ioo_of_le zero_le_one
  intro y hy
  dsimp only
  have hy₀ := hy.1
  have hbase : 0 ≤ 1 + R * y := by positivity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_cpow hbase, ← Complex.ofReal_mul]

/-- The exact complex decomposition of Section 20.1 on the entire plane slit along
the nonpositive real ray. The two integrals are unnormalized, and the power of
the radius is the principal complex power. -/
theorem eval_secondDerivative_neg_eq_complexBetaSplit
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (m : ℕ) (hm : Odd m)
    {r : ℂ} (hr : r ∈ slitPlane) :
    ((derivative (derivative (terminatingPolynomial (1 + t) (m + 2)))).map
      Complex.ofRealHom).eval (-r) =
      ((normalizer (1 + t) (m + 2) * t * ((m : ℝ) + 1) / ((m : ℝ) + 1 + t) /
        realBetaIntegral (1 - t) ((m : ℝ) + 1 + t) : ℝ) : ℂ) * (1 + r)⁻¹ *
        (complexBetaLeft t m r - r ^ (((m : ℝ) + 1 + t : ℝ) : ℂ) * complexBetaRight t m r) := by
  let P := derivative (derivative (terminatingPolynomial (1 + t) (m + 2)))
  let C : ℝ := normalizer (1 + t) (m + 2) * t * ((m : ℝ) + 1) /
    ((m : ℝ) + 1 + t) / realBetaIntegral (1 - t) ((m : ℝ) + 1 + t)
  let f : ℂ → ℂ := fun z => (P.map Complex.ofRealHom).eval (-z)
  let g : ℂ → ℂ := fun z => (C : ℂ) * (1 + z)⁻¹ *
    (complexBetaLeft t m z - z ^ (((m : ℝ) + 1 + t : ℝ) : ℂ) * complexBetaRight t m z)
  change f r = g r
  have hreal (R : ℝ) (hR : 0 < R) : f (R : ℂ) = g (R : ℂ) := by
    have h := congrArg Complex.ofReal (eval_secondDerivative_neg_eq_betaSplit t ht ht₁ m hm hR)
    change ((P.eval (-R) : ℝ) : ℂ) = _ at h
    dsimp [f, g]
    rw [← Complex.ofReal_neg]
    change (P.map Complex.ofRealHom).eval (Complex.ofRealHom (-R)) = _
    rw [Polynomial.eval_map_apply, complexBetaLeft_ofReal t m hR,
      complexBetaRight_ofReal t m hR, ← Complex.ofReal_cpow hR.le,
      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    exact h
  have hf : AnalyticOnNhd ℂ f slitPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_slitPlane
    exact ((P.map Complex.ofRealHom).differentiable.comp differentiable_neg).differentiableOn
  have hg : AnalyticOnNhd ℂ g slitPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_slitPlane
    intro z hz
    have hden : 1 + z ≠ 0 := slitPlane_ne_zero (by
      simpa using add_real_mem_slit hz (show (0 : ℝ) ≤ 1 by norm_num))
    have h₁ := (hasDerivAt_complexBetaLeft t ht₁ m hz).differentiableAt
    have h₂ := (hasDerivAt_complexBetaRight t (by linarith) m hz).differentiableAt
    have hpow := (Complex.hasStrictDerivAt_cpow_const
      (c := (((m : ℝ) + 1 + t : ℝ) : ℂ)) hz).hasDerivAt.differentiableAt
    exact ((differentiableAt_const (C : ℂ)).mul
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id |>.inv hden)).mul
      (h₁.sub (hpow.mul h₂)) |>.differentiableWithinAt
  have hconn : IsPathConnected slitPlane :=
    starConvex_one_slitPlane.isPathConnected one_mem_slitPlane
  apply hf.eqOn_of_preconnected_of_mem_closure hg
    hconn.isConnected.isPreconnected one_mem_slitPlane _ hr
  rw [Metric.mem_closure_iff]
  intro ε hε
  let R : ℝ := 1 + ε / 2
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨(R : ℂ), ⟨hreal R hR, ?_⟩, ?_⟩
  · change (R : ℂ) ≠ 1
    exact_mod_cast (show R ≠ 1 by dsimp [R]; linarith)
  · rw [← Complex.ofReal_one, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    rw [Real.norm_eq_abs, abs_of_nonpos (by dsimp [R]; linarith)]
    dsimp [R]
    linarith

private theorem eval_neg_radial (P : ℂ[X]) (r : ℂ) :
    -P.derivative.eval (-r) = -P.derivative.eval 0 +
      r * (∫ s : ℝ in 0..1, P.derivative.derivative.eval (-(s : ℂ) * r)) ∧
    P.eval (-r) = P.eval 0 - r * P.derivative.eval 0 +
      r ^ 2 * (∫ s : ℝ in 0..1, (1 - (s : ℂ)) *
        P.derivative.derivative.eval (-(s : ℂ) * r)) := by
  have hEval (Q : ℂ[X]) (s : ℝ) :
      HasDerivAt (fun x : ℝ => Q.eval (-(x : ℂ) * r))
        (Q.derivative.eval (-(s : ℂ) * r) * -r) s := by
    have h := (Q.hasDerivAt (-(s : ℂ) * r)).comp (s : ℂ)
      ((hasDerivAt_id (s : ℂ)).neg.mul_const r)
    simpa only [Function.comp_apply, Pi.neg_apply, id_eq, neg_mul, one_mul] using h.comp_ofReal
  have hContinuous : Continuous
      (fun s : ℝ => P.derivative.derivative.eval (-(s : ℂ) * r)) :=
    P.derivative.derivative.continuous.comp (continuous_ofReal.neg.mul continuous_const)
  constructor
  · have hDeriv (s : ℝ) : HasDerivAt (fun x : ℝ => -P.derivative.eval (-(x : ℂ) * r))
        (r * P.derivative.derivative.eval (-(s : ℂ) * r)) s :=
      (hEval P.derivative s).neg.congr_deriv (by ring)
    have h := integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s)
      (continuous_const.mul hContinuous |>.intervalIntegrable 0 1)
    simp only [intervalIntegral.integral_const_mul, ofReal_zero, neg_zero, zero_mul, ofReal_one,
      neg_one_mul] at h
    linear_combination -h
  · have hWeight (s : ℝ) : HasDerivAt (fun x : ℝ => 1 - (x : ℂ)) (-1) s := by
      simpa only [id_eq] using
        ((hasDerivAt_id (s : ℂ)).const_sub (1 : ℂ)).comp_ofReal
    have hDeriv (s : ℝ) : HasDerivAt
        (fun x : ℝ => P.eval (-(x : ℂ) * r) -
          (1 - (x : ℂ)) * r * P.derivative.eval (-(x : ℂ) * r))
        (r ^ 2 * ((1 - (s : ℂ)) * P.derivative.derivative.eval (-(s : ℂ) * r))) s :=
      ((hEval P s).sub ((hWeight s).mul_const r |>.mul (hEval P.derivative s))).congr_deriv
        (by ring)
    have h := integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s)
      (continuous_const.mul ((continuous_const.sub continuous_ofReal).mul hContinuous)
        |>.intervalIntegrable 0 1)
    simp only [intervalIntegral.integral_const_mul, ofReal_zero, neg_zero, zero_mul, sub_zero,
      one_mul, ofReal_one, sub_self, neg_one_mul] at h
    linear_combination -h

private theorem terminatingPolynomial_coeff_eq (α : ℝ) {n j : ℕ} (hj : j ≤ n) :
    (terminatingPolynomial α n).coeff j = coeff α n j := by
  classical
  rw [terminatingPolynomial, finsetSum_coeff, Finset.sum_eq_single j]
  · exact coeff_monomial_same _ _
  · exact fun k _ hk => coeff_monomial_of_ne _ hk.symm
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim

private theorem positive_mul_mem_slitPlane {r : ℂ} (hr : r ∈ slitPlane) {s : ℝ}
    (hs : 0 < s) : (s : ℂ) * r ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hr ⊢
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  exact hr.imp (mul_pos hs) (mul_ne_zero hs.ne')

/-- Radial integration of the complex beta split gives the first derivative and
the polynomial with its constant and linear coefficients restored. -/
theorem eval_radial_eq_complexBetaSplit
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (m : ℕ) (hm : Odd m)
    {r : ℂ} (hr : r ∈ slitPlane) :
    let P := (terminatingPolynomial (1 + t) (m + 2)).map Complex.ofRealHom
    let A : ℂ := (normalizer (1 + t) (m + 2) : ℝ)
    let C : ℂ := (normalizer (1 + t) (m + 2) * t * ((m : ℝ) + 1) /
      ((m : ℝ) + 1 + t) / realBetaIntegral (1 - t) ((m : ℝ) + 1 + t) : ℝ)
    let K := fun z : ℂ => (1 + z)⁻¹ *
      (complexBetaLeft t m z - z ^ (((m : ℝ) + 1 + t : ℝ) : ℂ) * complexBetaRight t m z)
    (-P.derivative.eval (-r)) = A + r * C * (∫ s : ℝ in 0..1, K ((s : ℂ) * r)) ∧
    P.eval (-r) = 1 + r * A + r ^ 2 * C *
      (∫ s : ℝ in 0..1, (1 - (s : ℂ)) * K ((s : ℂ) * r)) := by
  dsimp only
  set P := (terminatingPolynomial (1 + t) (m + 2)).map Complex.ofRealHom
  set A := Complex.ofReal (normalizer (1 + t) (m + 2))
  set C := Complex.ofReal (normalizer (1 + t) (m + 2) * t * ((m : ℝ) + 1) /
    ((m : ℝ) + 1 + t) / realBetaIntegral (1 - t) ((m : ℝ) + 1 + t))
  set K := fun z : ℂ => (1 + z)⁻¹ *
    (complexBetaLeft t m z - z ^ (((m : ℝ) + 1 + t : ℝ) : ℂ) * complexBetaRight t m z)
  have hZero : P.eval 0 = 1 := by
    simp [P, ← coeff_zero_eq_eval_zero, terminatingPolynomial_coeff_eq _ (Nat.zero_le _), coeff]
  have hLinear : P.derivative.eval 0 = -A := by
    simp [P, A, ← coeff_zero_eq_eval_zero, coeff_derivative,
      terminatingPolynomial_coeff_eq _ (show 1 ≤ m + 2 by omega), coeff_one, normalizer, neg_div]
  have hSplit (s : ℝ) (hs : 0 < s) :
      P.derivative.derivative.eval (-(s : ℂ) * r) = C * K ((s : ℂ) * r) := by
    have h := eval_secondDerivative_neg_eq_complexBetaSplit t ht ht₁ m hm
      (positive_mul_mem_slitPlane hr hs)
    simpa only [P, C, K, derivative_map, neg_mul, mul_assoc] using h
  have hIntegral (w : ℝ → ℂ) :
      (∫ s : ℝ in 0..1, w s * P.derivative.derivative.eval (-(s : ℂ) * r)) =
        C * (∫ s : ℝ in 0..1, w s * K ((s : ℂ) * r)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr_Ioo_of_le zero_le_one
    intro s hs
    dsimp only
    rw [hSplit s hs.1, mul_left_comm]
  obtain ⟨hFirst, hSecond⟩ := eval_neg_radial P r
  have hFirstIntegral := hIntegral (fun _ => 1)
  simp only [one_mul] at hFirstIntegral
  rw [hLinear, neg_neg, hFirstIntegral, ← mul_assoc] at hFirst
  rw [hZero, hLinear, mul_neg, sub_neg_eq_add, hIntegral, ← mul_assoc] at hSecond
  exact ⟨hFirst, hSecond⟩

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
