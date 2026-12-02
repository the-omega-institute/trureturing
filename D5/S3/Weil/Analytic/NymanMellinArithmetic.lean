/- GID: D5/S3/Weil/Analytic/NymanMellinArithmetic
   generality: I
   mirror-B: D5/B/S3/Weil/Analytic/NymanMellinArithmetic
   mirror-E: none(waiver:unbounded-mellin-transform)
   anchors: []
   utility: none
   digest: The arithmetic Mellin symbol and squared norm of the actual continuous Nyman residual. -/

import D5.S3.Weil.Analytic.NymanContinuousRieszRate
import D5.S3.Weil.Analytic.NymanMellinL2
import D5.S3.Weil.Analytic.NymanDampedMobiusRiesz
import D5.S3.Weil.Analytic.NymanCompletionFactorError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The L² Mellin symbol and norm of the actual continuously weighted synthesis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Topology FourierTransform
open Complex Filter MeasureTheory Set Real
open D5.S3.Weil.Analytic.NymanRieszHalflineRate (weighted infinite weighted_mellin)
open D5.S3.Weil.Analytic.NymanMellinL2
  (logarithmicEquiv logWeight logWeightLp_coe_ae mellin_eq_fourier_logWeight integrable_logWeight)
open D5.S3.Weil.ZetaGamma.FormCore.LineFourier (raw_fourier_ae_eq_L2)
open D5.S3.Weil.Analytic.NymanCompletionFactorError (mellinMeasure)
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance (target target_coe_ae)
open D5.S3.Weil.Analytic.NymanContinuousRieszRate (halfline_rate_continuous_weight)
open D5.S3.Weil.Analytic.NymanDampedMobiusRiesz (weighted_mobius_error)
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance (Carrier)
open D5.S3.Observer.Hilbert.NymanTailCentering (squared_norm_integral)

noncomputable section
namespace D5.S3.Weil.Analytic.NymanMellinArithmetic

private theorem critical_fourier_ae (f : Carrier)
    (hf : MellinConvergent (f : ℝ → ℂ) (1 / 2 : ℂ)) :
    (𝓕 (logarithmicEquiv f) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ => mellin (f : ℝ → ℂ) ((1 / 2 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * I) := by
  let g := logarithmicEquiv f
  have hrep : (g : ℝ → ℂ) =ᵐ[volume] logWeight f := logWeightLp_coe_ae f
  have hg : Integrable (g : ℝ → ℂ) := (integrable_logWeight hf).congr hrep.symm
  have hFourier := raw_fourier_ae_eq_L2 hg (Lp.memLp g)
  rw [Lp.toLp_coeFn g (Lp.memLp g)] at hFourier
  filter_upwards [hFourier.symm] with ξ hξ
  rw [mellin_eq_fourier_logWeight, hξ, Real.fourier_congr_ae hrep ξ]

private theorem critical_fourier_limit_ae
    {f : ℕ → Carrier} {g : Carrier} {symbol : ℝ → ℂ}
    (hstrong : Tendsto f atTop (𝓝 g))
    (hintegrable : ∀ n, MellinConvergent (f n : ℝ → ℂ) (1 / 2 : ℂ))
    (hpoint : ∀ ξ, Tendsto (fun n =>
      mellin (f n : ℝ → ℂ) ((1 / 2 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * I))
      atTop (𝓝 (symbol ξ))) :
    (𝓕 (logarithmicEquiv g) : Lp ℂ 2 volume) =ᵐ[volume] symbol := by
  let u (n : ℕ) : Lp ℂ 2 volume := 𝓕 (logarithmicEquiv (f n))
  let v : Lp ℂ 2 volume := 𝓕 (logarithmicEquiv g)
  have hFourierMap : Continuous (fun f : Lp ℂ 2 (volume : Measure ℝ) =>
      (𝓕 f : Lp ℂ 2 volume)) :=
    (Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).continuous
  have hstrong' : Tendsto u atTop (𝓝 v) :=
    (hFourierMap.tendsto _).comp ((logarithmicEquiv.continuous.tendsto g).comp hstrong)
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hstrong').exists_seq_tendsto_ae
  have hae : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ n,
      u n ξ = mellin (f n : ℝ → ℂ) ((1 / 2 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * I) := by
    rw [ae_all_iff]
    exact fun n => critical_fourier_ae (f n) (hintegrable n)
  filter_upwards [hae, hsub] with ξ hξ hsubξ
  have hsymbol := (hpoint ξ).comp hns.tendsto_atTop
  exact tendsto_nhds_unique hsubξ (by simpa only [Function.comp_def, ← hξ] using hsymbol)

private def line (shift t : ℝ) : ℂ := ((1 / 2 + shift : ℝ) : ℂ) + (t : ℂ) * I

private def cutoff (shift X t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ line shift t) *
    (1 - (n : ℂ) / (X : ℂ))

private def finite (e k X x : ℝ) : ℂ := ((x ^ (k * e) : ℝ) : ℂ) * weighted e X x

def continuousSynthesis (e k x : ℝ) : ℂ := ((x ^ (k * e) : ℝ) : ℂ) * infinite e x

private theorem finite_hasMellin {e k : ℝ}
    (he0 : 0 < e) (he1 : e ≤ 1 / 4) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (X t : ℝ) :
    HasMellin (finite e k X) (line 0 t)
      ((-riemannZeta (line ((k-1)*e) t) / line ((k-1)*e) t) * cutoff ((k+1)*e) X t) := by
  have hm : line (k*e) t - (e : ℂ) = line ((k-1)*e) t := by
    unfold line
    push_cast
    ring
  have hp : line (k*e) t + (e : ℂ) = line ((k+1)*e) t := by
    unfold line
    push_cast
    ring
  have hs : line 0 t + ((k*e : ℝ) : ℂ) = line (k*e) t := by
    unfold line
    push_cast
    ring
  have hRe : (line ((k-1)*e) t).re = 1/2 + (k-1)*e := by simp [line]
  have hke0 : 0 ≤ k*e := mul_nonneg hk0 he0.le
  have hke1 : k*e ≤ e := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk1) he0.le]
  have h₀ : 0 < (line (k*e) t - (e : ℂ)).re := by rw [hm, hRe]; nlinarith
  have h₁ : (line (k*e) t - (e : ℂ)).re < 1 := by rw [hm, hRe]; nlinarith
  have hw := weighted_mellin (line (k*e) t) e X h₀ h₁
  change HasMellin (weighted e X) _ _ at hw
  rw [hm, hp] at hw
  change HasMellin (weighted e X) (line (k*e) t)
      ((-riemannZeta (line ((k-1)*e) t) / line ((k-1)*e) t) * cutoff ((k+1)*e) X t) at hw
  let g : ℝ → ℂ := fun x => (x : ℂ) ^ ((k*e : ℝ) : ℂ) • weighted e X x
  have hboxed : HasMellin g (line 0 t)
      ((-riemannZeta (line ((k-1)*e) t) / line ((k-1)*e) t) * cutoff ((k+1)*e) X t) := by
    constructor
    · apply MellinConvergent.cpow_smul.mpr
      rw [hs]
      exact hw.1
    · rw [show g = _ from rfl, mellin_cpow_smul, hs]
      exact hw.2
  have hrep : finite e k X =ᵐ[positiveMeasure] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    simp [finite, g, smul_eq_mul, ofReal_cpow hx0.le]
  obtain ⟨hconv, hvalue⟩ := hboxed
  constructor
  · apply hconv.congr
    filter_upwards [hrep.symm] with x hx
    rw [hx]
  · unfold mellin at hvalue ⊢
    refine (integral_congr_ae ?_).trans hvalue
    filter_upwards [hrep] with x hx
    rw [hx]

private theorem cutoff_tendsto {e k : ℝ} (he0 : 0 < e)
    (hk0 : 0 ≤ k) (hsmall : (k + 1) * e < 1 / 2) (t : ℝ) :
    Tendsto (fun X : ℝ => cutoff ((k+1)*e) X t) atTop
      (𝓝 (riemannZeta (line ((k+1)*e) t))⁻¹) := by
  have hzero (z : ℂ) (hz : 1/2 < z.re) (hpole : z ≠ 1) : riemannZeta z ≠ 0 := by
    intro hzero
    have ht : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp at hz
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (ne_of_gt hz) (riemannHypothesis z hzero ht hpole)
  let d := (k+1)*e/2
  have hd : 0 < d := by dsimp [d]; nlinarith
  have hds : d < (k+1)*e := by dsimp [d]; nlinarith
  obtain ⟨C, _, hC⟩ := weighted_mobius_error hzero hsmall hd hds (δ := 1) (by norm_num)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun X => C * X ^ (-d) * (1 + |t|) ^ (1 : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact hC X t hX
  · simpa only [mul_zero, zero_mul] using
      ((tendsto_rpow_neg_atTop hd).const_mul C).mul_const ((1 + |t|) ^ (1 : ℝ))


private theorem cast_add_one_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

def mellinSymbol (e k t : ℝ) : ℂ :=
  -riemannZeta (line ((k-1)*e) t) / line ((k-1)*e) t *
    (riemannZeta (line ((k+1)*e) t))⁻¹

private theorem actual_mellin_limit_of_lt {e k : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 4)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hsmall : (k + 1) * e < 1 / 2) :
    ∃ hmem : MemLp (continuousSynthesis e k) 2 positiveMeasure,
      ∀ᵐ t ∂(volume : Measure ℝ),
        (𝓕 (logarithmicEquiv (hmem.toLp (continuousSynthesis e k))) : Lp ℂ 2 volume)
          (-t / (2 * Real.pi)) = mellinSymbol e k t := by
  let b := e/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbe : b < e := by dsimp [b]; linarith
  obtain ⟨K, _, hK⟩ :=
    halfline_rate_continuous_weight he1 hb hbe
  obtain ⟨hmem, hcut⟩ := hK k hk0 hk1
  change MemLp (continuousSynthesis e k) 2 positiveMeasure at hmem
  refine ⟨hmem, ?_⟩
  let X (n : ℕ) := (n : ℝ) + 1
  have hX (n : ℕ) : 0 < X n := by dsimp [X]; positivity
  let f (n : ℕ) : Carrier := ((hcut (X n) (hX n)).1).toLp (finite e k (X n))
  let g : Carrier := hmem.toLp (continuousSynthesis e k)
  have hf (n : ℕ) : (f n : ℝ → ℂ) =ᵐ[positiveMeasure] finite e k (X n) :=
    MemLp.coeFn_toLp _
  have hg : (g : ℝ → ℂ) =ᵐ[positiveMeasure] continuousSynthesis e k :=
    MemLp.coeFn_toLp _
  have hnorm (n : ℕ) : ‖g - f n‖ ^ 2 ≤ K * (X n) ^ (-2*b) := by
    rw [squared_norm_integral]
    calc
      _ = ∫ x in Ioi (0 : ℝ), ‖((x ^ (k * e) : ℝ) : ℂ) *
          (infinite e x - weighted e (X n) x)‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub g (f n), hg, hf n] with x hsub hxg hxf
        simp only [hsub, Pi.sub_apply, hxg, hxf, continuousSynthesis, finite, mul_sub]
      _ ≤ _ := (hcut (X n) (hX n)).2
  have hbound : Tendsto (fun n => Real.sqrt (K * (X n) ^ (-2*b))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 2*b by positivity)).comp cast_add_one_tendsto
    have h' := ((h.const_mul K).sqrt)
    simpa only [mul_zero, Real.sqrt_zero, Function.comp_def, neg_mul, X] using h'
  have hstrong : Tendsto f atTop (𝓝 g) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hbound
    rw [dist_comm, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (hnorm n)
  have hMellin (n : ℕ) (t : ℝ) :
      HasMellin (f n : ℝ → ℂ) (line 0 t)
        ((-riemannZeta (line ((k-1)*e) t) / line ((k-1)*e) t) *
          cutoff ((k+1)*e) (X n) t) := by
    obtain ⟨hc, hv⟩ := finite_hasMellin he0 he1 hk0 hk1 (X n) t
    constructor
    · apply hc.congr
      filter_upwards [(hf n).symm] with x hx
      rw [hx]
    · unfold mellin at hv ⊢
      refine (integral_congr_ae ?_).trans hv
      filter_upwards [hf n] with x hx
      rw [hx]
  have hcenter : line 0 0 = (1/2 : ℂ) := by norm_num [line]
  have hpoint (t : ℝ) :
      Tendsto (fun n => mellin (f n : ℝ → ℂ) (line 0 t)) atTop
        (𝓝 (mellinSymbol e k t)) := by
    simp_rw [(hMellin _ t).2]
    exact ((cutoff_tendsto he0 hk0 hsmall t).comp cast_add_one_tendsto).const_mul _
  have hline (ξ : ℝ) :
      (1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I =
        line 0 (-(2 * Real.pi) * ξ) := by
    unfold line
    push_cast
    ring
  have hae := critical_fourier_limit_ae hstrong
    (fun n => hcenter ▸ (hMellin n 0).1)
    (fun ξ => by simpa only [hline] using hpoint (-(2 * Real.pi) * ξ))
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hπ)
  have hmap := Measure.quasiMeasurePreserving_smul (E := ℝ) volume hc
  filter_upwards [hmap.ae hae] with t ht
  have harg : -(2 * Real.pi) * (c • t) = t := by
    dsimp [c]
    field_simp
  have harg' : c • t = -t / (2 * Real.pi) := by simp [c, smul_eq_mul, div_eq_mul_inv, mul_comm]
  change (𝓕 (logarithmicEquiv g) : Lp ℂ 2 volume) (c • t) =
    mellinSymbol e k (-(2 * Real.pi) * (c • t)) at ht
  rwa [harg, harg'] at ht


private def chi : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator fun _ => 1

private theorem dominatedLpLimit {μ : Measure ℝ} {f : ℕ → Lp ℂ 2 μ} {g : Lp ℂ 2 μ}
    {bound : ℝ → ℝ} (hbound : Integrable bound μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖f n x - g x‖ ^ 2 ≤ bound x)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) := by
  let F (n : ℕ) (x : ℝ) : ℝ := ‖(f n - g) x‖ ^ 2
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (Lp.aestronglyMeasurable (f n - g)).norm.pow 2
  have hcoe : ∀ᵐ x ∂μ, ∀ n, (f n - g) x = f n x - g x :=
    ae_all_iff.mpr (fun n => Lp.coeFn_sub (f n) g)
  have hdom' (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x := by
    filter_upwards [hcoe, hdom n] with x hx hle
    simpa only [F, hx, Real.norm_of_nonneg (sq_nonneg _)] using hle
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hcoe, hpoint] with x hx hfx
    simpa only [F, hx, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hfx.sub_const (g x)).norm.pow 2)
  have hsq : Tendsto (fun n => ‖f n - g‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [← squared_norm_integral, F, integral_zero] using
      (tendsto_integral_of_dominated_convergence bound hmeas hbound hdom' hlim)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt

private theorem reweightNormBound {x e k : ℝ} (hx : 0 < x) (he : 0 ≤ e)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (F : ℂ) :
    ‖((x ^ (k * e) : ℝ) : ℂ) * F - ((x ^ e : ℝ) : ℂ) * F‖ ≤
      ‖F‖ + ‖((x ^ e : ℝ) : ℂ) * F‖ := by
  have hprod : 0 ≤ k * e := mul_nonneg hk0 he
  have hle : k * e ≤ e := (mul_le_mul_of_nonneg_right hk1 he).trans_eq (one_mul _)
  have hxe : 0 ≤ x ^ e := Real.rpow_nonneg hx.le _
  have hxp : 0 ≤ x ^ (k * e) := Real.rpow_nonneg hx.le _
  have hxb : x ^ (k * e) ≤ 1 + x ^ e := by
    by_cases h : x ≤ 1
    · have h₁ := Real.rpow_le_rpow_of_exponent_ge hx h hprod
      rw [Real.rpow_zero] at h₁
      linarith
    · have h₂ := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hle
      linarith
  have hdiff : |x ^ (k * e) - x ^ e| ≤ 1 + x ^ e := by
    apply abs_le.mpr
    constructor <;> linarith
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hxe, ← one_add_mul]
  exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg F)

private theorem nymanWeightTendstoOne {e : ℝ} (he : 0 < e) (hemax : e ≤ 1 / 4)
    (k : ℕ → ℝ) (hk0 : ∀ n, 0 ≤ k n) (hk1 : ∀ n, k n ≤ 1)
    (hk : Tendsto k atTop (𝓝 1))
    (hmem : ∀ n, MemLp (continuousSynthesis e (k n)) 2 positiveMeasure)
    (h1 : MemLp (continuousSynthesis e 1) 2 positiveMeasure) :
    Tendsto (fun n => (hmem n).toLp (continuousSynthesis e (k n))) atTop
      (𝓝 (h1.toLp (continuousSynthesis e 1))) := by
  obtain ⟨K, hK, hcut⟩ := halfline_rate_continuous_weight hemax (half_pos he) (half_lt_self he)
  have h0 : MemLp (continuousSynthesis e 0) 2 positiveMeasure := (hcut 0 le_rfl zero_le_one).1
  let f (n : ℕ) : Carrier := (hmem n).toLp (continuousSynthesis e (k n))
  let g : Carrier := h1.toLp (continuousSynthesis e 1)
  have hrep : ∀ᵐ x ∂positiveMeasure, ∀ n, f n x = continuousSynthesis e (k n) x :=
    ae_all_iff.mpr fun n => MemLp.coeFn_toLp (hmem n)
  have hg : ∀ᵐ x ∂positiveMeasure, g x = continuousSynthesis e 1 x := MemLp.coeFn_toLp h1
  let bound (x : ℝ) : ℝ := ‖continuousSynthesis e 0 x‖ + ‖continuousSynthesis e 1 x‖
  have hbLp : MemLp bound 2 positiveMeasure := h0.norm.add h1.norm
  have hb : Integrable (fun x => bound x ^ 2) positiveMeasure := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hbLp.aestronglyMeasurable).mp hbLp
  have hxpos : ∀ᵐ x ∂positiveMeasure, x ∈ Ioi (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  apply dominatedLpLimit hb
  · intro n
    filter_upwards [hrep, hg, hxpos] with x hx hgz hpos
    have h := reweightNormBound hpos he.le (hk0 n) (hk1 n)
      (D5.S3.Weil.Analytic.NymanRieszHalflineRate.infinite e x)
    rw [hx n, hgz]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [bound, continuousSynthesis, zero_mul, one_mul, Real.rpow_zero,
      Complex.ofReal_one, one_mul] using h
  · filter_upwards [hrep, hg, hxpos] with x hx hgz hpos
    have hcont : Continuous (fun a : ℝ => ((x ^ (a * e) : ℝ) : ℂ) *
        D5.S3.Weil.Analytic.NymanRieszHalflineRate.infinite e x) :=
      (Complex.continuous_ofReal.comp
        ((Real.continuous_const_rpow (ne_of_gt hpos)).comp (continuous_id.mul continuous_const))).mul
        continuous_const
    change Tendsto (fun n => f n x) atTop (𝓝 (g x))
    rw [hgz]
    exact ((hcont.tendsto 1).comp hk).congr (fun n => (hx n).symm)

private theorem symbolAtBoundary {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (fun k : ℝ => mellinSymbol (1/4) k t) 1 := by
  let f (k : ℝ) := line ((k-1)*(1/4)) t
  let g (k : ℝ) := line ((k+1)*(1/4)) t
  have hf : Continuous f := by unfold f line; fun_prop
  have hg : Continuous g := by unfold g line; fun_prop
  have hfRe : (f 1).re = 1 / 2 := by norm_num [f, line]
  have hgRe : (g 1).re = 1 := by norm_num [g, line]
  have hgIm : (g 1).im = t := by norm_num [g, line]
  have hfne : f 1 ≠ 1 := by
    intro h
    rw [h] at hfRe
    norm_num at hfRe
  have hf0 : f 1 ≠ 0 := by
    intro h
    rw [h] at hfRe
    norm_num at hfRe
  have hgne : g 1 ≠ 1 := by
    intro h
    rw [h, Complex.one_im] at hgIm
    exact ht hgIm.symm
  have hz : riemannZeta (g 1) ≠ 0 := by
    intro hz
    have htriv : ¬ ∃ n : ℕ, g 1 = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      rw [hn] at hgRe
      simp at hgRe
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have H := riemannHypothesis (g 1) hz htriv hgne
    rw [hgRe] at H
    norm_num at H
  have hzf : ContinuousAt (fun k => riemannZeta (f k)) 1 :=
    (differentiableAt_riemannZeta hfne).continuousAt.comp hf.continuousAt
  have hzg : ContinuousAt (fun k => riemannZeta (g k)) 1 :=
    (differentiableAt_riemannZeta hgne).continuousAt.comp hg.continuousAt
  exact (hzf.neg.div hf.continuousAt hf0).mul (hzg.inv₀ hz)

private theorem actualMellinAtBoundary :
    ∃ hmem : MemLp (continuousSynthesis (1 / 4) 1) 2 positiveMeasure,
      ∀ᵐ t ∂(volume : Measure ℝ),
      (𝓕 (logarithmicEquiv (hmem.toLp (continuousSynthesis (1/4) 1))) :
        Lp ℂ 2 volume) (-t / (2 * Real.pi)) = mellinSymbol (1/4) 1 t := by
  let e : ℝ := 1 / 4
  let k (n : ℕ) : ℝ := 1 - ((n : ℝ) + 1)⁻¹
  have he : 0 < e := by norm_num [e]
  have hemax : e ≤ 1 / 4 := le_rfl
  have hkpos (n : ℕ) : 0 ≤ k n := by
    dsimp [k]
    have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
  have hklt (n : ℕ) : k n < 1 := by
    dsimp [k]
    exact sub_lt_self _ (inv_pos.mpr (by positivity))
  have hks (n : ℕ) : (k n + 1) * e < 1 / 2 := by dsimp [e]; linarith [hklt n]
  have hk : Tendsto k atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, sub_zero, k] using
      (tendsto_inv_atTop_zero.comp hn).const_sub (1 : ℝ)
  obtain ⟨K, _, hrate⟩ := halfline_rate_continuous_weight hemax (half_pos he) (half_lt_self he)
  have hmem : MemLp (continuousSynthesis e 1) 2 positiveMeasure := (hrate 1 zero_le_one le_rfl).1
  refine ⟨hmem, ?_⟩
  choose hm hs using fun n => actual_mellin_limit_of_lt he hemax (hkpos n) (hklt n).le (hks n)
  let u (n : ℕ) : Lp ℂ 2 volume := 𝓕 (logarithmicEquiv ((hm n).toLp _))
  let v : Lp ℂ 2 volume := 𝓕 (logarithmicEquiv (hmem.toLp _))
  have hcont : Continuous (fun f : Lp ℂ 2 (volume : Measure ℝ) =>
      (𝓕 f : Lp ℂ 2 volume)) := (Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).continuous
  have hstrong : Tendsto u atTop (𝓝 v) :=
    (hcont.tendsto _).comp ((logarithmicEquiv.continuous.tendsto _).comp
      (nymanWeightTendstoOne he hemax k hkpos (fun n => (hklt n).le) hk hm hmem))
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hstrong).exists_seq_tendsto_ae
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hmap := Measure.quasiMeasurePreserving_smul (E := ℝ) volume hc
  have ht0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    rw [ae_iff]
    simp
  have hs' : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n,
      u n (-t / (2 * Real.pi)) = mellinSymbol e (k n) t := ae_all_iff.mpr hs
  filter_upwards [hs', hmap.ae hsub, ht0] with t ht hsubt hnonzero
  have harg : c • t = -t / (2 * Real.pi) := by
    simp [c, smul_eq_mul, div_eq_mul_inv, mul_comm]
  change Tendsto (fun n => u (ns n) (c • t)) atTop (𝓝 (v (c • t))) at hsubt
  rw [harg] at hsubt
  have hlimit := ((symbolAtBoundary hnonzero).tendsto.comp hk).comp hns.tendsto_atTop
  exact tendsto_nhds_unique hsubt
    (hlimit.congr (fun n => (ht (ns n)).symm))


theorem actual_mellin_limit {e k : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 4)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ∃ hmem : MemLp (continuousSynthesis e k) 2 positiveMeasure,
      ∀ᵐ t ∂(volume : Measure ℝ),
        (𝓕 (logarithmicEquiv (hmem.toLp (continuousSynthesis e k))) : Lp ℂ 2 volume)
          (-t / (2 * Real.pi)) = mellinSymbol e k t := by
  by_cases hsmall : (k + 1) * e < 1/2
  · exact actual_mellin_limit_of_lt he0 he1 hk0 hk1 hsmall
  · have hall := le_of_not_gt hsmall
    have heq : e = 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) he0.le]
    have hkeq : k = 1 := by rw [heq] at hall; linarith
    subst e k
    exact actualMellinAtBoundary

private theorem angular_norm_sq (G : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ t, ‖G (-t / (2 * Real.pi))‖ ^ 2 ∂mellinMeasure) = ‖G‖ ^ 2 := by
  let c : ℝ := -(2 * Real.pi)⁻¹
  let v : ℝ → ℝ := fun t => ‖G t‖ ^ 2
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have harg (t : ℝ) : -t / (2 * Real.pi) = c * t := by
    simp [c, div_eq_mul_inv, mul_comm]
  simp_rw [harg]
  change (∫ t, v (c * t) ∂mellinMeasure) = ‖G‖ ^ 2
  rw [mellinMeasure, integral_smul_measure, Measure.integral_comp_mul_left, squared_norm_integral]
  have hcoef : (ENNReal.ofReal (1 / (2 * Real.pi))).toReal * |c⁻¹| = 1 := by
    rw [ENNReal.toReal_ofReal (by positivity)]
    simp [c, abs_of_pos hπ, one_div]
    field_simp [Real.pi_ne_zero]
  simp only [smul_eq_mul]
  rw [← mul_assoc, hcoef, one_mul]

theorem arithmetic_residual_norm_sq {e k : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 4)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ∃ hg : MemLp (continuousSynthesis e k) 2 positiveMeasure,
      ‖hg.toLp (continuousSynthesis e k) + target‖ ^ 2 =
        ∫ t, ‖1 / line 0 t + mellinSymbol e k t‖ ^ 2 ∂mellinMeasure := by
  obtain ⟨hg, hG⟩ := actual_mellin_limit he0 he1 hk0 hk1
  refine ⟨hg, ?_⟩
  let g : Carrier := hg.toLp (continuousSynthesis e k)
  let b : Carrier := target
  have hb : (b : ℝ → ℂ) =ᵐ[positiveMeasure] chi := by
    refine target_coe_ae.trans ?_
    have hI : Ioo (0 : ℝ) 1 =ᵐ[positiveMeasure] Ioc (0 : ℝ) 1 := by
      exact ae_restrict_of_ae (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))
    filter_upwards [hI] with x hx
    classical
    simp only [chi, Set.indicator_apply, hx]
  have hχ (s : ℂ) (hs : 0 < s.re) : HasMellin (b : ℝ → ℂ) s (1 / s) := by
    have h : HasMellin chi s (1 / s) := hasMellin_one_Ioc hs
    obtain ⟨hc, hv⟩ := h
    constructor
    · apply hc.congr
      filter_upwards [hb.symm] with x hx
      rw [hx]
    · unfold mellin at hv ⊢
      refine (integral_congr_ae ?_).trans hv
      filter_upwards [hb] with x hx
      rw [hx]
  have hh (ξ : ℝ) : 0 < ((1/2 : ℂ) - ((2*Real.pi*ξ : ℝ) : ℂ) * I).re := by
    simp [Complex.sub_re, Complex.mul_re]
  have hbcenter : MellinConvergent (b : ℝ → ℂ) (1/2 : ℂ) :=
    (hχ _ (by norm_num)).1
  have hχFourier : (𝓕 (logarithmicEquiv b) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ => 1 / ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I) := by
    filter_upwards [critical_fourier_ae b hbcenter] with ξ hξ
    exact hξ.trans (hχ _ (hh ξ)).2
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hπ)
  have hmap := Measure.quasiMeasurePreserving_smul (E := ℝ) volume hc
  have harg (t : ℝ) : c • t = -t / (2 * Real.pi) := by
    simp [c, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hχline (t : ℝ) : (1/2 : ℂ) - ((2*Real.pi*(c • t) : ℝ) : ℂ) * I = line 0 t := by
    have heq : 2 * Real.pi * (c • t) = -t := by dsimp [c]; field_simp
    rw [heq]
    simp [line, sub_eq_add_neg]
  have hχt : ∀ᵐ t ∂(volume : Measure ℝ),
      (𝓕 (logarithmicEquiv b) : Lp ℂ 2 volume) (-t / (2 * Real.pi)) = 1 / line 0 t := by
    filter_upwards [hmap.ae hχFourier] with t ht
    change (𝓕 (logarithmicEquiv b) : Lp ℂ 2 volume) (c • t) =
        1 / ((1/2 : ℂ) - ((2*Real.pi*(c • t) : ℝ) : ℂ) * I) at ht
    rw [hχline, harg] at ht
    exact ht
  change ‖g+b‖ ^ 2 = _
  rw [← (logarithmicEquiv.norm_map (g+b)), ← Lp.norm_fourier_eq (logarithmicEquiv (g+b)),
    ← angular_norm_sq]
  apply integral_congr_ae
  apply Measure.ae_smul_measure
  have hsum := hmap.ae (Lp.coeFn_add (𝓕 (logarithmicEquiv g)) (𝓕 (logarithmicEquiv b)))
  filter_upwards [hsum, hG, hχt] with t ht hgt hbt
  have hFadd : (𝓕 (logarithmicEquiv g + logarithmicEquiv b) : Lp ℂ 2 volume) =
      𝓕 (logarithmicEquiv g) + 𝓕 (logarithmicEquiv b) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).map_add _ _
  rw [logarithmicEquiv.map_add, hFadd]
  change (𝓕 (logarithmicEquiv g) + 𝓕 (logarithmicEquiv b) : Lp ℂ 2 volume) (c • t) =
      (𝓕 (logarithmicEquiv g) : Lp ℂ 2 volume) (c • t) +
      (𝓕 (logarithmicEquiv b) : Lp ℂ 2 volume) (c • t) at ht
  rw [harg] at ht
  rw [ht, show (𝓕 (logarithmicEquiv g) : Lp ℂ 2 volume) (-t / (2 * Real.pi)) =
      mellinSymbol e k t from hgt, hbt, add_comm]

end D5.S3.Weil.Analytic.NymanMellinArithmetic
