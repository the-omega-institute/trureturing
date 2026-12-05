/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/NormalizedPositiveFrequencyKernel
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/NormalizedPositiveFrequencyKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construct a nonnegative unit-mass frequency kernel by autocorrelation. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.WindowSmoothing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.Convolution

open MeasureTheory Set
open scoped FourierTransform SchwartzMap Convolution
open private cosineTransformFixed from D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.CenteredCosine

set_option autoImplicit false

noncomputable section

namespace Hyman40234

private theorem integrable_fourier_exp (f : ℝ → ℂ) (hf : Integrable f) (w : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * f x) := by
  refine hf.norm.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (show Continuous (fun x : ℝ =>
        Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I)) by fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem fourier_real_part_cosine {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : Integrable f) (hg : ∀ x, f x = (g x : ℂ)) (t : ℝ) :
    (𝓕 f (t * (2 * Real.pi)⁻¹)).re = cosineTransformFixed g t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * (t * (2 * Real.pi)⁻¹)) *
    Complex.I) * f x).re = _
  calc
    _ = ∫ x : ℝ, (Complex.exp (↑(-2 * Real.pi * x * (t * (2 * Real.pi)⁻¹)) *
      Complex.I) * f x).re := (integral_re (integrable_fourier_exp f hf _)).symm
    _ = _ := ?_
  change _ = ∫ x, Real.cos (t * x) * g x
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [hg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  congr 1
  rw [← Real.cos_neg (t * x)]
  congr 1
  field_simp [Real.pi_ne_zero]

private theorem fourier_even_real_im_zero {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : Integrable f) (hg : ∀ x, f x = (g x : ℂ))
    (he : Function.Even g) (w : ℝ) : (𝓕 f w).im = 0 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * f x).im = _
  calc
    _ = ∫ x : ℝ, (Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * f x).im :=
      (integral_im (integrable_fourier_exp f hf _)).symm
    _ = _ := ?_
  let F : ℝ → ℝ := fun x => (Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * f x).im
  change (∫ x, F x) = 0
  have hneg (x : ℝ) : F (-x) = -F x := by
    simp only [F, hg, he x, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, Complex.exp_ofReal_mul_I_im]
    rw [show -2 * Real.pi * -x * w = -(-2 * Real.pi * x * w) by ring,
      Real.sin_neg, neg_mul]
  have h := integral_neg_eq_self (μ := volume) F
  simp_rw [hneg] at h
  rw [integral_neg] at h
  linarith

private theorem fourier_at_origin (f : ℝ → ℂ) : 𝓕 f 0 = ∫ x, f x := by
  simp [Real.fourier_real_eq_integral_exp_smul]

/-- A real smooth autocorrelation supported strictly inside the prime-free gap. -/
theorem exists_normalized_autocorrelation :
    ∃ (g κ : ℝ → ℝ) (W : SchwartzMap ℝ ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      0 < (∫ v, g v ^ 2) ∧
      (∀ u, κ u = (∫ v, g v * g (v + u)) / (∫ v, g v ^ 2)) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) κ ∧ HasCompactSupport κ ∧ Function.Even κ ∧ κ 0 = 1 ∧
      tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2) ∧
      (∀ t, W t = cosineTransformFixed κ t) ∧ Function.Even W ∧
      (∀ t, 0 ≤ W t) ∧ (∫ t, W t) = 2 * Real.pi ∧
      Integrable (fun t => W t * (1 + |t|) ^ 2) := by
  let L : ℝ := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let b : ContDiffBump (0 : ℝ) := ⟨L / 8, L / 4, by linarith, by linarith⟩
  let g : ℝ → ℝ := b
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := b.contDiff
  have hgc : HasCompactSupport g := b.hasCompactSupport
  have hge : Function.Even g := b.neg
  have hg0 : g 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  let c : ℝ := ∫ x, g x ^ 2
  have hc : 0 < c := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) (hg.continuous.pow 2)
      ((hg.continuous.pow 2).integrable_of_hasCompactSupport (by
        simpa only [pow_two] using (hgc.mul_right (f' := g)))) (fun x => sq_nonneg _)
    simp [hg0]
  let f : ℝ → ℂ := fun x => (g x : ℂ)
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := Complex.ofRealCLM.contDiff.comp hg
  have hfc : HasCompactSupport f := hgc.comp_left Complex.ofReal_zero
  let F : SchwartzMap ℝ ℂ := hfc.toSchwartzMap hf
  let M := ContinuousLinearMap.mul ℂ ℂ
  let A : SchwartzMap ℝ ℂ := SchwartzMap.convolution M F F
  have hA (u : ℝ) : A u = ((∫ v, g v * g (v + u) : ℝ) : ℂ) := by
    rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
    rw [← integral_neg_eq_self (μ := volume)
      (fun v : ℝ => M (F v) (F (u - v)))]
    calc
      _ = ∫ v, (↑(g v * g (v + u)) : ℂ) := by
        apply integral_congr_ae
        refine ae_of_all _ fun v => ?_
        change (g (-v) : ℂ) * (g (u - -v) : ℝ) = ↑(g v * g (v + u))
        rw [hge v, sub_neg_eq_add, add_comm u v, Complex.ofReal_mul]
      _ = _ := integral_ofReal
  let K : SchwartzMap ℝ ℂ := ((c : ℂ)⁻¹) • A
  let κ : ℝ → ℝ := fun u => (K u).re
  have hK (u : ℝ) : K u = ((∫ v, g v * g (v + u)) / c : ℝ) := by
    change (c : ℂ)⁻¹ * A u = _
    rw [hA, Complex.ofReal_div]
    exact (div_eq_inv_mul _ _).symm
  have hκ (u : ℝ) : κ u = (∫ v, g v * g (v + u)) / c := by
    simp [κ, hK]
  have hKreal (u : ℝ) : K u = (κ u : ℂ) := by rw [hκ, hK]
  have hκ0 : κ 0 = 1 := by
    simp only [hκ, add_zero, ← pow_two]
    exact div_self hc.ne'
  have hκeven : Function.Even κ := by
    intro u
    have hAe : A (-u) = A u := by
      rw [SchwartzMap.convolution_apply, SchwartzMap.convolution_apply]
      exact MeasureTheory.convolution_neg_of_neg_eq M
        (ae_of_all _ fun v => congrArg Complex.ofReal (hge v))
        (ae_of_all _ fun v => congrArg Complex.ofReal (hge v))
    change ((c : ℂ)⁻¹ * A (-u)).re = ((c : ℂ)⁻¹ * A u).re
    rw [hAe]
  have hκsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) κ := Complex.reCLM.contDiff.comp K.smooth'
  have hκsupport : tsupport κ ⊆ Icc (-(L / 2)) (L / 2) := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    by_contra h
    have habs : L / 2 < |u| := by
      apply lt_of_not_ge
      intro hle
      exact h (abs_le.mp hle)
    apply hu
    rw [hκ]
    have hz (v : ℝ) : g v * g (v + u) = 0 := by
      by_cases hv : |v| < L / 4
      · have hvu : L / 4 ≤ |v + u| := by
          have htri : |u| ≤ |v + u| + |v| := by
            simpa [abs_neg] using abs_add_le (v + u) (-v)
          linarith
        have he : g (v + u) = 0 := b.zero_of_le_dist (by simpa [Real.dist_eq, b] using hvu)
        rw [he, mul_zero]
      · have he : g v = 0 := b.zero_of_le_dist (by simpa [Real.dist_eq, b] using le_of_not_gt hv)
        rw [he, zero_mul]
    simp_rw [hz, integral_zero, zero_div]
  have hκcompact : HasCompactSupport κ :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hκsupport
  have hκgap : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2) := by
    intro u hu
    obtain ⟨hl, hr⟩ := hκsupport hu
    exact ⟨by change -L < u; linarith, by change u < L; linarith⟩
  let d : ℝ := 2 * Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  let R : SchwartzMap ℝ ℝ := (𝓕 K).postcompCLM Complex.reCLM
  let S : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d⁻¹ (inv_ne_zero hd.ne'))
  let W := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ S R
  have hWscale (t : ℝ) : W t = R (t * d⁻¹) := by
    simp [W, S, ContinuousLinearEquiv.unitsEquivAut_apply]
  have hR (t : ℝ) : R t = (𝓕 (K : ℝ → ℂ) t).re := by
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.fourier_coe]
    rfl
  have hW (t : ℝ) : W t = cosineTransformFixed κ t := by
    rw [hWscale, hR]
    exact fourier_real_part_cosine K.integrable hKreal t
  have hWe : Function.Even W := by
    intro t
    simp [hW, cosineTransformFixed]
  have hRnonneg (t : ℝ) : 0 ≤ R t := by
    have hFreal : (𝓕 (F : ℝ → ℂ) t).im = 0 :=
      fourier_even_real_im_zero F.integrable (fun _ => rfl) hge t
    have hFourier : 𝓕 K t = (c : ℂ)⁻¹ * (𝓕 (F : ℝ → ℂ) t * 𝓕 (F : ℝ → ℂ) t) := by
      rw [show K = (c : ℂ)⁻¹ • A from rfl, FourierTransform.fourier_smul]
      change _ * 𝓕 A t = _
      rw [SchwartzMap.fourier_convolution_apply]
      exact congrArg ((c : ℂ)⁻¹ * ·) (Real.fourier_mul_convolution_eq F.integrable F.integrable t)
    change 0 ≤ (𝓕 K t).re
    rw [hFourier, ← Complex.ofReal_inv]
    simp [Complex.mul_re, hFreal]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (mul_self_nonneg _)
  have hRmass : (∫ t, R t) = 1 := by
    have hFi : Integrable (𝓕 (K : ℝ → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 K).integrable
    have hinv : (∫ t, 𝓕 (K : ℝ → ℂ) t) = K 0 := by
      have h := congrFun (K.continuous.fourierInv_fourier_eq K.integrable hFi) 0
      rw [Real.fourierInv_eq_fourier_neg, neg_zero, fourier_at_origin] at h
      exact h
    simp_rw [hR]
    calc
      _ = (∫ t, 𝓕 (K : ℝ → ℂ) t).re := integral_re hFi
      _ = 1 := by rw [hinv]; exact hκ0
  have hWmass : (∫ t, W t) = 2 * Real.pi := by
    simp_rw [hWscale]
    rw [Measure.integral_comp_inv_mul_right, hRmass, abs_of_pos hd, smul_eq_mul, mul_one]
  have hWnonneg (t : ℝ) : 0 ≤ W t := hWscale t ▸ hRnonneg _
  have hWmom : Integrable (fun t => W t * (1 + |t|) ^ 2) := by
    have h₁ := W.integrable_pow_mul volume 1
    have h₂ := W.integrable_pow_mul volume 2
    refine (W.integrable.add ((h₁.const_mul 2).add h₂)).congr ?_
    refine ae_of_all _ fun t => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs, pow_one, abs_of_nonneg (hWnonneg t)]
    ring
  exact ⟨g, κ, W, hg, hgc, hc, hκ, hκsmooth, hκcompact, hκeven, hκ0, hκgap,
    hW, hWe, hWnonneg, hWmass, hWmom⟩

end Hyman40234
