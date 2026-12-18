/- GID: D5/S3/Analytic/Fourier/CosineWindowWeightedGap
   generality: G
   mirror-B: Blueprint/D5/S3/Analytic/Fourier/CosineWindowWeightedGap.scribe.cs
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Nearby positive spectral measures agree on finite cosine windows and differ under positive lag weights. -/

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ContDiff Real FourierTransform SchwartzMap RealInnerProductSpace ENNReal NNReal

namespace D5.S3.Analytic.Fourier.CosineWindowWeightedGap

noncomputable section

private def cosineIntegral (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.cos (2 * Real.pi * x * t) * f x

private theorem fourier_cosine_average (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    cosineIntegral (fun x => (f x).re) t =
      ((𝓕 f t).re + (𝓕 f (-t)).re) / 2 := by
  let k (t x : ℝ) := Complex.exp (↑(-2 * Real.pi * ⟪x,t⟫) * Complex.I) • f x
  have hI (t : ℝ) : Integrable (k t) := by
    refine (f.integrable (μ := volume)).norm.mono' ?_ ?_
    · unfold k
      exact ((Complex.continuous_exp.comp (by fun_prop)).smul f.continuous).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by simp [k,Complex.norm_exp]
  have hRe (t : ℝ) : (𝓕 f t).re = ∫ x, (k t x).re := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    change (∫ x, k t x).re = _
    exact (integral_re (hI t)).symm
  have ht : Integrable (fun x => (k t x).re) := (hI t).re
  have hnt : Integrable (fun x => (k (-t) x).re) := (hI (-t)).re
  rw [hRe t, hRe (-t), ← integral_add ht hnt, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with x
  have hPhase : -2 * Real.pi * ⟪x,t⟫ = -(2 * Real.pi * x * t) := by
    rw [Real.inner_apply]
    ring
  have hNegPhase : -2 * Real.pi * ⟪x,-t⟫ = 2 * Real.pi * x * t := by
    rw [Real.inner_apply]
    ring
  change Real.cos (2 * Real.pi * x * t) * (f x).re = ((k t x).re + (k (-t) x).re) / 2
  simp only [k, hPhase, hNegPhase, smul_eq_mul, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem integrable_cosine_mul {f : ℝ → ℝ} (h : Integrable f) (t : ℝ) :
    Integrable (fun x => Real.cos (2 * Real.pi * x * t) * f x) := by
  refine h.norm.mono' ?_ ?_
  · have hC : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * x * t)) := by fun_prop
    exact hC.aestronglyMeasurable.mul h.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

private theorem integrable_positive_real_moment (g : 𝓢(ℝ, ℂ)) (k : ℕ) :
    Integrable (fun x => |x|^k * max (g x).re 0) := by
  refine (g.integrable_pow_mul volume k).mono' ?_ ?_
  · have hM : Continuous (fun x => |x|^k * max (g x).re 0) :=
      (continuous_abs.pow k).mul ((Complex.continuous_re.comp g.continuous).max continuous_const)
    exact hM.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      have hN : 0 ≤ |x|^k * max (g x).re 0 :=
        mul_nonneg (pow_nonneg (abs_nonneg _) _) (le_max_right _ _)
      rw [Real.norm_eq_abs,abs_of_nonneg hN,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) _)
      exact max_le (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) (norm_nonneg _)

private theorem positive_density_pair_of_even_cosine_gap (ψ : 𝓢(ℝ, ℂ))
    (hEven : ∀ t, (ψ (-t)).re = (ψ t).re) (hZero : (ψ 0).re = 0) :
    ∃ positive negative : ℝ → ℝ,
      Integrable positive ∧ Integrable negative ∧ (∀ x, 0 ≤ positive x ∧ 0 ≤ negative x) ∧
      (∀ k : ℕ, Integrable (fun x => |x|^k * positive x) ∧
        Integrable (fun x => |x|^k * negative x)) ∧
      (∫ x, positive x) = (∫ x, negative x) ∧
      ∀ t, cosineIntegral positive t - cosineIntegral negative t = (ψ t).re := by
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
  let f (x : ℝ) := (g x).re
  let positive (x : ℝ) := max (f x) 0
  let negative (x : ℝ) := max (-f x) 0
  have hf : Integrable f := (g.integrable (μ := volume)).re
  have hp : Integrable positive := hf.sup (integrable_zero _ _ _)
  have hm : Integrable negative := hf.neg.sup (integrable_zero _ _ _)
  have hSplit (x : ℝ) : positive x - negative x = f x := by
    dsimp [positive,negative]
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]
  have hInv : 𝓕 g = ψ := FourierTransform.fourier_fourierInv_eq _
  have hGap (t : ℝ) : cosineIntegral f t = (ψ t).re := by
    rw [fourier_cosine_average g t,hInv,hEven]
    ring
  have hZeroMass : (∫ x, f x) = 0 := by simpa [cosineIntegral] using (hGap 0).trans hZero
  have hZeroSub : (∫ x, positive x) - (∫ x, negative x) = 0 := by
    rw [← integral_sub hp hm]
    simpa only [hSplit] using hZeroMass
  have hMoments (k : ℕ) : Integrable (fun x => |x|^k * positive x) ∧
      Integrable (fun x => |x|^k * negative x) := by
    refine ⟨integrable_positive_real_moment g k,?_⟩
    simpa [f,negative] using integrable_positive_real_moment (-g) k
  refine ⟨positive,negative,hp,hm,fun x => ⟨le_max_right _ _,le_max_right _ _⟩,hMoments,
    sub_eq_zero.mp hZeroSub,?_⟩
  intro t
  change (∫ x, Real.cos (2 * Real.pi * x * t) * positive x) -
    (∫ x, Real.cos (2 * Real.pi * x * t) * negative x) = _
  rw [← integral_sub (integrable_cosine_mul hp t) (integrable_cosine_mul hm t)]
  simp only [← mul_sub,hSplit]
  exact hGap t


/-- Every finite symmetric window loses some cosine information even among
nonnegative integrable densities of equal mass. The lost frequency profile can
be chosen with a nonzero positive bump at a prescribed isolated lag. -/
private theorem equal_cosine_window_distinct_positive_densities {R : ℝ} (hR : 0 ≤ R) :
    ∃ (c : ContDiffBump (R+1)) (positive negative : ℝ → ℝ),
      c.rOut = 1/2 ∧
      (∀ t, cosineIntegral positive t - cosineIntegral negative t = c t + c (-t)) ∧
      Integrable positive ∧ Integrable negative ∧ (∀ x, 0 ≤ positive x ∧ 0 ≤ negative x) ∧
      (∀ k : ℕ, Integrable (fun x => |x|^k * positive x) ∧
        Integrable (fun x => |x|^k * negative x)) ∧
      (∫ x, positive x) = (∫ x, negative x) ∧
      (∀ t, |t| ≤ R → cosineIntegral positive t = cosineIntegral negative t) ∧
      cosineIntegral positive (R+1) - cosineIntegral negative (R+1) = 1 := by
  let c : ContDiffBump (R+1) :=
    { rIn := 1/4, rOut := 1/2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let k : ℝ → ℂ := fun t => ((c t + c (-t) : ℝ) : ℂ)
  have hc₁ : HasCompactSupport (fun t : ℝ => c t) := c.hasCompactSupport
  have hc₂ : HasCompactSupport (fun t : ℝ => c (-t)) := by
    apply HasCompactSupport.intro' (isCompact_closedBall (-(R+1)) (1/2))
      Metric.isClosed_closedBall
    intro t ht
    apply c.zero_of_le_dist
    have hDist : dist (-t) (R+1) = dist t (-(R+1)) := by
      rw [Real.dist_eq,Real.dist_eq,← abs_neg (t - -(R+1))]
      ring_nf
    rw [hDist]
    exact le_of_lt (not_le.mp ht)
  have hk₁ : HasCompactSupport k := (hc₁.add hc₂).comp_left (g := Complex.ofReal) rfl
  have hcS : ContDiff ℝ ∞ (fun t : ℝ => c t + c (-t)) :=
    c.contDiff.add (c.contDiff.comp contDiff_id.neg)
  let ψ : 𝓢(ℝ, ℂ) := hk₁.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hcS)
  have hE (t : ℝ) : (ψ (-t)).re = (ψ t).re := by
    change c (-t) + c (-(-t)) = c t + c (-t)
    rw [neg_neg,add_comm]
  have hOutside (t : ℝ) (ht : |t| ≤ R) : (ψ t).re = 0 := by
    have hBounds := abs_le.mp ht
    have h₁ : c.rOut ≤ dist t (R+1) := by
      change (1/2 : ℝ) ≤ _
      rw [Real.dist_eq,abs_of_nonpos (by linarith [hBounds.2])]
      linarith [hBounds.2]
    have h₂ : c.rOut ≤ dist (-t) (R+1) := by
      change (1/2 : ℝ) ≤ _
      rw [Real.dist_eq,abs_of_nonpos (by linarith [hBounds.1])]
      linarith [hBounds.1]
    change c t + c (-t) = 0
    rw [c.zero_of_le_dist h₁,c.zero_of_le_dist h₂,add_zero]
  have hAt : (ψ (R+1)).re = 1 := by
    have hFar : c.rOut ≤ dist (-(R+1)) (R+1) := by
      change (1/2 : ℝ) ≤ _
      rw [Real.dist_eq,abs_of_nonpos (by linarith)]
      linarith
    change c (R+1) + c (-(R+1)) = 1
    have hCenter : c (R+1) = 1 :=
      c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le)
    rw [hCenter,c.zero_of_le_dist hFar,add_zero]
  obtain ⟨positive,negative,hp,hn,hPos,hMoments,hM,hDiff⟩ :=
    positive_density_pair_of_even_cosine_gap ψ hE (hOutside 0 (by simpa))
  exact ⟨c,positive,negative,rfl,hDiff,hp,hn,hPos,hMoments,hM,fun t ht =>
    sub_eq_zero.mp ((hDiff t).trans (hOutside t ht)),(hDiff _).trans hAt⟩



/-- The cosine kernel of a spectral measure in the angular-frequency convention. -/
def spectralCosine (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.cos (t*x) ∂μ

private def spectralDensity (f : ℝ → ℝ) : Measure ℝ :=
  Measure.map (fun x : ℝ => (2*Real.pi)*x) (volume.withDensity (fun x => ENNReal.ofReal (f x)))

private theorem mass_spectralDensity {f : ℝ → ℝ} (hf : Integrable f)
    (h₀ : ∀ x, 0 ≤ f x) :
    spectralDensity f Set.univ = ENNReal.ofReal (∫ x, f x) := by
  rw [spectralDensity, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall h₀)]

private theorem cosine_spectralDensity {f : ℝ → ℝ} (hf : Integrable f)
    (h₀ : ∀ x, 0 ≤ f x) (t : ℝ) :
    spectralCosine (spectralDensity f) t = cosineIntegral f t := by
  rw [spectralCosine, spectralDensity, integral_map_of_stronglyMeasurable (by fun_prop)
    ((show Continuous (fun x : ℝ => Real.cos (t*x)) by fun_prop).stronglyMeasurable)]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (h₀ x), smul_eq_mul, mul_comm (f x)]
  congr 2
  ring

private theorem moment_spectralDensity {f : ℝ → ℝ} (hf : Integrable f)
    (h₀ : ∀ x, 0 ≤ f x) (k : ℕ) (hk : Integrable (fun x => |x|^k * f x)) :
    Integrable (fun x => |x|^k) (spectralDensity f) := by
  unfold spectralDensity
  rw [integrable_map_measure
    ((show Continuous (fun x : ℝ => |x|^k) by fun_prop).aestronglyMeasurable)
    ((show Measurable (fun x : ℝ => (2*Real.pi)*x) by fun_prop).aemeasurable)]
  rw [integrable_withDensity_iff_integrable_smul₀' hf.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (hk.const_mul (|2*Real.pi|^k)).congr ?_
  filter_upwards [] with x
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (h₀ x), smul_eq_mul, abs_mul, mul_pow]
  ring

private theorem equal_cosine_window_distinct_positive_measures {R : ℝ} (hR : 0 ≤ R) :
    ∃ (c : ContDiffBump (R+1)) (positive negative : Measure ℝ),
      c.rOut = 1/2 ∧
      (∀ t, spectralCosine positive t - spectralCosine negative t = c t + c (-t)) ∧
      positive Set.univ < ⊤ ∧ positive Set.univ = negative Set.univ ∧
      (∀ k : ℕ, Integrable (fun x => |x|^k) positive ∧ Integrable (fun x => |x|^k) negative) ∧
      (∀ t, |t| ≤ R → spectralCosine positive t = spectralCosine negative t) ∧
      spectralCosine positive (R+1) - spectralCosine negative (R+1) = 1 := by
  obtain ⟨c,p,n,hc,hProfile,hp,hn,h₀,hm,hMass,hEq,hDiff⟩ := equal_cosine_window_distinct_positive_densities hR
  have hp₀ (x) := (h₀ x).1
  have hn₀ (x) := (h₀ x).2
  refine ⟨c,spectralDensity p,spectralDensity n,hc,?_,?_,?_,fun k => ⟨
    moment_spectralDensity hp hp₀ k (hm k).1,moment_spectralDensity hn hn₀ k (hm k).2⟩,?_,?_⟩
  · intro t
    rw [cosine_spectralDensity hp hp₀,cosine_spectralDensity hn hn₀,hProfile]
  · rw [mass_spectralDensity hp hp₀]
    exact ENNReal.ofReal_lt_top
  · rw [mass_spectralDensity hp hp₀,mass_spectralDensity hn hn₀,hMass]
  · intro t ht
    rw [cosine_spectralDensity hp hp₀,cosine_spectralDensity hn hn₀,hEq t ht]
  · rw [cosine_spectralDensity hp hp₀,cosine_spectralDensity hn hn₀,hDiff]


private theorem integrable_spectralCosine (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x => Real.cos (t*x)) μ := by
  refine Integrable.of_bound ((show Continuous (fun x : ℝ => Real.cos (t*x)) by
    fun_prop).aestronglyMeasurable) 1 ?_
  exact Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t*x)

private theorem spectralCosine_add (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (t : ℝ) :
    spectralCosine (μ + ν) t = spectralCosine μ t + spectralCosine ν t :=
  integral_add_measure (integrable_spectralCosine μ t) (integrable_spectralCosine ν t)

private theorem spectralCosine_smul (μ : Measure ℝ) (a : ℝ≥0) (t : ℝ) :
    spectralCosine ((a : ℝ≥0∞) • μ) t = (a : ℝ) * spectralCosine μ t := by
  simp [spectralCosine, NNReal.smul_def]

private theorem abs_spectralCosine (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    |spectralCosine μ t| ≤ (μ Set.univ).toReal := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun x : ℝ => Real.cos (t*x))
    (Filter.Eventually.of_forall fun x : ℝ => by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t*x))
  simpa [spectralCosine, Real.norm_eq_abs, Measure.real] using h

/-- Every finite window admits indistinguishable positive laws of the original
mass in any uniform cosine neighborhood of a finite law with a removable
positive probability component. The two cosine kernels differ at lag R+1. -/
private theorem cosine_window_near_positive_component (base ρ : Measure ℝ)
    [IsFiniteMeasure base] [IsProbabilityMeasure ρ] {w : ℝ≥0} (hw : 0 < w)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ (c : ContDiffBump (R+1)) (a : ℝ) (positive negative : Measure ℝ),
      c.rOut = 1/2 ∧ 0 < a ∧
      (∀ t, spectralCosine positive t - spectralCosine negative t = a*(c t + c (-t))) ∧
      positive Set.univ = (base + (w : ℝ≥0∞) • ρ) Set.univ ∧
      negative Set.univ = positive Set.univ ∧
      (∀ t, |spectralCosine positive t - spectralCosine (base + (w : ℝ≥0∞) • ρ) t| < ε ∧
        |spectralCosine negative t - spectralCosine (base + (w : ℝ≥0∞) • ρ) t| < ε) ∧
      (∀ t, |t| ≤ R → spectralCosine positive t = spectralCosine negative t) ∧
      (∃ u : ℝ≥0, u ≤ w ∧ ∃ addedPositive addedNegative : Measure ℝ,
        positive = base + (u : ℝ≥0∞) • ρ + addedPositive ∧
        negative = base + (u : ℝ≥0∞) • ρ + addedNegative ∧
        ∀ k : ℕ, Integrable (fun x => |x|^k) addedPositive ∧
          Integrable (fun x => |x|^k) addedNegative) ∧
      0 < spectralCosine positive (R+1) - spectralCosine negative (R+1) := by
  obtain ⟨c,p,n,hc,hProfile,hp,hm,hMoments,he,hgap⟩ := equal_cosine_window_distinct_positive_measures hR
  let : IsFiniteMeasure p := ⟨hp⟩
  let : IsFiniteMeasure n := ⟨hm ▸ hp⟩
  let m := (p Set.univ).toNNReal
  have hmp : (m : ℝ≥0∞) = p Set.univ := ENNReal.coe_toNNReal hp.ne
  have hmn : (m : ℝ≥0∞) = n Set.univ := hmp.trans hm
  obtain ⟨a,ha,haw,haε⟩ : ∃ a : ℝ≥0, 0 < a ∧ a*m ≤ w ∧ (2:ℝ)*((a*m : ℝ≥0) : ℝ) < ε := by
    let b : ℝ := min ((w:ℝ)/2) (ε/4) / (m+1)
    have hb : 0 < b := by
      have hwReal : 0 < (w:ℝ) := by exact_mod_cast hw
      exact div_pos (lt_min (by positivity : 0 < (w:ℝ)/2)
        (div_pos hε (by norm_num))) (by positivity)
    have hprod : b * ((m:ℝ)+1) = min ((w:ℝ)/2) (ε/4) :=
      div_mul_cancel₀ _ (by positivity)
    have hbm : b * (m:ℝ) ≤ min ((w:ℝ)/2) (ε/4) := by linarith
    refine ⟨⟨b,hb.le⟩,by exact hb,?_ ,?_⟩
    · change b * (m:ℝ) ≤ w
      exact (hbm.trans (min_le_left ((w:ℝ)/2) (ε/4))).trans (half_le_self w.coe_nonneg)
    · change 2*(b*(m:ℝ)) < ε
      linarith [hbm.trans (min_le_right ((w:ℝ)/2) (ε/4))]
  let u := w - a*m
  have huw : u + a*m = w := tsub_add_cancel_of_le haw
  have hdu : (u : ℝ) = (w:ℝ) - (a:ℝ)*(m:ℝ) := by
    rw [NNReal.coe_sub haw, NNReal.coe_mul]
  let core := base + (u : ℝ≥0∞) • ρ
  let insert (σ : Measure ℝ) := core + (a : ℝ≥0∞) • σ
  let : IsFiniteMeasure ((w : ℝ≥0∞) • ρ) := ρ.smul_finite ENNReal.coe_ne_top
  let : IsFiniteMeasure ((u : ℝ≥0∞) • ρ) := ρ.smul_finite ENNReal.coe_ne_top
  have hmass (σ : Measure ℝ) (hσ : (m : ℝ≥0∞) = σ Set.univ) :
      insert σ Set.univ = (base + (w : ℝ≥0∞) • ρ) Set.univ := by
    simp only [insert,core,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,
      mul_one,← hσ,add_assoc,← ENNReal.coe_mul,← ENNReal.coe_add,huw]
  have hkernel (σ : Measure ℝ) [IsFiniteMeasure σ] (t : ℝ) :
      spectralCosine (insert σ) t = spectralCosine base t + (u:ℝ)*spectralCosine ρ t +
        (a:ℝ)*spectralCosine σ t := by
    let : IsFiniteMeasure ((a : ℝ≥0∞) • σ) := σ.smul_finite ENNReal.coe_ne_top
    change spectralCosine ((base + (u : ℝ≥0∞) • ρ) + (a : ℝ≥0∞) • σ) t = _
    rw [spectralCosine_add, spectralCosine_add, spectralCosine_smul, spectralCosine_smul]
  have hClose (σ : Measure ℝ) [IsFiniteMeasure σ] (hσ : (m : ℝ≥0∞) = σ Set.univ) (t : ℝ) :
      |spectralCosine (insert σ) t - spectralCosine (base + (w : ℝ≥0∞) • ρ) t| < ε := by
    rw [hkernel, spectralCosine_add, spectralCosine_smul,hdu,
      show spectralCosine base t + ((w:ℝ)-(a:ℝ)*(m:ℝ))*spectralCosine ρ t +
          (a:ℝ)*spectralCosine σ t - (spectralCosine base t + (w:ℝ)*spectralCosine ρ t) =
        (a:ℝ)*(spectralCosine σ t - (m:ℝ)*spectralCosine ρ t) by ring,
      abs_mul, abs_of_nonneg a.coe_nonneg]
    have hσ' : |spectralCosine σ t| ≤ (m:ℝ) := by
      simpa [← hσ] using abs_spectralCosine σ t
    have hρ : |spectralCosine ρ t| ≤ 1 := by
      simpa using abs_spectralCosine ρ t
    have hT := (abs_sub _ _).trans (add_le_add hσ'
      (show |(m:ℝ)*spectralCosine ρ t| ≤ m*1 by
        rw [abs_mul,abs_of_nonneg m.coe_nonneg]
        exact mul_le_mul_of_nonneg_left hρ m.coe_nonneg))
    refine (mul_le_mul_of_nonneg_left hT a.coe_nonneg).trans_lt ?_
    push_cast at haε
    linarith
  refine ⟨c, (a:ℝ), insert p, insert n, hc, by exact_mod_cast ha, ?_,
    hmass p hmp, (hmass n hmn).trans (hmass p hmp).symm,
    fun t => ⟨hClose p hmp t,hClose n hmn t⟩, ?_, ?_, ?_⟩
  · intro t
    rw [hkernel,hkernel,add_sub_add_left_eq_sub,← mul_sub,hProfile]
  · intro t ht
    rw [hkernel,hkernel,he t ht]
  · refine ⟨u, tsub_le_self, (a : ℝ≥0∞) • p, (a : ℝ≥0∞) • n, rfl, rfl, ?_⟩
    intro k
    exact ⟨(hMoments k).1.smul_measure ENNReal.coe_ne_top,
      (hMoments k).2.smul_measure ENNReal.coe_ne_top⟩
  · rw [hkernel,hkernel,add_sub_add_left_eq_sub,← mul_sub,hgap,mul_one]
    exact_mod_cast ha


private theorem weighted_symmetric_bump_pos {R : ℝ} (hR : 0 ≤ R) {c : ContDiffBump (R+1)}
    (hc : c.rOut = 1/2) {a : ℝ} (ha : 0 < a) {w : ℝ → ℝ} (hw : Continuous w)
    (hwPos : ∀ t ∈ Set.Ioo (R+1/2) (R+3/2), 0 < w t) :
    0 < ∫ t in Set.Ioi 0, w t * (a*(c t + c (-t))) := by
  let g (t : ℝ) := w t * (a*c t)
  have hzero {t : ℝ} (ht : t ≤ 0) : c t = 0 :=
    c.zero_of_le_dist (by rw [hc, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
  have hCon : Continuous g := hw.mul (continuous_const.mul c.continuous)
  have hCompact : HasCompactSupport g :=
    (c.hasCompactSupport.mul_left (f := fun _ : ℝ => a)).mul_left (f := w)
  have hgNonneg (t : ℝ) : 0 ≤ g t := by
    by_cases ht : t ∈ Set.Ioo (R+1/2) (R+3/2)
    · exact mul_nonneg (hwPos t ht).le (mul_nonneg ha.le c.nonneg)
    · have hcZero : c t = 0 := by
        apply c.zero_of_le_dist
        rw [hc, Real.dist_eq]
        by_contra! hn
        apply ht
        have hab := abs_lt.mp hn
        exact ⟨by linarith [hab.1],by linarith [hab.2]⟩
      simp [g, hcZero]
  have hcenter : 0 < g (R+1) := by
    have h1 := c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le)
    have hp := hwPos (R+1) ⟨by linarith, by linarith⟩
    dsimp [g]
    rw [h1, mul_one]
    exact mul_pos hp ha
  have hi : 0 < ∫ t, g t :=
    integral_pos_of_integrable_nonneg_nonzero hCon
      (hCon.integrable_of_hasCompactSupport hCompact) hgNonneg hcenter.ne'
  have hEq : (∫ t in Set.Ioi 0, w t * (a*(c t + c (-t)))) = ∫ t, g t := by
    calc
      _ = ∫ t in Set.Ioi 0, g t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have htn : -t ≤ 0 := neg_nonpos.mpr (le_of_lt ht)
        simp [g, hzero htn]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        have ht' : t ≤ 0 := le_of_not_gt ht
        simp [g, hzero ht']
  exact hEq.symm ▸ hi

/-- Two equal-mass positive spectral measures can agree throughout a finite cosine
observation window while every continuous lag weight positive on the same exterior
bump interval detects their difference. The perturbations have arbitrarily small
uniform cosine distance from the given law with a removable positive component. -/
theorem cosine_window_near_weighted_gap (base ρ : Measure ℝ)
    [IsFiniteMeasure base] [IsProbabilityMeasure ρ] {w : ℝ≥0} (hw : 0 < w)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ (c : ContDiffBump (R+1)) (a : ℝ) (positive negative : Measure ℝ),
      c.rOut = 1/2 ∧ 0 < a ∧
      (∀ t, spectralCosine positive t - spectralCosine negative t = a*(c t + c (-t))) ∧
      positive Set.univ = (base + (w : ℝ≥0∞) • ρ) Set.univ ∧
      negative Set.univ = positive Set.univ ∧
      (∀ t, |spectralCosine positive t - spectralCosine (base + (w : ℝ≥0∞) • ρ) t| < ε ∧
        |spectralCosine negative t - spectralCosine (base + (w : ℝ≥0∞) • ρ) t| < ε) ∧
      (∀ t, |t| ≤ R → spectralCosine positive t = spectralCosine negative t) ∧
      (∃ u : ℝ≥0, u ≤ w ∧ ∃ addedPositive addedNegative : Measure ℝ,
        positive = base + (u : ℝ≥0∞) • ρ + addedPositive ∧
        negative = base + (u : ℝ≥0∞) • ρ + addedNegative ∧
        ∀ k : ℕ, Integrable (fun x => |x|^k) addedPositive ∧
          Integrable (fun x => |x|^k) addedNegative) ∧
      ∀ W : ℝ → ℝ, Continuous W → (∀ t ∈ Set.Ioo (R+1/2) (R+3/2), 0 < W t) →
        0 < ∫ t in Set.Ioi 0, W t * (spectralCosine positive t - spectralCosine negative t) := by
  obtain ⟨c,a,p,n,hc,ha,hg,hp,hn,hnear,heq,hPerturbation,_⟩ :=
    cosine_window_near_positive_component base ρ hw hR hε
  refine ⟨c,a,p,n,hc,ha,hg,hp,hn,hnear,heq,hPerturbation,?_⟩
  intro W hW hPos
  simp_rw [hg]
  exact weighted_symmetric_bump_pos hR hc ha hW hPos

end

end D5.S3.Analytic.Fourier.CosineWindowWeightedGap
