/- GID: D5/S3/Analytic/Fourier/ExponentialWindowComparison
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/ExponentialWindowComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exponential Fourier energies compare the norms of normalized Cauchy kernels. -/

import D5.S3.Weil.ZetaGamma.FormCore.LineFourier
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Strict comparison of exponentially weighted spectral energies. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ComplexConjugate InnerProductSpace

namespace D5.S3.Analytic.Fourier.ExponentialWindowComparison

/-- The exponential density of rate `r` on the positive half-line. -/
private def density (r t : ℝ) : ℝ := r * Real.exp (-r * t)

/-- The spectral energy measured with an exponential density. -/
private def energy (r : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), density r t * g t

private theorem density_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < density r t :=
  mul_pos hr (Real.exp_pos _)

private theorem density_integrable {r : ℝ} (hr : 0 < r) (c : ℝ) :
    IntegrableOn (density r) (Ioi c) :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) c).const_mul r

private theorem density_integral {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∫ t in Ioi c, density r t) = Real.exp (-r * c) := by
  simp only [density, integral_const_mul]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hr)]
  field_simp

private theorem density_anti {r : ℝ} (hr : 0 < r) : Antitone (density r) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hr.le

private theorem weighted_integrable {r : ℝ} (hr : 0 < r) (c : ℝ)
    {g : ℝ → ℝ} (hg : Measurable g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1) :
    IntegrableOn (fun t => density r t * g t) (Ioi c) := by
  refine (density_integrable hr c).mono' (by unfold density; fun_prop) ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (mul_nonneg (density_pos hr t).le (h₀ t))]
    exact mul_le_of_le_one_right (density_pos hr t).le (h₁ t)

private theorem small_interval_bound {r δ : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : Measurable g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1) (hδ : 0 < δ) :
    (∫ t in Ioc 0 δ, density r t * g t) ≤ r * δ := by
  refine (setIntegral_mono_on
    ((weighted_integrable hr 0 hg h₀ h₁).mono_set Ioc_subset_Ioi_self)
    (integrableOn_const (C := r) measure_Ioc_lt_top.ne) measurableSet_Ioc ?_).trans_eq ?_
  · intro t ht
    calc
      _ ≤ density r t := mul_le_of_le_one_right (density_pos hr t).le (h₁ t)
      _ ≤ r := by simpa [density] using density_anti hr ht.1.le
  · simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hδ.le, mul_comm]

/-- A positive cutoff gives a uniform strict improvement after removing the rate factor. -/
private theorem scaled_energy_lower {r s δ : ℝ} (hs : 0 < s) (hrs : s < r) (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg : Measurable g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1) :
    let k := Real.exp ((r - s) * δ) - 1
    (1 + k) * energy r g - k * (r * δ) ≤ r / s * energy s g := by
  dsimp only
  let k := Real.exp ((r - s) * δ) - 1
  have hk : 0 ≤ k := sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hrs.le) hδ.le))
  have hr := hs.trans hrs
  have hsplit (u : ℝ) (hu : 0 < u) :
      energy u g = (∫ t in Ioc 0 δ, density u t * g t) +
        ∫ t in Ioi δ, density u t * g t := by
    have hd : Disjoint (Ioc (0 : ℝ) δ) (Ioi δ) := by
      refine Set.disjoint_left.mpr ?_
      exact fun t ht ht' => not_lt_of_ge ht.2 ht'
    have hunion : Ioc (0 : ℝ) δ ∪ Ioi δ = Ioi 0 := by
      ext t
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact hδ.trans h
      · intro h
        exact (le_or_gt t δ).imp (fun ht => ⟨h, ht⟩) id
    unfold energy
    rw [← hunion, setIntegral_union hd measurableSet_Ioi
      ((weighted_integrable hu 0 hg h₀ h₁).mono_set Ioc_subset_Ioi_self)
      (weighted_integrable hu δ hg h₀ h₁)]
  have hpoint (t : ℝ) (ht : 0 ≤ t) :
      density r t ≤ (r / s) * density s t := by
    have he := Real.exp_le_exp.mpr (show -r * t ≤ -s * t by nlinarith)
    have h := mul_le_mul_of_nonneg_left he hr.le
    unfold density
    convert h using 1
    field_simp
  have htail (t : ℝ) (ht : δ < t) :
      (1 + k) * density r t ≤ (r / s) * density s t := by
    have he : Real.exp ((r - s) * δ) * Real.exp (-r * t) ≤ Real.exp (-s * t) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    dsimp [k, density]
    have h := mul_le_mul_of_nonneg_left he hr.le
    convert h using 1
    · ring
    · field_simp
  have hsmall := setIntegral_mono_on
    ((weighted_integrable hr 0 hg h₀ h₁).mono_set Ioc_subset_Ioi_self)
    (((weighted_integrable hs 0 hg h₀ h₁).mono_set Ioc_subset_Ioi_self).const_mul (r / s))
    (s := Ioc 0 δ) measurableSet_Ioc (fun t ht => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hpoint t ht.1.le) (h₀ t))
  have hlarge := setIntegral_mono_on
    ((weighted_integrable hr δ hg h₀ h₁).const_mul (1 + k))
    ((weighted_integrable hs δ hg h₀ h₁).const_mul (r / s))
    (s := Ioi δ) measurableSet_Ioi (fun t ht => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (htail t ht) (h₀ t))
  simp only [integral_const_mul] at hsmall hlarge
  have hcut := mul_le_mul_of_nonneg_left (small_interval_bound hr hg h₀ h₁ hδ) hk
  rw [hsplit r hr, hsplit s hs]
  change (1 + k) * _ - k * (r * δ) ≤ _
  linarith

private theorem energy_le_one {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : Measurable g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1) :
    energy r g ≤ 1 := by
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), density r t :=
      setIntegral_mono_on (weighted_integrable hr 0 hg h₀ h₁) (density_integrable hr 0)
        measurableSet_Ioi (fun t _ => mul_le_of_le_one_right (density_pos hr t).le (h₁ t))
    _ = 1 := by rw [density_integral hr]; simp

/-- For a family of profiles valued in `[0, 1]`, the supremum of the energies strictly
increases as the rate decreases after dividing by the rate, provided it is positive. -/
private theorem sup_energy_strict_lower {ι : Type*} [Nonempty ι] {r s : ℝ}
    (hs : 0 < s) (hrs : s < r) (g : ι → ℝ → ℝ)
    (hg : ∀ i, Measurable (g i)) (h₀ : ∀ i t, 0 ≤ g i t) (h₁ : ∀ i t, g i t ≤ 1)
    (hm : 0 < ⨆ i, energy r (g i)) :
    (s / r) * (⨆ i, energy r (g i)) < ⨆ i, energy s (g i) := by
  let m := ⨆ i, energy r (g i)
  let n := ⨆ i, energy s (g i)
  have hr := hs.trans hrs
  let δ := m / (2 * r)
  have hδ : 0 < δ := by dsimp [δ, m]; positivity
  let k := Real.exp ((r - s) * δ) - 1
  have hk : 0 < k :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hrs) hδ))
  have hbdd (u : ℝ) (hu : 0 < u) : BddAbove (range (fun i => energy u (g i))) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact energy_le_one hu (hg i) (h₀ i) (h₁ i)⟩
  have hcoef : 0 < 1 + k := by positivity
  have hsup : m ≤ (r / s * n + k * (r * δ)) / (1 + k) := by
    apply ciSup_le
    intro i
    have h := scaled_energy_lower hs hrs hδ (hg i) (h₀ i) (h₁ i)
    change (1 + k) * energy r (g i) - k * (r * δ) ≤ r / s * energy s (g i) at h
    have hi : energy s (g i) ≤ n := le_ciSup (hbdd s hs) i
    have hmult := mul_le_mul_of_nonneg_left hi (div_nonneg hr.le hs.le)
    rw [le_div_iff₀ hcoef]
    linarith
  have hcut : r * δ = m / 2 := by dsimp [δ]; field_simp
  have hpos : 0 < k * (m / 2) := mul_pos hk (half_pos hm)
  have hstrict : m < r / s * n := by
    rw [le_div_iff₀ hcoef, hcut] at hsup
    linarith
  change s / r * m < n
  rw [div_mul_eq_mul_div, div_lt_iff₀ hr]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hs] at hstrict
  linarith

private def causalDensity (r : ℝ) : ℝ → ℝ := (Ioi 0).indicator (density r)

private theorem causalDensity_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (causalDensity r) := (integrable_indicator_iff measurableSet_Ioi).mpr
      (density_integrable hr 0)

private theorem causalDensity_integral {r : ℝ} (hr : 0 < r) :
    (∫ t, causalDensity r t) = 1 := by
  rw [causalDensity, integral_indicator measurableSet_Ioi, density_integral hr]
  simp

private theorem energy_eq_whole (r : ℝ) (g : ℝ → ℝ) :
    energy r g = ∫ t, causalDensity r t * g t := by
  rw [energy, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [causalDensity, ht]

private theorem density_convolution {r s : ℝ} (hs : 0 < s) (hrs : s < r) (t : ℝ) :
    (∫ v, causalDensity r v * causalDensity s (t - v)) =
      (r * causalDensity s t - s * causalDensity r t) / (r - s) := by
  have hr := hs.trans hrs
  have hd := sub_pos.mpr hrs
  by_cases ht : 0 < t
  · have hpoint (v : ℝ) :
        causalDensity r v * causalDensity s (t - v) =
          (Ioo 0 t).indicator (fun v => (r * s * Real.exp (-s * t)) *
            Real.exp (-(r - s) * v)) v := by
      by_cases h₀ : 0 < v <;> by_cases h₁ : v < t
      · simp only [causalDensity, density, mem_Ioi, mem_Ioo, h₀, sub_pos.mpr h₁, h₁,
          true_and, indicator_of_mem]
        have he : Real.exp (-r * v) * Real.exp (-s * (t - v)) =
            Real.exp (-s * t) * Real.exp (-(r - s) * v) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          _ = r * s * (Real.exp (-r * v) * Real.exp (-s * (t - v))) := by ac_rfl
          _ = _ := by
            rw [he]
            ac_rfl
      · simp [causalDensity, h₀, h₁, not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h₁))]
      · simp [causalDensity, h₀]
      · simp [causalDensity, h₀]
    simp_rw [hpoint]
    rw [integral_indicator measurableSet_Ioo, integral_const_mul]
    have hinterval :
        (∫ v in Ioo 0 t, Real.exp (-(r-s) * v)) =
          (1 - Real.exp (-(r-s) * t)) / (r-s) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
      rw [intervalIntegral.integral_comp_mul_left _ (neg_ne_zero.mpr hd.ne'), integral_exp]
      rw [mul_zero, Real.exp_zero, smul_eq_mul, inv_neg]
      ring
    rw [hinterval]
    simp only [causalDensity, mem_Ioi, ht, indicator_of_mem, density]
    rw [show -r * t = -s * t + (-(r - s) * t) by ring, Real.exp_add]
    ring
  · have hzero (v : ℝ) : causalDensity r v * causalDensity s (t - v) = 0 := by
      by_cases hv : 0 < v
      · have ht' : ¬ 0 < t - v := by linarith
        simp [causalDensity, ht']
      · simp [causalDensity, hv]
    simp_rw [hzero]
    simp [causalDensity, ht]

private def forwardAverage (r : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v, causalDensity r v * g (v + t)

private theorem causalDensity_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 ≤ causalDensity r t :=
  indicator_nonneg (fun v _ => (density_pos hr v).le) t

private theorem forwardAverage_integral {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (forwardAverage r g) ∧ (∫ t, forwardAverage r g t) = ∫ t, g t := by
  let m := ContinuousLinearMap.mul ℝ ℝ
  have hc : forwardAverage r g =
      convolution (fun v => causalDensity r (-v)) g m volume := by
    funext t
    rw [convolution_def, ← integral_neg_eq_self _ volume]
    simp [m, forwardAverage, add_comm]
  have hd := (causalDensity_integrable hr).comp_neg
  refine ⟨?_, ?_⟩
  · rw [hc]
    exact hd.integrable_convolution m hg
  · rw [hc, integral_convolution m hd hg, integral_neg_eq_self, causalDensity_integral hr]
    simp [m]

private theorem causal_weighted_integrable {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : Measurable g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1) :
    Integrable (fun t => causalDensity r t * g t) := by
  refine (causalDensity_integrable hr).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).measurable.indicator measurableSet_Ioi).mul
      hg).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (causalDensity_nonneg hr t) (h₀ t))]
    exact mul_le_of_le_one_right (causalDensity_nonneg hr t) (h₁ t)

private theorem energy_mix {r s : ℝ} (hs : 0 < s) (hrs : s < r)
    {g : ℝ → ℝ} (hg : Measurable g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1) :
    energy s (forwardAverage r g) = (r * energy s g - s * energy r g) / (r - s) := by
  have hr := hs.trans hrs
  let f (t v : ℝ) := causalDensity s v * causalDensity r (t - v) * g t
  have hprod : Integrable (Function.uncurry f) ((volume : Measure ℝ).prod volume) := by
    have h := (causalDensity_integrable hs).convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) (causalDensity_integrable hr)
    simp only [ContinuousLinearMap.mul_apply'] at h
    refine h.mono' (h.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_fst) ?_
    refine Eventually.of_forall fun q => ?_
    have hcausal := mul_nonneg (causalDensity_nonneg hs q.2)
      (causalDensity_nonneg hr (q.1 - q.2))
    change ‖causalDensity s q.2 * causalDensity r (q.1 - q.2) * g q.1‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hcausal (h₀ q.1))]
    exact mul_le_of_le_one_right hcausal (h₁ q.1)
  have hright (v : ℝ) :
      causalDensity s v * forwardAverage r g v = ∫ t, f t v := by
    rw [forwardAverage, ← integral_const_mul, ← integral_add_right_eq_self (fun t => f t v) v]
    apply integral_congr_ae
    filter_upwards with t
    simp [f, mul_assoc]
  have hleft (t : ℝ) :
      (∫ v, f t v) = (r * causalDensity s t - s * causalDensity r t) * g t / (r - s) := by
    have hswap : (∫ v, causalDensity s v * causalDensity r (t - v)) =
        ∫ v, causalDensity r v * causalDensity s (t - v) := by
      rw [← integral_sub_left_eq_self (fun v => causalDensity s v * causalDensity r (t - v))
        volume t]
      simp [mul_comm]
    dsimp only [f]
    rw [integral_mul_const, hswap, density_convolution hs hrs]
    ring
  simp_rw [energy_eq_whole] at *
  simp_rw [hright]
  rw [← integral_integral_swap hprod]
  simp_rw [hleft]
  rw [integral_div]
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub ((causal_weighted_integrable hs hg h₀ h₁).const_mul r)
    ((causal_weighted_integrable hr hg h₀ h₁).const_mul s)]
  simp_rw [integral_const_mul]

private theorem forwardAverage_gap {r s M C : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hM : 0 < M) (hC : 0 ≤ C)
    {g : ℝ → ℝ} (hg : Integrable g) (h₀ : ∀ t, 0 ≤ g t)
    (hmass : (∫ t, g t) ≤ C) (hbound : ∀ t, forwardAverage r g t ≤ M) :
    energy s (forwardAverage r g) ≤ M - density s ((C + 1) / M) := by
  let T := (C + 1) / M
  have hT : 0 < T := by dsimp [T]; positivity
  have hTmul : M * T = C + 1 := by dsimp [T]; field_simp
  let u := forwardAverage r g
  have hu := forwardAverage_integral hr hg
  have hu₀ (t : ℝ) : 0 ≤ u t :=
    integral_nonneg (fun v => mul_nonneg (causalDensity_nonneg hr v) (h₀ (v + t)))
  have hmass' : (∫ t in Ioc 0 T, u t) ≤ C :=
    (setIntegral_le_integral hu.1 (Eventually.of_forall hu₀)).trans (hu.2.trans_le hmass)
  have hμ : volume (Ioc (0 : ℝ) T) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hconst : IntegrableOn (fun _ : ℝ => M) (Ioc 0 T) := integrableOn_const hμ
  have hdeficit (t : ℝ) : 0 ≤ M - u t := sub_nonneg.mpr (hbound t)
  have hD : Integrable (fun t => causalDensity s t * (M - u t)) := by
    refine ((causalDensity_integrable hs).mul_const M).mono' ?_ ?_
    · exact (causalDensity_integrable hs).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.sub hu.1.aestronglyMeasurable)
    · refine Eventually.of_forall fun t => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (causalDensity_nonneg hs t) (hdeficit t))]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (hu₀ t)) (causalDensity_nonneg hs t)
  have hcut : density s T ≤ ∫ t, causalDensity s t * (M - u t) := calc
    _ ≤ density s T * (M * T - (∫ t in Ioc 0 T, u t)) := by
      apply le_mul_of_one_le_right (density_pos hs T).le
      linarith
    _ = ∫ t in Ioc 0 T, density s T * (M - u t) := by
      rw [integral_const_mul, integral_sub hconst hu.1.integrableOn]
      simp [u, Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hT.le, mul_comm]
    _ ≤ ∫ t in Ioc 0 T, causalDensity s t * (M - u t) := by
      refine setIntegral_mono_on ((hconst.sub hu.1.integrableOn).const_mul _)
        hD.integrableOn measurableSet_Ioc (fun t ht => ?_)
      have ht' : 0 < t := ht.1
      apply mul_le_mul_of_nonneg_right _ (hdeficit t)
      simpa [causalDensity, ht'] using density_anti hs ht.2
    _ ≤ _ := setIntegral_le_integral hD (Eventually.of_forall fun t =>
      mul_nonneg (causalDensity_nonneg hs t) (hdeficit t))
  have hdu : Integrable (fun t => causalDensity s t * u t) := by
    convert ((causalDensity_integrable hs).mul_const M).sub hD using 1
    ext t
    simp only [Pi.sub_apply, mul_sub, sub_sub_cancel]
  rw [energy_eq_whole]
  simp_rw [mul_sub] at hcut
  rw [integral_sub ((causalDensity_integrable hs).mul_const M) hdu,
    integral_mul_const, causalDensity_integral hs, one_mul] at hcut
  linarith

/-- If bounded nonnegative profiles are closed under translation and have uniformly bounded
integral, their positive supremal exponential energy strictly drops as the rate decreases. -/
private theorem sup_energy_strict_upper {ι : Type*} [Nonempty ι] {r s C : ℝ}
    (hs : 0 < s) (hrs : s < r) (hC : 0 ≤ C) (g : ι → ℝ → ℝ)
    (hg : ∀ i, Measurable (g i)) (h₀ : ∀ i t, 0 ≤ g i t) (h₁ : ∀ i t, g i t ≤ 1)
    (hint : ∀ i, Integrable (g i)) (hmass : ∀ i, (∫ t, g i t) ≤ C)
    (htranslate : ∀ i t, ∃ j, ∀ v, g j v = g i (v + t))
    (hm : 0 < ⨆ i, energy r (g i)) :
    (⨆ i, energy s (g i)) < ⨆ i, energy r (g i) := by
  let M := ⨆ i, energy r (g i)
  have hr := hs.trans hrs
  let ε := density s ((C + 1) / M)
  have hε : 0 < ε := density_pos hs _
  have hgap : 0 < (1 - s / r) * ε :=
    mul_pos (sub_pos.mpr ((div_lt_iff₀ hr).mpr (by simpa using hrs))) hε
  have hbdd : BddAbove (range (fun i => energy r (g i))) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact energy_le_one hr (hg i) (h₀ i) (h₁ i)⟩
  suffices h : (⨆ i, energy s (g i)) ≤ M - (1 - s / r) * ε by
    exact h.trans_lt (sub_lt_self _ hgap)
  apply ciSup_le
  intro i
  have hbound (t : ℝ) : forwardAverage r (g i) t ≤ M := by
    obtain ⟨j, hj⟩ := htranslate i t
    have heq : forwardAverage r (g i) t = energy r (g j) := by
      rw [energy_eq_whole, forwardAverage]
      simp_rw [hj]
    exact heq.trans_le (le_ciSup hbdd j)
  have h := forwardAverage_gap hr hs hm hC (hint i) (h₀ i) (hmass i) hbound
  change energy s (forwardAverage r (g i)) ≤ M - ε at h
  rw [energy_mix hs hrs (hg i) (h₀ i) (h₁ i), div_le_iff₀ (sub_pos.mpr hrs)] at h
  have hi := mul_le_mul_of_nonneg_left (le_ciSup hbdd i) hs.le
  change s * energy r (g i) ≤ s * M at hi
  have h' : energy s (g i) ≤ (r * M - (r - s) * ε) / r := by
    rw [le_div_iff₀ hr]
    linarith
  convert h' using 1
  field_simp

/-- The normalized Cauchy kernel on the unit interval is the Fourier integral of the
one-sided exponential density with reciprocal width rate. -/
private theorem kernel_eq_exponential {A : ℝ} (hA : 0 < A) (x y : ℝ) :
    (1 - Complex.I * ((A * (x - y) / 2 : ℝ) : ℂ))⁻¹ =
      ∫ t in Ioi (0 : ℝ), (density (2 / A) t : ℂ) *
        Complex.exp (((t * (x - y) : ℝ) : ℂ) * Complex.I) := by
  let r := 2 / A
  let a : ℂ := -(r : ℂ) + ((x - y : ℝ) : ℂ) * Complex.I
  have hr : 0 < r := by dsimp [r]; positivity
  have hare : a.re = -r := by simp [a, Complex.mul_re]
  have ha : a.re < 0 := hare.trans_lt (neg_neg_of_pos hr)
  have hz : a ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at ha
    exact (lt_irrefl 0) ha
  have hpoint (t : ℝ) : (density r t : ℂ) *
        Complex.exp (((t * (x - y) : ℝ) : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp (a * t) := by
    simp only [density, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_exp, mul_assoc]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    simp only [a, Complex.ofReal_sub]
    ring
  change _ = ∫ t in Ioi (0 : ℝ), (density r t : ℂ) *
        Complex.exp (((t * (x - y) : ℝ) : ℂ) * Complex.I)
  simp_rw [hpoint]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hscale : a = -(r : ℂ) * (1 - Complex.I * ((A * (x - y) / 2 : ℝ) : ℂ)) := by
    dsimp [a, r]
    push_cast
    field_simp [hA.ne']
    ring
  rw [hscale] at hz
  have hk := (mul_ne_zero_iff.mp hz).2
  rw [hscale]
  field_simp [hk, hn]

/-- Normalized Lebesgue measure on the unit window. -/
def windowMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1) 1)

instance : IsProbabilityMeasure windowMeasure := ⟨by
  rw [windowMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  change ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 - -1) = 1
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num⟩

/-- The complex Hilbert space of the normalized unit window. -/
abbrev WindowL2 := Lp ℂ 2 windowMeasure

private def phase (t x : ℝ) : ℂ := Complex.exp ((↑(-(t * x)) : ℂ) * Complex.I)

private theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (t u x : ℝ) : phase (t + u) x = phase t x * phase u x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem window_integrable (f : WindowL2) : Integrable f windowMeasure :=
  (Lp.memLp f).integrable (by norm_num)

private theorem window_l1_bound (f : WindowL2) :
    (∫ x, ‖f x‖ ∂windowMeasure) ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private def windowFourier (f : WindowL2) (t : ℝ) : ℂ :=
  ∫ x, phase t x * f x ∂windowMeasure

private theorem windowFourier_norm (f : WindowL2) (t : ℝ) : ‖windowFourier f t‖ ≤ ‖f‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, phase_norm, one_mul]
  exact window_l1_bound f

private theorem windowFourier_continuous (f : WindowL2) : Continuous (windowFourier f) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) ?_ ?_
    (window_integrable f).norm ?_
  · exact Eventually.of_forall fun u =>
      ((show Continuous (phase u) from by unfold phase; fun_prop).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
  · exact Eventually.of_forall fun u => Eventually.of_forall fun x => by
      rw [norm_mul, phase_norm, one_mul]
  · refine Eventually.of_forall fun x => ?_
    exact (show Continuous fun u => phase u x * f x from by unfold phase; fun_prop).continuousAt

private def windowProfile (f : WindowL2) (t : ℝ) : ℝ := ‖windowFourier f t‖ ^ 2

private theorem windowProfile_continuous (f : WindowL2) : Continuous (windowProfile f) :=
  (windowFourier_continuous f).norm.pow 2

private def unitConstant : WindowL2 := Lp.const 2 windowMeasure (1 : ℂ)

private theorem unitConstant_norm : ‖unitConstant‖ = 1 := by
  simp [unitConstant, Lp.norm_const' 2 windowMeasure (1 : ℂ) (by norm_num : (2 : ENNReal) ≠ 0)
    (by norm_num : (2 : ENNReal) ≠ ⊤), Measure.real]

private theorem unitConstant_fourier_zero : windowFourier unitConstant 0 = 1 := by
  have heq : (fun x => phase 0 x * unitConstant x) =ᵐ[windowMeasure] (fun _ => (1 : ℂ)) := by
    filter_upwards [Lp.coeFn_const 2 windowMeasure (1 : ℂ)] with x hx
    change unitConstant x = 1 at hx
    simp [phase, hx]
  rw [windowFourier, integral_congr_ae heq]
  simp [Measure.real]

private theorem windowProfile_translate (f : WindowL2) (t : ℝ) :
    ∃ u : WindowL2, ‖u‖ = ‖f‖ ∧ ∀ v, windowProfile u v = windowProfile f (v + t) := by
  let m : ℝ → ℂ := fun x => phase t x * f x
  have hnorm : ∀ x, ‖m x‖ = ‖f x‖ := by intro x; simp [m, phase_norm]
  have hm : MemLp m 2 windowMeasure := (Lp.memLp f).congr_norm
    ((show Continuous (phase t) from by unfold phase; fun_prop).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun x => (hnorm x).symm)
  refine ⟨hm.toLp m, ?_, ?_⟩
  · rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_congr_norm_ae hm.aestronglyMeasurable (Lp.aestronglyMeasurable f)
        (Eventually.of_forall hnorm)]
  · intro v
    unfold windowProfile windowFourier
    congr 2
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    change hm.toLp m x = m x at hx
    rw [hx, phase_add]
    simp [m, mul_assoc]

private theorem windowProfile_positive_energy {r : ℝ} (hr : 0 < r) :
    0 < energy r (windowProfile unitConstant) := by
  have hpositive : 0 < windowProfile unitConstant 0 := by
    simp [windowProfile, unitConstant_fourier_zero]
  obtain ⟨δ, hδ, hsmall⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (windowProfile_continuous unitConstant)) 0 hpositive
  have hi := weighted_integrable hr 0 (windowProfile_continuous unitConstant).measurable
    (fun _ => sq_nonneg _) (fun t => by
      apply pow_le_one₀ (norm_nonneg _) _
      rw [← unitConstant_norm]
      exact windowFourier_norm _ _)
  rw [energy, integral_pos_iff_support_of_nonneg
    (fun t => mul_nonneg (density_pos hr t).le
      (show 0 ≤ windowProfile unitConstant t from sq_nonneg _)) hi]
  have hsubset : Ioo 0 δ ⊆ Function.support
      (fun t => density r t * windowProfile unitConstant t) := by
    intro t ht
    refine (mul_pos (density_pos hr t) (hsmall ?_)).ne'
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2
  refine lt_of_lt_of_le ?_ (measure_mono hsubset)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (fun t ht => ht.1),
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
  exact hδ

private def windowExtension (f : WindowL2) : ℝ → ℂ := (Icc (-1) 1).indicator f

private theorem windowMeasure_scale :
    (volume : Measure ℝ).restrict (Icc (-1) 1) = ENNReal.ofReal 2 • windowMeasure := by
  rw [windowMeasure, smul_smul, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem windowExtension_memLp (f : WindowL2) : MemLp (windowExtension f) 2 := by
  apply (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
  rw [windowMeasure_scale]
  exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top

private theorem windowExtension_integrable (f : WindowL2) : Integrable (windowExtension f) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  rw [IntegrableOn, windowMeasure_scale]
  exact (window_integrable f).smul_measure ENNReal.ofReal_ne_top

private theorem windowExtension_mass (f : WindowL2) :
    (∫⁻ x, ‖windowExtension f x‖ₑ ^ 2) = ENNReal.ofReal 2 * ‖f‖ₑ ^ 2 := by
  have heq : (fun x => ‖windowExtension f x‖ₑ ^ 2) =
      (Icc (-1) 1).indicator (fun x => ‖f x‖ₑ ^ 2) := by
    ext x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1 <;> simp [windowExtension, hx]
  rw [heq, lintegral_indicator measurableSet_Icc, windowMeasure_scale,
    lintegral_smul_measure, Lp.enorm_def]
  simp only [smul_eq_mul]
  congr 1
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
    (by norm_num) (Lp.aestronglyMeasurable f)).symm

private def WindowUnit := {f : WindowL2 // ‖f‖ = 1}

private instance : Nonempty WindowUnit := ⟨⟨unitConstant, unitConstant_norm⟩⟩

private theorem unitProfile_le_one (f : WindowUnit) (t : ℝ) : windowProfile f.1 t ≤ 1 := by
  apply pow_le_one₀ (norm_nonneg _) _
  exact (windowFourier_norm _ _).trans_eq f.2

/-- Supremum of the exponentially weighted Fourier energies of unit window functions. -/
def spectralWindowValue (A : ℝ) : ℝ :=
  ⨆ f : WindowUnit, energy (2 / A) (windowProfile f.1)

private theorem spectralWindowValue_pos {A : ℝ} (hA : 0 < A) :
    0 < spectralWindowValue A := by
  have hr : 0 < 2 / A := by positivity
  have hbdd : BddAbove (range (fun f : WindowUnit => energy (2 / A) (windowProfile f.1))) :=
    ⟨1, by rintro _ ⟨f, rfl⟩
           exact energy_le_one hr (windowProfile_continuous f.1).measurable
             (fun _ => sq_nonneg _) (unitProfile_le_one f)⟩
  exact (windowProfile_positive_energy hr).trans_le
    (le_ciSup hbdd ⟨unitConstant, unitConstant_norm⟩)

private theorem windowFourier_eq_angular (f : WindowL2) (t : ℝ) :
    D5.S3.Weil.ZetaGamma.FormCore.LineFourier.angularFourier (windowExtension f) t =
      (2 : ℂ) * windowFourier f t := by
  rw [D5.S3.Weil.ZetaGamma.FormCore.LineFourier.angularFourier_eq_integral, windowFourier]
  have heq :
      (fun x => phase t x * windowExtension f x) =
        (Icc (-1) 1).indicator (fun x => phase t x * f x) := by
    ext x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1 <;> simp [windowExtension, hx]
  change (∫ x, phase t x * windowExtension f x) = _
  rw [heq, integral_indicator measurableSet_Icc, windowMeasure_scale, integral_smul_measure]
  norm_num [Complex.real_smul]

private theorem unitProfile_mass (f : WindowUnit) :
    Integrable (windowProfile f.1) ∧ (∫ t, windowProfile f.1 t) = Real.pi := by
  have h := D5.S3.Weil.ZetaGamma.FormCore.LineFourier.angular_extended_plancherel
    (windowExtension_integrable f.1) (windowExtension_memLp f.1)
  rw [windowExtension_mass] at h
  have hn : ‖f.1‖ₑ = 1 := by rw [← ofReal_norm, f.2, ENNReal.ofReal_one]
  rw [hn, one_pow, mul_one] at h
  simp_rw [windowFourier_eq_angular, enorm_mul, mul_pow] at h
  rw [lintegral_const_mul'' _ ((windowFourier_continuous f.1).aestronglyMeasurable.enorm.pow_const
    (2 : ℕ)), ← mul_assoc] at h
  have htwo : ‖(2 : ℂ)‖ₑ = ENNReal.ofReal 2 := by
    rw [← ofReal_norm, Complex.norm_ofNat]
  have hcoef : ENNReal.ofReal (1 / (2 * Real.pi)) * ‖(2 : ℂ)‖ₑ ^ 2 =
      ENNReal.ofReal (2 / Real.pi) := by
    rw [htwo, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero]
  rw [hcoef] at h
  have hpos : 0 < (2 / Real.pi : ℝ) := by positivity
  have hresult : (∫⁻ t, ENNReal.ofReal (windowProfile f.1 t)) = ENNReal.ofReal Real.pi := by
    dsimp only [windowProfile]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    let c := ENNReal.ofReal (2 / Real.pi)
    have hc : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top
    have hval : c * ENNReal.ofReal Real.pi = ENNReal.ofReal 2 := by
      dsimp [c]
      rw [← ENNReal.ofReal_mul hpos.le]
      congr 1
      field_simp [Real.pi_ne_zero]
    change ENNReal.ofReal 2 = c * _ at h
    rw [← one_mul (∫⁻ t, ‖windowFourier f.1 t‖ₑ ^ 2), ← hc, mul_assoc, ← h, ← hval,
      ← mul_assoc, hc, one_mul]
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ)] windowProfile f.1 :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (windowProfile f.1) := by
    refine ⟨(windowProfile_continuous f.1).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hresult]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hi.aestronglyMeasurable, hresult,
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-- The strict width comparison for the normalized continuous Fourier Rayleigh values. -/
private theorem spectral_window_strict_comparison {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    (A / B) * spectralWindowValue A < spectralWindowValue B ∧
      spectralWindowValue B < spectralWindowValue A := by
  have hB := hA.trans hAB
  have hs : 0 < 2 / B := by positivity
  have hrs : 2 / B < 2 / A := div_lt_div_of_pos_left (by norm_num) hA hAB
  let g (f : WindowUnit) := windowProfile f.1
  have hg (f : WindowUnit) : Measurable (g f) := (windowProfile_continuous f.1).measurable
  have h₀ (f : WindowUnit) (t : ℝ) : 0 ≤ g f t := sq_nonneg _
  have hm := spectralWindowValue_pos hA
  constructor
  · have h := sup_energy_strict_lower hs hrs g hg h₀ unitProfile_le_one hm
    have hquot : (2 / B) / (2 / A) = A / B := by field_simp
    simpa only [spectralWindowValue, hquot, g] using h
  · refine sup_energy_strict_upper hs hrs Real.pi_pos.le g hg h₀ unitProfile_le_one
      (fun f => (unitProfile_mass f).1) (fun f => (unitProfile_mass f).2.le) ?_ hm
    intro f t
    obtain ⟨u, hu, huv⟩ := windowProfile_translate f.1 t
    exact ⟨⟨u, hu.trans f.2⟩, huv⟩

/-- The Cauchy kernel after writing the physical coordinates as `A * x` and `A * y`. -/
def windowKernel (A x y : ℝ) : ℂ :=
  (1 - Complex.I * ((A * (x - y) / 2 : ℝ) : ℂ))⁻¹

private theorem windowKernel_norm (A x y : ℝ) : ‖windowKernel A x y‖ ≤ 1 := by
  rw [windowKernel, norm_inv, inv_le_one_iff₀]
  right
  have h := Complex.abs_re_le_norm (1 - Complex.I * ((A * (x - y) / 2 : ℝ) : ℂ))
  simpa [Complex.mul_re] using h

private theorem windowKernel_continuous (A : ℝ) :
    Continuous fun q : ℝ × ℝ => windowKernel A q.1 q.2 := by
  have hnonzero (q : ℝ × ℝ) :
      1 - Complex.I * ((A * (q.1 - q.2) / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    simpa [Complex.mul_re] using (congrArg Complex.re h)
  unfold windowKernel
  exact (by fun_prop : Continuous fun q : ℝ × ℝ =>
    1 - Complex.I * ((A * (q.1 - q.2) / 2 : ℝ) : ℂ)).inv₀ hnonzero

private def kernelApply (A : ℝ) (f : WindowL2) (x : ℝ) : ℂ :=
  ∫ y, windowKernel A x y * f y ∂windowMeasure

private theorem windowKernel_integrable (A x : ℝ) (f : WindowL2) :
    Integrable (fun y => windowKernel A x y * f y) windowMeasure := by
  refine (window_integrable f).norm.mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact ((windowKernel_continuous A).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (windowKernel_norm A x y)

private theorem kernelApply_norm (A : ℝ) (f : WindowL2) (x : ℝ) :
    ‖kernelApply A f x‖ ≤ ‖f‖ := by
  refine (norm_integral_le_of_norm_le (window_integrable f).norm ?_).trans (window_l1_bound f)
  exact Eventually.of_forall fun y => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (windowKernel_norm A x y)

private theorem kernelApply_memLp (A : ℝ) (f : WindowL2) :
    MemLp (kernelApply A f) 2 windowMeasure := by
  have hm : StronglyMeasurable (kernelApply A f) :=
    StronglyMeasurable.integral_prod_right
      (f := fun x y => windowKernel A x y * f y)
      ((windowKernel_continuous A).stronglyMeasurable.mul
        ((Lp.stronglyMeasurable f).comp_measurable measurable_snd))
  exact (memLp_const ‖f‖).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (kernelApply_norm A f))

private def kernelLinear (A : ℝ) : WindowL2 →ₗ[ℂ] WindowL2 where
  toFun f := (kernelApply_memLp A f).toLp (kernelApply A f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((kernelApply_memLp A f).toLp _) ((kernelApply_memLp A g).toLp _),
      (kernelApply_memLp A f).coeFn_toLp, (kernelApply_memLp A g).coeFn_toLp,
      (kernelApply_memLp A (f + g)).coeFn_toLp] with x hadd hf hg hfg
    simp only [Pi.add_apply] at hadd
    rw [hfg, hadd, hf, hg]
    simp only [kernelApply]
    rw [← integral_add (windowKernel_integrable A x f)
      (windowKernel_integrable A x g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    change (f + g) y = f y + g y at hy
    rw [hy, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c ((kernelApply_memLp A f).toLp _),
      (kernelApply_memLp A (c • f)).coeFn_toLp, (kernelApply_memLp A f).coeFn_toLp]
      with x hsmul hcf hf
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsmul ⊢
    rw [hcf, hsmul, hf]
    rw [kernelApply, kernelApply, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    change (c • f) y = c * f y at hy
    rw [hy, mul_left_comm]

/-- The bounded integral operator of the Cauchy kernel in unit-window coordinates. -/
def windowOperator (A : ℝ) : WindowL2 →L[ℂ] WindowL2 :=
  (kernelLinear A).mkContinuous 1 (fun f => by
    change ‖(kernelApply_memLp A f).toLp (kernelApply A f)‖ ≤ 1 * ‖f‖
    rw [Lp.norm_toLp, one_mul]
    have hle : eLpNorm (kernelApply A f) 2 windowMeasure ≤
        eLpNorm (fun _ : ℝ => ‖f‖) 2 windowMeasure :=
      eLpNorm_mono_real (kernelApply_memLp A f).aestronglyMeasurable (kernelApply_norm A f)
    refine (ENNReal.toReal_mono (memLp_const ‖f‖).ne hle).trans_eq ?_
    rw [eLpNorm_const' _ (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤)]
    simp)

theorem windowOperator_apply (A : ℝ) (f : WindowL2) :
    windowOperator A f =ᵐ[windowMeasure]
      (fun x => ∫ y, windowKernel A x y * f y ∂windowMeasure) :=
  (kernelApply_memLp A f).coeFn_toLp

private theorem phase_pair (t x y : ℝ) :
    Complex.exp (((t * (x - y) : ℝ) : ℂ) * Complex.I) =
      conj (phase t x) * phase t y := by
  rw [phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private theorem kernelApply_fourier {A : ℝ} (hA : 0 < A) (f : WindowL2) (x : ℝ) :
    kernelApply A f x = ∫ t in Ioi (0 : ℝ),
      (density (2 / A) t : ℂ) * conj (phase t x) * windowFourier f t := by
  let r := 2 / A
  have hr : 0 < r := by dsimp [r]; positivity
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (y t : ℝ) := (density r t : ℂ) * (conj (phase t x) * phase t y) * f y
  have hF : Integrable (Function.uncurry F) (windowMeasure.prod ν) := by
    have h : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * density r p.2)
        (windowMeasure.prod ν) := (window_integrable f).norm.mul_prod (density_integrable hr 0)
    refine h.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hc : Continuous fun p : ℝ × ℝ =>
          (density r p.2 : ℂ) * conj (phase p.2 x) * phase p.2 p.1 := by
        unfold density phase
        fun_prop
      refine (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_fst).congr ?_
      exact Eventually.of_forall fun p => by
        simp only [Pi.mul_apply, Function.uncurry, F, mul_assoc]
    · change ‖(density r p.2 : ℂ) * (conj (phase p.2 x) * phase p.2 p.1) * f p.1‖ ≤ _
      simp only [norm_mul, Complex.norm_conj, phase_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (density_pos hr _), mul_one]
      rw [mul_comm]
  unfold kernelApply
  simp_rw [windowKernel, kernel_eq_exponential hA, phase_pair, ← integral_mul_const]
  change (∫ y, ∫ t, F y t ∂ν ∂windowMeasure) = _
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards with t
  rw [windowFourier, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [F]
  ring

private theorem inner_windowOperator {A : ℝ} (hA : 0 < A) (f g : WindowL2) :
    ⟪f, windowOperator A g⟫_ℂ =
      ∫ t in Ioi (0 : ℝ), (density (2 / A) t : ℂ) *
        conj (windowFourier f t) * windowFourier g t := by
  let r := 2 / A
  have hr : 0 < r := by dsimp [r]; positivity
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (x t : ℝ) := conj (f x) * ((density r t : ℂ) * conj (phase t x) * windowFourier g t)
  have hF : Integrable (Function.uncurry F) (windowMeasure.prod ν) := by
    have h : Integrable (fun p : ℝ × ℝ => (‖f p.1‖ * density r p.2) * ‖g‖)
        (windowMeasure.prod ν) :=
      ((window_integrable f).norm.mul_prod (density_integrable hr 0)).mul_const _
    refine h.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hc : Continuous fun p : ℝ × ℝ =>
          (density r p.2 : ℂ) * conj (phase p.2 p.1) * windowFourier g p.2 := by
        have hw := windowFourier_continuous g
        unfold density phase
        fun_prop
      have hf := Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
      exact hf.comp_fst.mul hc.aestronglyMeasurable
    · change ‖conj (f p.1) *
          ((density r p.2 : ℂ) * conj (phase p.2 p.1) * windowFourier g p.2)‖ ≤ _
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, phase_norm,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (density_pos hr _), mul_one,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (windowFourier_norm g p.2)
        (mul_nonneg (norm_nonneg _) (density_pos hr _).le)
  rw [L2.inner_def]
  calc
    _ = ∫ x, ∫ t, F x t ∂ν ∂windowMeasure := by
      apply integral_congr_ae
      filter_upwards [windowOperator_apply A g] with x hx
      rw [RCLike.inner_apply', hx]
      change conj (f x) * kernelApply A g x = _
      rw [kernelApply_fourier hA, ← integral_const_mul]
    _ = _ := by
      rw [integral_integral_swap hF]
      apply integral_congr_ae
      filter_upwards with t
      rw [windowFourier, ← integral_conj, ← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F, map_mul]
      ring

private theorem windowOperator_symmetric {A : ℝ} (hA : 0 < A) :
    (windowOperator A : WindowL2 →ₗ[ℂ] WindowL2).IsSymmetric := by
  intro f g
  change ⟪windowOperator A f, g⟫_ℂ = ⟪f, windowOperator A g⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) (windowOperator A f) g, inner_windowOperator hA g f,
    inner_windowOperator hA f g, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

private theorem windowOperator_inner_self {A : ℝ} (hA : 0 < A) (f : WindowL2) :
    ⟪f, windowOperator A f⟫_ℂ = (energy (2 / A) (windowProfile f) : ℂ) := by
  rw [inner_windowOperator hA, energy, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_assoc, Complex.conj_mul', windowProfile, Complex.ofReal_mul, Complex.ofReal_pow]

private theorem windowUnit_rayleigh {A : ℝ} (hA : 0 < A) (f : WindowUnit) :
    (windowOperator A).rayleighQuotient f.1 = energy (2 / A) (windowProfile f.1) := by
  have hswap := windowOperator_symmetric hA f.1 f.1
  change ⟪windowOperator A f.1, f.1⟫_ℂ = _ at hswap
  simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    f.2, hswap, windowOperator_inner_self hA]

/-- The spectral Rayleigh value equals the operator norm of the normalized Cauchy kernel. -/
theorem spectralWindowValue_eq_norm {A : ℝ} (hA : 0 < A) :
    spectralWindowValue A = ‖windowOperator A‖ := by
  let T := windowOperator A
  have hr : 0 < 2 / A := by positivity
  have he (f : WindowUnit) : 0 ≤ energy (2 / A) (windowProfile f.1) :=
    setIntegral_nonneg measurableSet_Ioi (fun t _ => mul_nonneg (density_pos hr t).le (sq_nonneg _))
  have hbdd : BddAbove (range (fun f : WindowUnit => energy (2 / A) (windowProfile f.1))) :=
    ⟨1, by rintro _ ⟨f, rfl⟩
           exact energy_le_one hr (windowProfile_continuous f.1).measurable
             (fun _ => sq_nonneg _) (unitProfile_le_one f)⟩
  change _ = ‖T‖
  refine le_antisymm (ciSup_le fun f => ?_) ?_
  · simpa only [T, windowUnit_rayleigh hA, abs_of_nonneg (he f)] using
      T.rayleighQuotient_le_norm f.1
  · rw [T.norm_eq_iSup_rayleighQuotient (windowOperator_symmetric hA)]
    apply ciSup_le
    intro f
    by_cases hf : f = 0
    · simp only [hf, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      exact (spectralWindowValue_pos hA).le
    · let c : ℂ := ((‖f‖⁻¹ : ℝ) : ℂ)
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hf))
      have hnorm : ‖c • f‖ = 1 := by
        rw [norm_smul]
        simp [c, norm_ne_zero_iff.mpr hf]
      let u : WindowUnit := ⟨c • f, hnorm⟩
      have hqui : T.rayleighQuotient f = T.rayleighQuotient u.1 :=
        (T.rayleigh_smul f hc).symm
      rw [hqui, windowUnit_rayleigh hA, abs_of_nonneg (he u)]
      exact le_ciSup hbdd u

/-- The normalized Cauchy kernel obeys the two strict width inequalities. -/
theorem window_operator_strict_comparison {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    (A / B) * ‖windowOperator A‖ < ‖windowOperator B‖ ∧
      ‖windowOperator B‖ < ‖windowOperator A‖ := by
  rw [← spectralWindowValue_eq_norm hA, ← spectralWindowValue_eq_norm (hA.trans hAB)]
  exact spectral_window_strict_comparison hA hAB


private theorem expEnergy_le_capped_mass {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {g : ℝ → ℝ} (hg : Measurable g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1)
    (hi : Integrable g) (hm : (∫ t, g t) ≤ C) :
    energy r g ≤ 1 - Real.exp (-r * C) := by
  let w := density r
  let c := w C
  have hc : 0 ≤ c := (density_pos hr C).le
  let s := Ioc (0 : ℝ) C
  let u := Ioi C
  have hs : MeasurableSet s := measurableSet_Ioc
  have hu : MeasurableSet u := measurableSet_Ioi
  have hsu : Disjoint s u := by
    refine Set.disjoint_left.mpr ?_
    exact fun _ ht hv => not_lt_of_ge ht.2 hv
  have hsplit : s ∪ u = Ioi 0 := Ioc_union_Ioi_eq_Ioi hC
  have hui : u ⊆ Ioi 0 := fun _ ht => hC.trans_lt ht
  have hsi : s ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hw : IntegrableOn w (Ioi (0 : ℝ)) := density_integrable hr 0
  have hwg : IntegrableOn (fun t => w t * g t) (Ioi (0 : ℝ)) :=
    weighted_integrable hr 0 hg h₀ h₁
  have hconst : IntegrableOn (fun _ : ℝ => c) s :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hlocal :
      (∫ t in s, w t * g t) + c * C - c * (∫ t in s, g t) ≤ ∫ t in s, w t := by
    have hpoint : ∀ t ∈ s, w t * g t + c - c * g t ≤ w t := by
      intro t ht
      have hwt : c ≤ w t := density_anti hr ht.2
      nlinarith [mul_nonneg (sub_nonneg.mpr hwt) (sub_nonneg.mpr (h₁ t))]
    have hsum : IntegrableOn (fun t => w t * g t + c) s :=
      (hwg.mono_set hsi).add hconst
    have hmul : IntegrableOn (fun t => c * g t) s := hi.integrableOn.const_mul c
    have h := setIntegral_mono_on (hsum.sub hmul) (hw.mono_set hsi) hs hpoint
    change (∫ t in s, (w t * g t + c) - c * g t) ≤ _ at h
    rw [integral_sub hsum hmul, integral_add (hwg.mono_set hsi) hconst, integral_const_mul,
      setIntegral_const, smul_eq_mul] at h
    simpa [s, Real.volume_real_Ioc_of_le hC, mul_comm C c] using h
  have htail :
      (∫ t in u, w t * g t) ≤ c * ∫ t in u, g t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hwg.mono_set hui) (hi.integrableOn.const_mul c) hu ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (density_anti hr ht.le) (h₀ t)
  have hmass : (∫ t in s, g t) + (∫ t in u, g t) ≤ C := by
    rw [← setIntegral_union hsu hu hi.integrableOn hi.integrableOn, hsplit]
    exact setIntegral_le_integral hi (Eventually.of_forall h₀) |>.trans hm
  have htarget : (∫ t in s, w t) = 1 - Real.exp (-r * C) := by
    have h := setIntegral_union hsu hu (hw.mono_set hsi) (hw.mono_set hui)
    rw [hsplit, density_integral hr 0, density_integral hr C, mul_zero, Real.exp_zero] at h
    linarith
  rw [energy, ← hsplit, setIntegral_union hsu hu (hwg.mono_set hsi) (hwg.mono_set hui)]
  change (∫ t in s, w t * g t) + (∫ t in u, w t * g t) ≤ _
  rw [← htarget]
  linarith [mul_le_mul_of_nonneg_left hmass hc]

private theorem spectralWindowValue_le_capped_mass {A : ℝ} (hA : 0 < A) :
    spectralWindowValue A ≤ 1 - Real.exp (-(2 / A) * Real.pi) := by
  rw [spectralWindowValue]
  apply ciSup_le
  intro f
  exact expEnergy_le_capped_mass (by positivity) Real.pi_pos.le
    (windowProfile_continuous f.1).measurable (fun _ => sq_nonneg _)
    (unitProfile_le_one f) (unitProfile_mass f).1 (unitProfile_mass f).2.le


private theorem integral_gaussian_tail_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    (∫ x in Ioi R, Real.exp (-a * x ^ 2)) ≤ Real.exp (-a * R ^ 2) / (2 * a * R) := by
  let k := 2 * a * R
  have hk : 0 < k := by dsimp [k]; positivity
  have hminor := (integrable_exp_neg_mul_sq ha).integrableOn (s := Ioi R)
  have hmajor := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) R).const_mul
    (Real.exp (a * R ^ 2))
  calc
    (∫ x in Ioi R, Real.exp (-a * x ^ 2)) ≤
        ∫ x in Ioi R, Real.exp (a * R ^ 2) * Real.exp (-k * x) := by
      refine setIntegral_mono_on hminor hmajor measurableSet_Ioi ?_
      intro x hx
      rw [← Real.exp_add, Real.exp_le_exp]
      dsimp [k]
      nlinarith [mul_nonneg ha.le (sq_nonneg (x - R))]
    _ = Real.exp (-a * R ^ 2) / (2 * a * R) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hk)]
      have he : a * R ^ 2 + -k * R = -a * R ^ 2 := by dsimp [k]; ring
      rw [show (-Real.exp (-k * R)) / -k = Real.exp (-k * R) / k by simp,
        ← mul_div_assoc, ← Real.exp_add, he]

private theorem angularFourier_real_gaussian {a : ℝ} (ha : 0 < a) (t : ℝ) :
    D5.S3.Weil.ZetaGamma.FormCore.LineFourier.angularFourier
        (fun x => (Real.exp (-a * x ^ 2) : ℂ)) t =
      (↑(Real.sqrt (Real.pi / a) * Real.exp (-t ^ 2 / (4 * a))) : ℂ) := by
  rw [D5.S3.Weil.ZetaGamma.FormCore.LineFourier.angularFourier_eq_integral]
  have hf := fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha) (-(t : ℂ))
  have harg (x : ℝ) : ((↑(-(t * x)) : ℂ) * Complex.I) =
      Complex.I * (-↑t) * (↑x : ℂ) := by push_cast; ring
  simp_rw [harg, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow]
  rw [hf]
  push_cast
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / a)]
  push_cast
  simp


private theorem shifted_energy_ge_symm_band {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {g : ℝ → ℝ} (hg : Continuous g) (h₀ : ∀ t, 0 ≤ g t) (h₁ : ∀ t, g t ≤ 1)
    (heven : Function.Even g) :
    density r R * (∫ t in Icc (-R) R, g t) ≤ energy r (fun t => g (t - R)) := by
  let w := fun t => density r (R + t) * g t
  let c := density r R
  have hw : Continuous w := by
    dsimp [w, density]
    fun_prop
  have hband : (∫ x in (0 : ℝ)..(2 * R), density r x * g (x - R)) =
      ∫ t in (-R)..R, w t := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun t => density r (R + t) * g t) (a := 0) (b := 2 * R) R
    rw [zero_sub, show 2 * R - R = R by ring] at h
    simpa only [add_sub_cancel_left, show ∀ x : ℝ, R + (x - R) = x by intro x; ring,
      w] using h
  have hmono : (∫ t in (0 : ℝ)..(2 * R), density r t * g (t - R)) ≤
      energy r (fun t => g (t - R)) := by
    rw [intervalIntegral.integral_of_le (by positivity), energy]
    refine setIntegral_mono_set
      (weighted_integrable hr 0 (hg.comp (continuous_id.sub continuous_const)).measurable
        (fun t => h₀ _) (fun t => h₁ _))
      (Eventually.of_forall fun t => mul_nonneg (density_pos hr t).le (h₀ _))
      (Eventually.of_forall fun t ht => ht.1)
  have hweight (t : ℝ) : 2 * c * g t ≤ w t + w (-t) := by
    have h1 := Real.add_one_le_exp (r * t)
    have h2 := Real.add_one_le_exp (-(r * t))
    have h : 2 ≤ Real.exp (r * t) + Real.exp (-(r * t)) := by linarith
    have hf := mul_le_mul_of_nonneg_right h (mul_nonneg (density_pos hr R).le (h₀ t))
    simp only [w, c, heven t, density] at hf ⊢
    rw [show -r * (R + t) = -r * R + -(r * t) by ring,
      show -r * (R + -t) = -r * R + r * t by ring, Real.exp_add, Real.exp_add]
    convert hf using 1 <;> ring
  have hp :
      (∫ t in (0 : ℝ)..R, 2 * c * g t) ≤ ∫ t in (0 : ℝ)..R, w t + w (-t) := by
    apply intervalIntegral.integral_mono_on hR.le
    · exact (continuous_const.mul hg).intervalIntegrable _ _
    · exact (hw.add (hw.comp continuous_neg)).intervalIntegrable _ _
    · exact fun t _ => hweight t
  have hwneg := intervalIntegral.integral_comp_neg w (a := 0) (b := R)
  rw [neg_zero] at hwneg
  have hwni : IntervalIntegrable (fun t => w (-t)) volume 0 R :=
    (hw.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hw.intervalIntegrable _ _) hwni, hwneg,
    add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)] at hp
  have hge (x : ℝ) : g (-x) = g x := heven x
  have hgneg : (∫ t in (0 : ℝ)..R, g t) = ∫ t in (-R)..(0 : ℝ), g t := by
    simpa only [hge, neg_zero] using intervalIntegral.integral_comp_neg g (a := 0) (b := R)
  have hmass : (∫ t in Icc (-R) R, g t) = 2 * ∫ t in (0 : ℝ)..R, g t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (-R) 0) (hg.intervalIntegrable 0 R), ← hgneg, two_mul]
  calc
    density r R * (∫ t in Icc (-R) R, g t) =
        2 * c * (∫ t in (0 : ℝ)..R, g t) := by rw [hmass]; dsimp [c]; ring
    _ ≤ (∫ t in (-R)..R, w t) := hp
    _ ≤ _ := hband ▸ hmono


open D5.S3.Weil.ZetaGamma.FormCore.LineFourier in
private theorem angular_mass {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun t => ‖angularFourier f t‖ ^ 2) ∧
      (∫ t, ‖angularFourier f t‖ ^ 2) = (2 * Real.pi) * (∫ x, ‖f x‖ ^ 2) := by
  have hx := h₂.integrable_norm_pow (p := 2) (by norm_num)
  have hp := angular_extended_plancherel h₁ h₂
  have hfinite : (∫⁻ x, ‖f x‖ₑ ^ 2) ≠ ⊤ := by
    rw [squared_mass_eq_eLpNorm f h₂.aestronglyMeasurable]
    rw [pow_two]
    exact ENNReal.mul_ne_top h₂.ne h₂.ne
  have hc : ENNReal.ofReal (1 / (2 * Real.pi)) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    positivity
  have hfrequency : (∫⁻ t, ‖angularFourier f t‖ₑ ^ 2) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hc] at hp
    exact hfinite hp
  have hpositive (x : ℂ) : (ENNReal.ofReal (‖x‖ ^ 2)) = ‖x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont : Continuous (angularFourier f) :=
    (continuous_raw_fourier h₁).comp (continuous_id.div_const _)
  have hy : Integrable (fun t => ‖angularFourier f t‖ ^ 2) := by
    refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [hpositive]
    exact hfrequency.lt_top
  refine ⟨hy, ?_⟩
  have hpR := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi))] at hpR
  simp_rw [← hpositive] at hpR
  rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hy (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at hpR
  field_simp [Real.pi_ne_zero] at hpR
  linarith
end D5.S3.Analytic.Fourier.ExponentialWindowComparison
