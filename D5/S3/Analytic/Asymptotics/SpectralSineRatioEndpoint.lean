/- GID: D5/S3/Analytic/Asymptotics/SpectralSineRatioEndpoint
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralSineRatioEndpoint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An affine combination of sine ratios is bounded by its endpoint values. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint comparison for spectral sine ratios

The ratio of Wronskians controls adjacent secant slopes of two sine
ratios. It implies an endpoint bound for the linear combination used
to test the four-point spectral contrast across the full band.
-/

open Set
open scoped Topology

namespace SpectralSineRatioEndpoint

private theorem secant_ratio_anti (F G F' G' : ℝ → ℝ)
    (hFc : ContinuousOn F (Icc 0 1)) (hGc : ContinuousOn G (Icc 0 1))
    (hF : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hG : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' x) x)
    (hGp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < G' x)
    (hA : AntitoneOn (fun x => F' x / G' x) (Ioo 0 1))
    {x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1) :
    0 < G y - G x ∧ 0 < G z - G y ∧
      (F z - F y)/(G z - G y) ≤ (F y - F x)/(G y - G x) := by
  have hstep (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
      ∃ c ∈ Ioo a b, c ∈ Ioo (0 : ℝ) 1 ∧ 0 < G b-G a ∧
        (F b-F a)/(G b-G a)=F' c/G' c := by
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨ha.trans hx.1,hx.2.trans hb⟩
    have hsub' : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
    obtain ⟨p, hp, hp'⟩ := exists_hasDerivAt_eq_slope G G' hab
      (hGc.mono hsub) (fun x hx => hG x (hsub' hx))
    have hGba : 0 < G b-G a := (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp
      (hp' ▸ hGp p (hsub' hp))
    obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hab
      (hFc.mono hsub) (fun x hx => hF x (hsub' hx)) G G'
      (hGc.mono hsub) (fun x hx => hG x (hsub' hx))
    refine ⟨c,hc,hsub' hc,hGba,(div_eq_div_iff hGba.ne' (hGp c (hsub' hc)).ne').2 ?_⟩
    linarith only [he, show F' c * (G b-G a) = (G b-G a)*F' c by ring]
  obtain ⟨a,ha,haD,haPos,haEq⟩ := hstep x y hx hxy (hyz.le.trans hz)
  obtain ⟨b,hb,hbD,hbPos,hbEq⟩ := hstep y z (hx.trans hxy.le) hyz hz
  exact ⟨haPos,hbPos,by rw [haEq,hbEq]; exact hA haD hbD (ha.2.le.trans hb.1.le)⟩

private theorem zero_ratio_anti (F G F' G' : ℝ → ℝ)
    (hFc : ContinuousOn F (Icc 0 1)) (hGc : ContinuousOn G (Icc 0 1))
    (hF : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hG : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' x) x)
    (hGp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < G' x)
    (hA : AntitoneOn (fun x => F' x / G' x) (Ioo 0 1))
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    AntitoneOn (fun x => F x / G x) (Ioo 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with he | hlt
  · rw [he]
  obtain ⟨hGx,hGyx,h⟩ := secant_ratio_anti F G F' G' hFc hGc hF hG hGp hA
    (x := 0) le_rfl hx.1 hlt hy.2.le
  rw [hF0,hG0,sub_zero,sub_zero] at h
  rw [hG0,sub_zero] at hGx
  have hGy : 0 < G y := by linarith
  change F y / G y ≤ F x / G x
  apply (div_le_div_iff₀ hGy hGx).2
  have h' := (div_le_div_iff₀ hGyx hGx).1 h
  linarith

private theorem sine_cross_nonneg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (t : ℝ) (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    0 ≤ r * Real.cos (r * t) * Real.sin t - Real.cos t * Real.sin (r * t) := by
  let W := fun s : ℝ => r * Real.cos (r * s) * Real.sin s - Real.cos s * Real.sin (r * s)
  have hW (s : ℝ) : HasDerivAt W ((1 - r ^ 2) * Real.sin (r * s) * Real.sin s) s := by
    have hc := (Real.hasDerivAt_cos (r * s)).comp s ((hasDerivAt_id s).const_mul r)
    have hs := (Real.hasDerivAt_sin (r * s)).comp s ((hasDerivAt_id s).const_mul r)
    have h := ((hc.const_mul r).mul (Real.hasDerivAt_sin s)).sub
      ((Real.hasDerivAt_cos s).mul hs)
    convert h using 1
    · rfl
    · simp only [Function.comp_apply, mul_one]
      ring
  have hmono : MonotoneOn W (Icc 0 Real.pi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro s _
      exact (hW s).continuousAt.continuousWithinAt
    · exact fun s _ => (hW s).hasDerivWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have h0 : 0 ≤ s := hs'.1
      have hpi : s ≤ Real.pi := hs'.2
      have hmul0 : 0 ≤ r * s := mul_nonneg hr0 h0
      have hmulpi : r * s ≤ Real.pi := by
        have h := mul_le_of_le_one_left h0 hr1
        linarith [Real.pi_pos]
      have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
      exact mul_nonneg (mul_nonneg hr2
        (Real.sin_nonneg_of_nonneg_of_le_pi hmul0 hmulpi))
        (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)
  have h := hmono (show (0 : ℝ) ∈ Icc 0 Real.pi by
    exact ⟨le_rfl, by positivity⟩) (show t ∈ Icc 0 Real.pi from ⟨ht0, htpi⟩) ht0
  simpa [W] using h

private theorem sine_ratio_monotone (r x y : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y < Real.pi) :
    Real.sin (r * x) / Real.sin x ≤ Real.sin (r * y) / Real.sin y := by
  let f := fun t : ℝ => Real.sin (r * t) / Real.sin t
  have hsin (t : ℝ) (ht : t ∈ Icc x y) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (hx.trans_le ht.1) (ht.2.trans_lt hy)
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt f
        ((r * Real.cos (r * t) * Real.sin t - Real.cos t * Real.sin (r * t)) / Real.sin t ^ 2) t := by
    have h := ((Real.hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id t).const_mul r)).div
      (Real.hasDerivAt_sin t) (hsin t ht).ne'
    convert h using 1
    · rfl
    · simp only [Function.comp_apply, mul_one]
      ring
  have hmono : MonotoneOn f (Icc x y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact div_nonneg (sine_cross_nonneg r hr0 hr1 t
        (hx.le.trans ht'.1) (ht'.2.trans hy.le)) (sq_nonneg _)
  exact hmono ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
private noncomputable def wronskian (a b x : ℝ) : ℝ :=
  a * Real.cos (a*x) * Real.sin (b*x) - b * Real.cos (b*x) * Real.sin (a*x)

private noncomputable def wronskianDerivative (a b x : ℝ) : ℝ :=
  (b^2-a^2) * Real.sin (a*x) * Real.sin (b*x)

private theorem hasDerivAt_wronskian (a b x : ℝ) :
    HasDerivAt (wronskian a b) (wronskianDerivative a b x) x := by
  have ha := (hasDerivAt_id x).const_mul a
  have hb := (hasDerivAt_id x).const_mul b
  have h := ((ha.cos.const_mul a).mul hb.sin).sub ((hb.cos.const_mul b).mul ha.sin)
  convert h using 1
  · rfl
  · dsimp only [wronskianDerivative, id_eq]
    ring

private theorem sine_positive {a x : ℝ} (ha : 0 < a) (hπ : a < Real.pi)
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (a*x) := by
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hx.1)
  exact (mul_lt_of_lt_one_right ha hx.2).trans hπ

private theorem wronskian_derivative_pos {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < Real.pi) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < wronskianDerivative a b x := by
  have h := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by norm_num : 2 ≠ 0))
  exact mul_pos (mul_pos h (sine_positive ha (hab.trans hb) hx))
    (sine_positive (ha.trans hab) hb hx)

private theorem wronskian_ratio_anti {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hc : c < Real.pi) :
    AntitoneOn (fun x => wronskian a c x / wronskian a b x) (Ioo 0 1) := by
  have hbb : 0 < b := ha.trans hab
  have hcc : 0 < c := hbb.trans hbc
  have hb : b < Real.pi := hbc.trans hc
  refine zero_ratio_anti (wronskian a c) (wronskian a b)
    (wronskianDerivative a c) (wronskianDerivative a b)
    (fun x _ => (hasDerivAt_wronskian a c x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_wronskian a b x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_wronskian a c x) (fun x _ => hasDerivAt_wronskian a b x)
    (fun x hx => wronskian_derivative_pos ha hab hb hx) ?_ ?_ ?_
  · intro x hx y hy hxy
    have hΔb : 0 < b^2-a^2 :=
      sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by norm_num : 2 ≠ 0))
    have hΔc : 0 < c^2-a^2 :=
      sub_pos.mpr (pow_lt_pow_left₀ (hab.trans hbc) ha.le (by norm_num : 2 ≠ 0))
    have hcScale (z : ℝ) : b/c*(c*z)=b*z := by
      rw [← mul_assoc, div_mul_cancel₀ _ hcc.ne']
    have hinc := sine_ratio_monotone (b/c) (c*x) (c*y)
      (div_nonneg hbb.le hcc.le) ((div_le_one hcc).mpr hbc.le)
      (mul_pos hcc hx.1) (mul_le_mul_of_nonneg_left hxy hcc.le)
      ((mul_lt_of_lt_one_right hcc hy.2).trans hc)
    rw [hcScale, hcScale] at hinc
    have hanti : Real.sin (c*y)/Real.sin (b*y) ≤ Real.sin (c*x)/Real.sin (b*x) := by
      have hcross := (div_le_div_iff₀ (sine_positive hcc hc hx)
        (sine_positive hcc hc hy)).1 hinc
      exact (div_le_div_iff₀ (sine_positive hbb hb hy)
        (sine_positive hbb hb hx)).2 (by simpa only [mul_comm] using hcross)
    have hrepr (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
        wronskianDerivative a c z / wronskianDerivative a b z =
          ((c^2-a^2)/(b^2-a^2)) * (Real.sin (c*z)/Real.sin (b*z)) := by
      dsimp only [wronskianDerivative]
      field_simp [(sine_positive ha (hab.trans hb) hz).ne',
        (sine_positive hbb hb hz).ne', hΔb.ne']
    change wronskianDerivative a c y / wronskianDerivative a b y ≤
      wronskianDerivative a c x / wronskianDerivative a b x
    rw [hrepr y hy,hrepr x hx]
    exact mul_le_mul_of_nonneg_left hanti (div_nonneg hΔc.le hΔb.le)
  · simp [wronskian]
  · simp [wronskian]

private theorem wronskian_positive {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < Real.pi) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < wronskian a b x := by
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope
    (wronskian a b) (wronskianDerivative a b) hx.1
    (fun x _ => (hasDerivAt_wronskian a b x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_wronskian a b x)
  have h0 : wronskian a b 0 = 0 := by simp [wronskian]
  rw [h0, sub_zero, sub_zero] at hz'
  exact (div_pos_iff_of_pos_right hx.1).1
    (hz' ▸ wronskian_derivative_pos ha hab hb ⟨hz.1,hz.2.trans hx.2⟩)

private noncomputable def sineQuotient (a b x : ℝ) : ℝ :=
  (b / a) * Real.sinc (b*x) / Real.sinc (a*x)

private theorem sineQuotient_eq {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    sineQuotient a b x = Real.sin (b*x) / Real.sin (a*x) := by
  dsimp only [sineQuotient]
  rw [Real.sinc_of_ne_zero (mul_pos ha hx).ne', Real.sinc_of_ne_zero (mul_pos hb hx).ne']
  by_cases h : Real.sin (a*x) = 0
  · simp [h]
  · field_simp [ha.ne', hb.ne', hx.ne', h]

private theorem sineQuotient_continuousOn {a b : ℝ} (ha : 0 < a) (hπ : a < Real.pi) :
    ContinuousOn (sineQuotient a b) (Icc 0 1) := by
  have ha1 : Continuous (fun x : ℝ => Real.sinc (a*x)) :=
    Real.continuous_sinc.comp (continuous_const.mul continuous_id)
  have hb1 : Continuous (fun x : ℝ => Real.sinc (b*x)) :=
    Real.continuous_sinc.comp (continuous_const.mul continuous_id)
  apply (continuous_const.mul hb1).continuousOn.div ha1.continuousOn
  intro x hx
  have hp : 0 ≤ a*x := mul_nonneg ha.le hx.1
  have hlt : a*x < Real.pi := (mul_le_of_le_one_right ha.le hx.2).trans_lt hπ
  exact (Real.sinc_pos (by rwa [abs_of_nonneg hp])).ne'

private theorem hasDerivAt_neg_sineQuotient {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hπ : a < Real.pi) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => -(sineQuotient a b y))
      (wronskian a b x / Real.sin (a*x)^2) x := by
  have hsin := sine_positive ha hπ hx
  have hquot := (((hasDerivAt_id x).const_mul b).sin.div
    ((hasDerivAt_id x).const_mul a).sin hsin.ne').neg
  have hderiv : HasDerivAt (fun y => -(Real.sin (b*y)/Real.sin (a*y)))
      (wronskian a b x / Real.sin (a*x)^2) x := by
    convert hquot using 1
    · rfl
    · dsimp only [wronskian,id_eq]
      ring
  have hEq : (fun y => -(sineQuotient a b y)) =ᶠ[𝓝 x]
      fun y => -(Real.sin (b*y)/Real.sin (a*y)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [sineQuotient_eq ha hb hy.1]
  exact hEq.hasDerivAt_iff.mpr hderiv

/-- On the positive unit interval, an affine combination of two sine
ratios has its upper bound at the limit at zero or at the value at one. -/
theorem spectral_sine_ratio_endpoint (a b c k x : ℝ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < Real.pi)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    let denominator := fun y : ℝ => Real.sin (a * y)
    Real.sin (c*x)/denominator x - k*(Real.sin (b*x)/denominator x) ≤
      max (c/a-k*(b/a)) (Real.sin c/denominator 1-k*(Real.sin b/denominator 1)) := by
  simp only [mul_one]
  have hb : 0 < b := ha.trans hab
  have hc0 : 0 < c := hb.trans hbc
  have haπ : a < Real.pi := hab.trans (hbc.trans hc)
  have hbπ : b < Real.pi := hbc.trans hc
  rcases hx1.eq_or_lt with he | hlt
  · subst x
    simp only [mul_one]
    exact le_max_right _ _
  let Jb := sineQuotient a b
  let Jc := sineQuotient a c
  let F := fun x => -Jc x
  let G := fun x => -Jb x
  let F' := fun x => wronskian a c x / Real.sin (a*x)^2
  let G' := fun x => wronskian a b x / Real.sin (a*x)^2
  have hFc : ContinuousOn F (Icc 0 1) := (sineQuotient_continuousOn ha haπ).neg
  have hGc : ContinuousOn G (Icc 0 1) := (sineQuotient_continuousOn ha haπ).neg
  have hF (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (F' y) y :=
    hasDerivAt_neg_sineQuotient ha hc0 haπ hy
  have hG (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (G' y) y :=
    hasDerivAt_neg_sineQuotient ha hb haπ hy
  have hGp (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < G' y :=
    div_pos (wronskian_positive ha hab hbπ hy) (sq_pos_of_pos (sine_positive ha haπ hy))
  have hA : AntitoneOn (fun y => F' y / G' y) (Ioo 0 1) := by
    have hratio (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
        F' y / G' y = wronskian a c y / wronskian a b y := by
      dsimp only [F',G']
      field_simp [(sine_positive ha haπ hy).ne', (wronskian_positive ha hab hbπ hy).ne']
    intro y hy z hz hyz
    simp only [hratio y hy, hratio z hz]
    exact wronskian_ratio_anti ha hab hbc hc hy hz hyz
  obtain ⟨hleft,hright,horder⟩ := secant_ratio_anti F G F' G' hFc hGc hF hG hGp hA
    (x := 0) (y := x) (z := 1) le_rfl hx hlt le_rfl
  have hmax : Jc x - k*Jb x ≤ max (Jc 0-k*Jb 0) (Jc 1-k*Jb 1) := by
    by_contra! hgt
    have hleftGt := (le_max_left (Jc 0-k*Jb 0) (Jc 1-k*Jb 1)).trans_lt hgt
    have hrightGt := (le_max_right (Jc 0-k*Jb 0) (Jc 1-k*Jb 1)).trans_lt hgt
    have hl : (F x - F 0)/(G x - G 0) < k := (div_lt_iff₀ hleft).2 (by
      dsimp only [F,G]
      linarith)
    have hr : k < (F 1 - F x)/(G 1 - G x) := (lt_div_iff₀ hright).2 (by
      dsimp only [F,G]
      linarith)
    exact (not_lt_of_ge horder) (hl.trans hr)
  have hb0 : Jb 0 = b/a := by simp [Jb,sineQuotient]
  have hc0' : Jc 0 = c/a := by simp [Jc,sineQuotient]
  have hb1 : Jb 1 = Real.sin b/Real.sin a := by
    simpa only [mul_one] using sineQuotient_eq ha hb (show 0 < (1 : ℝ) from zero_lt_one)
  have hc1 : Jc 1 = Real.sin c/Real.sin a := by
    simpa only [mul_one] using sineQuotient_eq ha hc0 (show 0 < (1 : ℝ) from zero_lt_one)
  have hbx : Jb x = Real.sin (b*x)/Real.sin (a*x) := sineQuotient_eq ha hb hx
  have hcx : Jc x = Real.sin (c*x)/Real.sin (a*x) := sineQuotient_eq ha hc0 hx
  rw [hb0,hc0',hb1,hc1,hbx,hcx] at hmax
  exact hmax

end SpectralSineRatioEndpoint
