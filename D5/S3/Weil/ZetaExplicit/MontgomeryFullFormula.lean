/- GID: D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaExplicit/MontgomeryFullFormula
   mirror-E: none(waiver:analytic-explicit-formula)
   anchors: []
   utility: none
   digest: The full Montgomery Cauchy zero sum has an exact Weil formula for the shifted exponential test. -/

import D5.S3.Weil.ZetaExplicit.Main
import D5.S3.Zeros.GRH
import Mathlib.Analysis.Normed.Group.Tannery
import D5.S3.Weil.ZetaCore.ExplicitFormula
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! The Weil explicit formula on a translated and modulated two-sided exponential. -/

set_option autoImplicit false

namespace D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula

open scoped Convolution Topology

open Set MeasureTheory Complex
noncomputable section

private def laplace (v : ℝ) : ℝ := Real.exp (-|v|)

private def compactLaplace (R v : ℝ) : ℝ :=
  laplace v - (laplace (v - R) + laplace (v + R)) / (Real.exp R + Real.exp (-R))

private theorem laplace_even (v : ℝ) : laplace (-v) = laplace v := by
  simp [laplace]

private theorem compactLaplace_even (R v : ℝ) : compactLaplace R (-v) = compactLaplace R v := by
  unfold compactLaplace
  rw [show -v - R = -(v + R) by ring, show -v + R = -(v - R) by ring]
  rw [laplace_even, laplace_even, laplace_even, add_comm (laplace (v + R))]

private theorem compactLaplace_zero_of_le {R v : ℝ} (hR : 0 ≤ R) (hv : R ≤ v) :
    compactLaplace R v = 0 := by
  have hD : 0 < Real.exp R + Real.exp (-R) := by positivity
  simp only [compactLaplace, laplace, abs_of_nonneg (hR.trans hv), abs_of_nonneg (sub_nonneg.mpr hv),
    abs_of_nonneg (add_nonneg (hR.trans hv) hR)]
  rw [show -(v - R) = -v + R by ring, show -(v + R) = -v + -R by ring]
  rw [Real.exp_add, Real.exp_add, ← mul_add, mul_div_cancel_right₀ _ hD.ne', sub_self]

private theorem compactLaplace_domination {R : ℝ} (hR : 0 ≤ R) (v : ℝ) :
    0 ≤ compactLaplace R v ∧ compactLaplace R v ≤ laplace v := by
  have hD : 0 < Real.exp R + Real.exp (-R) := by positivity
  have hupper : compactLaplace R v ≤ laplace v := by
    unfold compactLaplace
    exact sub_le_self _ (div_nonneg (by unfold laplace; positivity) hD.le)
  refine ⟨?_, hupper⟩
  have hpos (w : ℝ) (hw : 0 ≤ w) : 0 ≤ compactLaplace R w := by
    by_cases h : R ≤ w
    · simp [compactLaplace_zero_of_le hR h]
    · have hwR : w ≤ R := le_of_not_ge h
      simp only [compactLaplace, laplace, sub_nonneg, abs_of_nonneg hw,
        abs_of_nonpos (sub_nonpos.mpr hwR), abs_of_nonneg (add_nonneg hw hR)]
      rw [div_le_iff₀ hD, show -(w + R) = -w + -R by ring, Real.exp_add, mul_add]
      apply add_le_add_left
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  by_cases hv : 0 ≤ v
  · exact hpos v hv
  · rw [← compactLaplace_even]
    exact hpos (-v) (by linarith)

private theorem compactLaplace_hasCompactSupport {R : ℝ} (hR : 0 ≤ R) :
    HasCompactSupport (compactLaplace R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro v hv
  simp only [Function.mem_support, mem_Icc] at hv ⊢
  constructor
  · by_contra! hn
    apply hv
    rw [← compactLaplace_even]
    exact compactLaplace_zero_of_le hR (by linarith)
  · by_contra! hn
    exact hv (compactLaplace_zero_of_le hR hn.le)

open Filter ContinuousLinearMap

private theorem laplace_continuous : Continuous laplace := by
  unfold laplace
  fun_prop

private theorem compactLaplace_continuous (R : ℝ) : Continuous (compactLaplace R) := by
  unfold compactLaplace
  exact laplace_continuous.sub
    (((laplace_continuous.comp (continuous_id.sub continuous_const)).add
      (laplace_continuous.comp (continuous_id.add continuous_const))).div_const _)

private def approxBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (2 * ((n : ℝ) + 1))⁻¹
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

private def approxLaplace (n : ℕ) : ℝ → ℝ :=
  (approxBump n).normed volume ⋆[lsmul ℝ ℝ, volume] compactLaplace n

private theorem approxLaplace_hasCompactSupport (n : ℕ) :
    HasCompactSupport (approxLaplace n) :=
  (approxBump n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ)
    (compactLaplace_hasCompactSupport (Nat.cast_nonneg _))

private theorem approxLaplace_contDiff (n : ℕ) :
    ContDiff ℝ 2 (approxLaplace n) :=
  (approxBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (approxBump n).contDiff_normed
    ((compactLaplace_continuous n).locallyIntegrable)

private theorem laplace_le_one (v : ℝ) : laplace v ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

private theorem approxLaplace_le (n : ℕ) (v : ℝ) :
    0 ≤ approxLaplace n v ∧ approxLaplace n v ≤ Real.exp 1 * laplace v := by
  change (0 ≤ ∫ u : ℝ, (approxBump n).normed volume u * compactLaplace n (v-u)) ∧ _
  have hbound (u : ℝ) :
      (approxBump n).normed volume u * compactLaplace n (v-u) ≤
        (approxBump n).normed volume u * (Real.exp 1 * laplace v) := by
    by_cases hu : u ∈ Function.support ((approxBump n).normed volume)
    · rw [(approxBump n).support_normed_eq] at hu
      have hu' : |u| < (approxBump n).rOut := by simpa [Real.dist_eq] using hu
      have hn : (approxBump n).rOut ≤ 1 := inv_le_one_of_one_le₀ (by change 1 ≤ (n : ℝ) + 1; linarith [Nat.cast_nonneg (α := ℝ) n])
      apply mul_le_mul_of_nonneg_left _ ((approxBump n).nonneg_normed u)
      refine (compactLaplace_domination (Nat.cast_nonneg _) _).2.trans ?_
      unfold laplace
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha := abs_sub_abs_le_abs_sub v (v - u)
      rw [show v - (v - u) = u by ring] at ha
      linarith
    · rw [Function.notMem_support.mp hu, zero_mul, zero_mul]
  have hg (u : ℝ) : 0 ≤ (approxBump n).normed volume u * compactLaplace n (v-u) :=
    mul_nonneg ((approxBump n).nonneg_normed u)
      (compactLaplace_domination (Nat.cast_nonneg _) _).1
  refine ⟨integral_nonneg hg, ?_⟩
  have hupperInt := ((approxBump n).integrable_normed (μ := volume)).mul_const (Real.exp 1 * laplace v)
  have hInt : Integrable (fun u : ℝ => (approxBump n).normed volume u * compactLaplace n (v-u)) := by
    refine hupperInt.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((approxBump n).continuous_normed.mul
        ((compactLaplace_continuous n).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hg u)]
      exact hbound u
  calc
    _ ≤ ∫ u : ℝ, (approxBump n).normed volume u * (Real.exp 1 * laplace v) :=
      integral_mono hInt hupperInt hbound
    _ = _ := by rw [integral_mul_const, (approxBump n).integral_normed, one_mul]

private theorem approxLaplace_tendsto (v : ℝ) :
    Tendsto (fun n : ℕ => approxLaplace n v) atTop (𝓝 (laplace v)) := by
  have hRadius : Tendsto (fun n => (approxBump n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
    exact (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hExp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hzero : Tendsto (fun p : ℕ × ℝ =>
      (laplace (p.2 - (p.1 : ℝ)) + laplace (p.2 + (p.1 : ℝ))) /
        (Real.exp (p.1 : ℝ) + Real.exp (-(p.1 : ℝ)))) (atTop ×ˢ 𝓝 v) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun p : ℕ × ℝ => 2 * Real.exp (-(p.1 : ℝ))) _ (𝓝 0) by
        simpa only [Function.comp_apply, mul_zero] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul (hExp.comp tendsto_fst))
    · intro p
      unfold laplace
      positivity
    · intro p
      rw [div_le_iff₀ (by positivity)]
      have he := Real.exp_add (-(p.1 : ℝ)) (p.1 : ℝ)
      rw [neg_add_cancel, Real.exp_zero] at he
      have hh : 0 ≤ 2 * Real.exp (-(p.1 : ℝ)) * Real.exp (-(p.1 : ℝ)) := by positivity
      nlinarith [laplace_le_one (p.2 - p.1), laplace_le_one (p.2 + p.1)]
  have hApp : Tendsto (Function.uncurry (fun n : ℕ => compactLaplace n)) (atTop ×ˢ 𝓝 v)
      (𝓝 (laplace v)) := by
    have hL : Tendsto (fun p : ℕ × ℝ => laplace p.2) (atTop ×ˢ 𝓝 v) (𝓝 (laplace v)) :=
      (laplace_continuous.tendsto v).comp tendsto_snd
    convert hL.sub hzero using 1 <;> first | rfl | rw [sub_zero]
  exact ContDiffBump.convolution_tendsto_right hRadius
    (Eventually.of_forall (fun n => (compactLaplace_continuous n).aestronglyMeasurable)) hApp
    tendsto_const_nhds

private theorem abs_exp_transform (r : ℝ) :
    (∫ u : ℝ, (Real.exp (-|u|) : ℂ) * Complex.exp (I * (r : ℂ) * u)) =
      2 / (1 + (r : ℂ) ^ 2) := by
  have h := Measure.integral_comp_mul_left
    (fun u : ℝ => (Real.exp (-|u| / 2) : ℂ) *
      Complex.exp (-I * (((-r / 2 : ℝ) : ℂ)) * u)) (2 : ℝ)
  have he (u : ℝ) :
      (Real.exp (-|(2 : ℝ) * u| / 2) : ℂ) *
        Complex.exp (-I * ((-r / 2 : ℝ) : ℂ) * ((2 * u : ℝ) : ℂ)) =
      (Real.exp (-|u|) : ℂ) * Complex.exp (I * (r : ℂ) * u) := by
    have hp : -|(2 : ℝ) * u| / 2 = -|u| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hp]
    congr 1
    push_cast
    ring
  simp_rw [he] at h
  rw [h, Zeta23.EF.integral_exp_neg_abs_half]
  norm_num [RCLike.real_smul_eq_coe_mul]
  have hd : (1 + (r : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show (1 + r ^ 2 : ℝ) ≠ 0 by positivity)
  have hfour : (4 + (r : ℂ) ^ 2 * 4) ≠ 0 := by
    rw [show (4 + (r : ℂ) ^ 2 * 4) = 4 * (1 + (r : ℂ) ^ 2) by ring]
    exact mul_ne_zero (by norm_num) hd
  field_simp [hd]
  ring_nf
  calc
    _ = (4 + (r : ℂ) ^ 2 * 4) * (4 + (r : ℂ) ^ 2 * 4)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ hfour

private theorem laplace_integrable : Integrable (fun v : ℝ => (laplace v : ℂ)) := by
  have h := Zeta23.EF.integrable_exp_neg_abs_half.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
  have he : (fun v : ℝ => (Real.exp (-|2 * v| / 2) : ℂ)) = fun v => (laplace v : ℂ) := by
    funext v
    unfold laplace
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    ring
  rwa [he] at h

private theorem laplace_wave_integrable (w R : ℝ) :
    Integrable (fun v : ℝ => (laplace (v - R) : ℂ) * Complex.exp (I * (w : ℂ) * v)) := by
  apply (laplace_integrable.comp_sub_right R).mul_bdd (c := 1) (by fun_prop)
  exact Filter.Eventually.of_forall (fun v => by simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im])

private theorem laplace_translate_transform (R w : ℝ) :
    (∫ v : ℝ, (laplace (v - R) : ℂ) * Complex.exp (I * (w : ℂ) * v)) =
      Complex.exp (I * (w : ℂ) * R) * (2 / (1 + (w : ℂ)^2)) := by
  rw [← integral_add_right_eq_self (fun v : ℝ =>
    (laplace (v - R) : ℂ) * Complex.exp (I * (w : ℂ) * v)) R]
  have he (v : ℝ) :
      (laplace ((v + R) - R) : ℂ) * Complex.exp (I * (w : ℂ) * ((v + R : ℝ) : ℂ)) =
      Complex.exp (I * (w : ℂ) * R) *
        ((laplace v : ℂ) * Complex.exp (I * (w : ℂ) * v)) := by
    rw [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  simp_rw [he]
  rw [Zeta23.EF.cintegral_const_mul]
  unfold laplace
  rw [abs_exp_transform]

private theorem compactLaplace_transform (R w : ℝ) :
    Zeta23.paperFT (fun v => (compactLaplace R v : ℂ)) (w : ℂ) =
      (1 - (2 * Real.cos (R * w) : ℝ) / ((Real.exp R + Real.exp (-R) : ℝ) : ℂ)) *
        (2 / (1 + (w : ℂ)^2)) := by
  have hD : (Real.exp R + Real.exp (-R) : ℝ) ≠ 0 := by positivity
  have hc : ((Real.exp R + Real.exp (-R) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
  have hi0 := laplace_wave_integrable w 0
  simp only [sub_zero] at hi0
  have hi1 := laplace_wave_integrable w R
  have hi2 := laplace_wave_integrable w (-R)
  have hi12 : Integrable (fun v : ℝ =>
      (laplace (v - R) : ℂ) * Complex.exp (I * (w : ℂ) * v) +
      (laplace (v - -R) : ℂ) * Complex.exp (I * (w : ℂ) * v)) := hi1.add hi2
  have hiR := hi12.mul_const (((Real.exp R + Real.exp (-R) : ℝ) : ℂ)⁻¹)
  have he (v : ℝ) :
      (compactLaplace R v : ℂ) * Complex.exp (I * (w : ℂ) * v) =
      (laplace v : ℂ) * Complex.exp (I * (w : ℂ) * v) -
        ((((laplace (v - R) : ℂ) * Complex.exp (I * (w : ℂ) * v)) +
          ((laplace (v - (-R)) : ℂ) * Complex.exp (I * (w : ℂ) * v))) *
          (((Real.exp R + Real.exp (-R) : ℝ) : ℂ)⁻¹)) := by
    unfold compactLaplace
    push_cast
    rw [sub_neg_eq_add, div_eq_mul_inv]
    ring
  unfold Zeta23.paperFT
  simp_rw [he]
  calc
    _ = (∫ v : ℝ, (laplace v : ℂ) * Complex.exp (I * (w : ℂ) * v)) -
        ((∫ v : ℝ, (laplace (v - R) : ℂ) * Complex.exp (I * (w : ℂ) * v)) +
          (∫ v : ℝ, (laplace (v - -R) : ℂ) * Complex.exp (I * (w : ℂ) * v))) *
            (((Real.exp R + Real.exp (-R) : ℝ) : ℂ)⁻¹) := by
      rw [← integral_add hi1 hi2, ← integral_mul_const]
      exact integral_sub hi0 hiR
    _ = _ := by
      rw [show (∫ v : ℝ, (laplace v : ℂ) * Complex.exp (I * (w : ℂ) * v)) =
        2 / (1 + (w : ℂ)^2) from abs_exp_transform w]
      rw [laplace_translate_transform, laplace_translate_transform, ← add_mul]
      have hcos : Complex.exp (I * (w : ℂ) * R) + Complex.exp (I * (w : ℂ) * (-R : ℝ)) =
            (2 * Real.cos (R*w) : ℝ) := by
        push_cast
        rw [Complex.cos]
        have h1 : I * (w : ℂ) * (R : ℂ) = (R : ℂ) * w * I := by ring
        have h2 : I * (w : ℂ) * -(R : ℂ) = -(R * (w : ℂ) * I) := by ring
        rw [h1, h2]
        ring
      rw [hcos]
      ring

private theorem compactLaplace_transform_bound (R w : ℝ) :
    ‖Zeta23.paperFT (fun v => (compactLaplace R v : ℂ)) (w : ℂ)‖ ≤ 4 / (1 + w^2) := by
  let D := Real.exp R + Real.exp (-R)
  have hD : 2 ≤ D := by
    have hX : 0 < Real.exp R := Real.exp_pos _
    change 2 ≤ Real.exp R + Real.exp (-R)
    have h : 2 - Real.exp R ≤ 1 / Real.exp R :=
      (le_div_iff₀ hX).mpr (by nlinarith [sq_nonneg (Real.exp R - 1)])
    rw [Real.exp_neg, inv_eq_one_div]
    linarith
  have hdpos : 0 < D := by linarith
  have hcos : |2 * Real.cos (R * w)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.abs_cos_le_one (R * w)]
  have hm : ‖(1 : ℂ) - ((2 * Real.cos (R * w) : ℝ) : ℂ) / (D : ℂ)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖((2 * Real.cos (R * w) : ℝ) : ℂ) / (D : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hdpos]
        linarith [(div_le_one hdpos).mpr (hcos.trans hD)]
  rw [compactLaplace_transform, norm_mul]
  change ‖(1 : ℂ) - ((2 * Real.cos (R * w) : ℝ) : ℂ) / (D : ℂ)‖ *
    ‖(2 : ℂ) / (1 + (w : ℂ)^2)‖ ≤ _
  have hpos : 0 < 1 + w^2 := by positivity
  have hn : ‖(2 : ℂ) / (1 + (w : ℂ)^2)‖ = 2 / (1 + w^2) := by
    rw [show (1 + (w : ℂ)^2) = ((1 + w^2 : ℝ) : ℂ) by norm_cast,
      norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  rw [hn]
  calc
    _ ≤ 2 * (2 / (1 + w^2)) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 4 / (1 + w^2) := by ring

open scoped FourierTransform

private theorem approxLaplace_fourier_bound (n : ℕ) (w : ℝ) :
    ‖Zeta23.paperFT (fun v => (approxLaplace n v : ℂ)) (w : ℂ)‖ ≤ 4 / (1 + w ^ 2) := by
  let φ : ℝ → ℝ := (approxBump n).normed volume
  let g : ℝ → ℝ := compactLaplace n
  have hφ : Integrable φ := (approxBump n).integrable_normed
  have hg : Integrable g :=
    (compactLaplace_continuous _).integrable_of_hasCompactSupport
      (compactLaplace_hasCompactSupport (Nat.cast_nonneg _))
  have hconvol :
      (fun v : ℝ => (approxLaplace n v : ℂ)) =
        ((fun u : ℝ => (φ u : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          (fun u : ℝ => (g u : ℂ))) := by
    funext v
    change (↑(∫ u : ℝ, φ u * g (v-u)) : ℂ) =
      ∫ u : ℝ, (φ u : ℂ) * (g (v-u) : ℂ)
    simp only [← Complex.ofReal_mul]
    exact (integral_ofReal).symm
  have hφnorm : ‖Zeta23.paperFT (fun v => (φ v : ℂ)) (w : ℂ)‖ ≤ 1 := by
    unfold Zeta23.paperFT
    rw [← (approxBump n).integral_normed (μ := volume)]
    refine norm_integral_le_of_norm_le hφ (Filter.Eventually.of_forall fun v => ?_)
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im, I_re, I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    change |φ v| ≤ φ v
    rw [abs_of_nonneg ((approxBump n).nonneg_normed v)]
  have hFourier := Real.fourier_mul_convolution_eq (R := ℂ) hφ.ofReal hg.ofReal (-w / (2 * Real.pi))
  have hProduct : Zeta23.paperFT (fun v => (approxLaplace n v : ℂ)) (w : ℂ) =
      Zeta23.paperFT (fun v => (φ v : ℂ)) (w : ℂ) *
        Zeta23.paperFT (fun v => (g v : ℂ)) (w : ℂ) := by
    simp only [hconvol, Zeta23.EF.paperFT_ofReal_eq_fourier]
    exact hFourier
  rw [hProduct, norm_mul]
  exact (mul_le_mul_of_nonneg_right hφnorm (norm_nonneg _)).trans
    (by simpa only [one_mul] using compactLaplace_transform_bound (n : ℝ) w)

private def shiftedTest (a : ℝ → ℝ) (L t u : ℝ) : ℂ :=
  (a (u-L) : ℂ) * Complex.exp (-I * (t : ℂ) * u)

private theorem shiftedTest_hasCompactSupport {a : ℝ → ℝ} (ha : HasCompactSupport a) (L t : ℝ) :
    HasCompactSupport (shiftedTest a L t) := by
  have hsub : Function.support (shiftedTest a L t) ⊆ Function.support (fun u => a (u-L)) := by
    intro u hu
    simpa [Function.mem_support, shiftedTest, mul_ne_zero_iff, Complex.exp_ne_zero] using hu
  have hs : HasCompactSupport (fun u : ℝ => a (u-L)) := by
    rw [show (fun u : ℝ => a (u-L)) = a ∘ Homeomorph.addRight (-L) by
      funext u
      change a (u-L) = a (u + -L)
      rw [sub_eq_add_neg]]
    exact ha.comp_homeomorph (Homeomorph.addRight (-L))
  exact hs.mono hsub

private theorem shiftedTest_contDiff {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (L t : ℝ) :
    ContDiff ℝ 2 (shiftedTest a L t) := by
  change ContDiff ℝ 2 (fun u : ℝ => Complex.ofRealCLM (a (u-L)) *
    Complex.exp (-I * (t : ℂ) * Complex.ofRealCLM u))
  fun_prop

private theorem shiftedTest_norm {a : ℝ → ℝ} (L t u : ℝ) :
    ‖shiftedTest a L t u‖ = |a (u-L)| := by
  simp [shiftedTest, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Real.norm_eq_abs]

private theorem shiftedTest_transform {a : ℝ → ℝ} (L t r : ℝ) :
    Zeta23.paperFT (shiftedTest a L t) (r : ℂ) =
      Complex.exp (I * ((r - t : ℝ) : ℂ) * L) *
        Zeta23.paperFT (fun u => (a u : ℂ)) ((r - t : ℝ) : ℂ) := by
  unfold Zeta23.paperFT
  rw [← integral_add_right_eq_self
    (fun u : ℝ => shiftedTest a L t u * Complex.exp (I * (r : ℂ) * u)) L]
  have he (v : ℝ) :
      shiftedTest a L t (v+L) * Complex.exp (I * (r : ℂ) * ((v + L : ℝ) : ℂ)) =
      Complex.exp (I * ((r - t : ℝ) : ℂ) * L) *
        ((a v : ℂ) * Complex.exp (I * ((r - t : ℝ) : ℂ) * v)) := by
    simp only [shiftedTest, add_sub_cancel_right]
    rw [mul_assoc, ← Complex.exp_add]
    rw [show -I * (t : ℂ) * ((v + L : ℝ) : ℂ) + I * (r : ℂ) * ((v + L : ℝ) : ℂ) =
        I * ((r - t : ℝ) : ℂ) * L + I * ((r - t : ℝ) : ℂ) * v by push_cast; ring,
      Complex.exp_add]
    ring
  simp_rw [he]
  rw [Zeta23.EF.cintegral_const_mul]

private theorem shiftedTest_transform_tendsto (L t : ℝ) (z : ℂ) (hz : |z.im| ≤ 1 / 2) :
    Tendsto (fun n : ℕ => Zeta23.paperFT (shiftedTest (approxLaplace n) L t) z) atTop
      (𝓝 (Zeta23.paperFT (shiftedTest laplace L t) z)) := by
  unfold Zeta23.paperFT
  let B : ℝ → ℝ := fun u => Real.exp (1 + |L|) * Real.exp (-|u| / 2)
  have hi : Integrable B := by
    have h := Complex.reCLM.integrable_comp (φ := fun u : ℝ => (Real.exp (-|u| / 2) : ℂ))
      Zeta23.EF.integrable_exp_neg_abs_half
    simpa only [B, Complex.reCLM_apply, Complex.ofReal_re] using h.const_mul (Real.exp (1 + |L|))
  refine tendsto_integral_of_dominated_convergence B ?_ hi ?_ ?_
  · intro n
    have hc := (shiftedTest_contDiff (approxLaplace_contDiff n) L t).continuous
    have hphase : Continuous (fun u : ℝ => Complex.exp (I * z * Complex.ofRealCLM u)) := by
      fun_prop
    exact (hc.mul hphase).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall (fun u => by
      rw [norm_mul, shiftedTest_norm, norm_exp, abs_of_nonneg (approxLaplace_le n (u-L)).1]
      refine mul_le_mul_of_nonneg_right (approxLaplace_le n (u-L)).2 (by positivity) |>.trans ?_
      unfold B laplace
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have him : (I * z * (u : ℂ)).re = -z.im * u := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [him]
      have hprod : -z.im * u ≤ |u| / 2 := by
        calc
          _ ≤ |-z.im * u| := le_abs_self _
          _ = |z.im| * |u| := by rw [abs_mul, abs_neg]
          _ ≤ |u| / 2 := by linarith [mul_le_mul_of_nonneg_right hz (abs_nonneg u)]
      have htriangle := abs_sub_abs_le_abs_sub u (u-L)
      rw [show u - (u-L) = L by ring] at htriangle
      linarith)
  · exact Filter.Eventually.of_forall (fun u => by
      unfold shiftedTest
      exact (((Complex.ofRealCLM.continuous.tendsto (laplace (u-L))).comp
        (approxLaplace_tendsto (u-L))).mul tendsto_const_nhds).mul tendsto_const_nhds)

private theorem shiftedTest_transform_bound (n : ℕ) (L t r : ℝ) :
    ‖Zeta23.paperFT (shiftedTest (approxLaplace n) L t) (r : ℂ)‖ ≤
      (8 * (1 + t^2)) / (1 + r^2) := by
  rw [shiftedTest_transform, norm_mul, Complex.norm_exp]
  have hphase : (I * ((r-t : ℝ) : ℂ) * (L : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hphase, Real.exp_zero, one_mul]
  refine (approxLaplace_fourier_bound n (r-t)).trans ?_
  have hr : 0 < 1 + r^2 := by positivity
  have hw : 0 < 1 + (r-t)^2 := by positivity
  rw [div_le_div_iff₀ hw hr]
  have htriangle : r^2 ≤ 2 * ((r-t)^2 + t^2) := by nlinarith [sq_nonneg (r - 2*t)]
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (r-t))]

private theorem shiftedTest_transform_limit_bound (L t r : ℝ) :
    ‖Zeta23.paperFT (shiftedTest laplace L t) (r : ℂ)‖ ≤
      (8 * (1 + t^2)) / (1 + r^2) := by
  apply le_of_tendsto (shiftedTest_transform_tendsto L t (r : ℂ) (by simp)).norm
  exact Eventually.of_forall fun n => shiftedTest_transform_bound n L t r

open Zeta23 Zeta23.WeilEF

private theorem gamma_weight_integrable :
    Integrable (fun r : ℝ => ((1 + r^2)⁻¹ : ℝ) * ‖(Zeta23.EF.gammaBracket r : ℂ)‖) := by
  let p (r : ℝ) := (((1 + r^2 : ℝ)⁻¹ : ℝ) : ℂ)
  have hp : Continuous p := by
    unfold p
    have hc : Continuous (fun r : ℝ => 1 + r ^ 2) := by fun_prop
    exact Complex.ofRealCLM.continuous.comp (hc.inv₀ fun r => by positivity)
  have hpnorm (r : ℝ) : ‖p r‖ = (1 + r^2)⁻¹ := by
    change ‖(((1 + r^2 : ℝ)⁻¹ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hnorm (r : ℝ) : ‖p r‖ ≤ 1 / (1 + r ^ 2) := by rw [hpnorm, one_div]
  have hΓ := integrable_mul_logDeriv_Gammaℝ_of_decay hp (by norm_num : (0 : ℝ) ≤ 1)
    hnorm (σ := 1/2) le_rfl (by norm_num)
  have hΓneg := hΓ.comp_neg
  have hBracket : (fun r : ℝ => p r * (Zeta23.EF.gammaBracket r : ℂ)) =
      fun r => p r * logDeriv Complex.Gammaℝ (((1/2 : ℝ) : ℂ) + r * I) +
        p (-r) * logDeriv Complex.Gammaℝ (((1/2 : ℝ) : ℂ) + (-r : ℝ) * I) := by
    funext r
    have h := gammaR_bracket r
    have hpneg : p (-r) = p r := by simp [p]
    have hcast : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
    rw [hpneg, hcast, ← mul_add, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, h]
    congr 1
    unfold Zeta23.EF.gammaBracket
    congr 3
    ring
  have hI : Integrable (fun r : ℝ => p r * (Zeta23.EF.gammaBracket r : ℂ)) := by
    rw [hBracket]
    exact hΓ.add hΓneg
  refine hI.norm.congr (Filter.Eventually.of_forall fun r => ?_)
  change ‖p r * (Zeta23.EF.gammaBracket r : ℂ)‖ = _
  rw [norm_mul, hpnorm]

private theorem gamma_integral_tendsto (L t : ℝ) :
    Tendsto (fun n : ℕ => ∫ r : ℝ,
      paperFT (shiftedTest (approxLaplace n) L t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ))
      atTop (𝓝 (∫ r : ℝ, paperFT (shiftedTest laplace L t) (r : ℂ) *
        (Zeta23.EF.gammaBracket r : ℂ))) := by
  let C := 8 * (1 + t^2)
  have hB := gamma_weight_integrable.const_mul C
  refine tendsto_integral_of_dominated_convergence
    (fun r : ℝ => C * ((1+r^2)⁻¹ * ‖(Zeta23.EF.gammaBracket r : ℂ)‖)) ?_ hB ?_ ?_
  · intro n
    have hd := differentiable_paperFT (shiftedTest_contDiff (approxLaplace_contDiff n) L t).continuous
      (shiftedTest_hasCompactSupport (approxLaplace_hasCompactSupport n) L t)
    have hFT : Continuous (fun r : ℝ => paperFT (shiftedTest (approxLaplace n) L t) (r : ℂ)) :=
      hd.continuous.comp Complex.ofRealCLM.continuous
    have hΓ : Continuous (fun r : ℝ => (Zeta23.EF.gammaBracket r : ℂ)) := by
      have he (r : ℝ) : (Zeta23.EF.gammaBracket r : ℂ) =
          logDeriv Complex.Gammaℝ (((1/2 : ℝ) : ℂ) + r * I) +
            logDeriv Complex.Gammaℝ (((1/2 : ℝ) : ℂ) + (-r : ℝ) * I) := by
        have h := (gammaR_bracket r).symm
        unfold Zeta23.EF.gammaBracket
        norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one,
          Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
        convert h using 3; ring
      simp_rw [he]
      have hc := continuous_logDeriv_Gammaℝ_line (σ := 1/2) (by norm_num) (by norm_num)
      exact hc.add (hc.comp continuous_neg)
    exact (hFT.mul hΓ).aestronglyMeasurable
  · intro n
    apply Filter.Eventually.of_forall
    intro r
    rw [norm_mul, ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (shiftedTest_transform_bound n L t r) (norm_nonneg _)
  · exact Filter.Eventually.of_forall (fun r =>
      (shiftedTest_transform_tendsto L t (r : ℂ) (by simp)).mul tendsto_const_nhds)

private theorem zetaGamma_real (ρ : zetaZeroConfig.carrier) : gammaOf (ρ : ℂ) = ((ρ : ℂ).im : ℂ) := by
  have hz : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.property
  have hline := Zeta23.RH_implies_on_line riemannHypothesis hz
  apply Complex.ext
  · simp [gammaOf_re]
  · simp [gammaOf_im, hline]

private theorem zero_series_tendsto (L t : ℝ) :
    Tendsto (fun n : ℕ => ∑' ρ : zetaZeroConfig.carrier, (zetaZeroConfig.mult ρ : ℂ) *
      paperFT (shiftedTest (approxLaplace n) L t) (gammaOf (ρ : ℂ))) atTop
    (𝓝 (∑' ρ : zetaZeroConfig.carrier, (zetaZeroConfig.mult ρ : ℂ) *
      paperFT (shiftedTest laplace L t) (gammaOf (ρ : ℂ)))) := by
  let C := 8 * (1 + t^2)
  have hS : Summable (fun ρ : zetaZeroConfig.carrier =>
      (zetaZeroConfig.mult ρ : ℝ) / (1 + (ρ : ℂ).im^2)) := by
    have h := zero_sum_inv_sq zetaSeam
    change Summable (fun ρ : zetaZeroConfig.carrier =>
      (zetaZeroConfig.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) at h
    simpa only [zetaGamma_real, Complex.normSq_ofReal, pow_two] using h
  refine tendsto_tsum_of_dominated_convergence (hS.mul_left C) ?_
    (Eventually.of_forall fun n ρ => ?_)
  · intro ρ
    rw [zetaGamma_real]
    exact tendsto_const_nhds.mul (shiftedTest_transform_tendsto L t _ (by simp))
  · rw [zetaGamma_real, norm_mul, Complex.norm_natCast]
    have hb := shiftedTest_transform_bound n L t (ρ : ℂ).im
    calc
      _ ≤ (zetaZeroConfig.mult ρ : ℝ) * (C / (1 + (ρ : ℂ).im^2)) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = _ := by ring

open scoped ArithmeticFunction

private def primeWeight (n : ℕ) : ℝ := Λ n / Real.sqrt n

private theorem primeDecay_summable :
    Summable (fun n : ℕ => primeWeight n / (n : ℝ)) := by
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (3/2 : ℂ)) (by norm_num)
  refine (summable_norm_iff.mpr hs).congr fun n => ?_
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp [primeWeight]
  have hp : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt n * n := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by ring,
      Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero hn), Real.rpow_one]
  rw [ite_eq_right hn]
  have hre : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
  rw [hre, hsum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, primeWeight, div_div]

private theorem prime_eval_bound (n j : ℕ) (L t : ℝ) :
    ‖shiftedTest (approxLaplace n) L t (Real.log j) +
        shiftedTest (approxLaplace n) L t (-Real.log j)‖ ≤
      (2 * Real.exp (1 + |L|)) / (j : ℝ) ∨ j = 0 := by
  by_cases hj : j = 0
  · exact Or.inr hj
  left
  have jpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have jone : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hlog := Real.log_nonneg jone
  have habs (u : ℝ) : Real.exp 1 * laplace (u-L) ≤
      Real.exp (1 + |L|) * Real.exp (-|u|) := by
    unfold laplace
    rw [← Real.exp_add, ← Real.exp_add]
    have h := abs_sub_abs_le_abs_sub u (u-L)
    rw [show u - (u-L) = L by ring] at h
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ‖shiftedTest (approxLaplace n) L t (Real.log j)‖ +
        ‖shiftedTest (approxLaplace n) L t (-Real.log j)‖ := norm_add_le _ _
    _ ≤ Real.exp (1 + |L|) * Real.exp (-|Real.log j|) +
        Real.exp (1 + |L|) * Real.exp (-|-Real.log j|) := by
      rw [shiftedTest_norm, shiftedTest_norm, abs_of_nonneg (approxLaplace_le n _).1,
        abs_of_nonneg (approxLaplace_le n _).1]
      exact add_le_add ((approxLaplace_le n _).2.trans (habs _))
        ((approxLaplace_le n _).2.trans (habs _))
    _ = _ := by
      rw [abs_neg, abs_of_nonneg hlog, Real.exp_neg, Real.exp_log jpos]
      ring

private theorem shiftedTest_tendsto (L t u : ℝ) :
    Tendsto (fun n : ℕ => shiftedTest (approxLaplace n) L t u) atTop
      (𝓝 (shiftedTest laplace L t u)) := by
  unfold shiftedTest
  exact ((Complex.ofRealCLM.continuous.tendsto (laplace (u-L))).comp
    (approxLaplace_tendsto (u-L))).mul tendsto_const_nhds

private theorem prime_series_tendsto (L t : ℝ) :
    Tendsto (fun n : ℕ => ∑' j : ℕ, (primeWeight j : ℂ) *
      (shiftedTest (approxLaplace n) L t (Real.log j) +
        shiftedTest (approxLaplace n) L t (-Real.log j))) atTop
      (𝓝 (∑' j : ℕ, (primeWeight j : ℂ) *
        (shiftedTest laplace L t (Real.log j) + shiftedTest laplace L t (-Real.log j)))) := by
  let C := 2 * Real.exp (1 + |L|)
  refine tendsto_tsum_of_dominated_convergence (primeDecay_summable.mul_left C) ?_
    (Eventually.of_forall fun n j => ?_)
  · intro j
    exact tendsto_const_nhds.mul ((shiftedTest_tendsto L t _).add (shiftedTest_tendsto L t _))
  · by_cases hj : j = 0
    · subst j
      simp [primeWeight]
    have hj₀ : 0 ≤ primeWeight j := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj₀]
    have h := (prime_eval_bound n j L t).resolve_right hj
    calc
      _ ≤ primeWeight j * (C / (j : ℝ)) :=
        mul_le_mul_of_nonneg_left h hj₀
      _ = _ := by ring

private theorem exact_shifted_laplace_formula (L t : ℝ) :
    (∑' ρ : zetaZeroConfig.carrier, (zetaZeroConfig.mult ρ : ℂ) *
      paperFT (shiftedTest laplace L t) (gammaOf (ρ : ℂ))) =
        Zeta23.EF.literatureRHS (shiftedTest laplace L t) := by
  have he (n : ℕ) :=
    (EF_lit_zetaZeroConfig (shiftedTest (approxLaplace n) L t)
      (shiftedTest_contDiff (approxLaplace_contDiff n) L t)
      (shiftedTest_hasCompactSupport (approxLaplace_hasCompactSupport n) L t)).2
  have hpos : |(I / 2 : ℂ).im| ≤ 1 / 2 := by norm_num [Complex.div_im, Complex.normSq]
  have hneg : |(-I / 2 : ℂ).im| ≤ 1 / 2 := by norm_num [Complex.div_im, Complex.normSq]
  have hR := ((((shiftedTest_transform_tendsto L t _ hpos).add
    (shiftedTest_transform_tendsto L t _ hneg)).sub (prime_series_tendsto L t)).add
    ((tendsto_const_nhds (x := (1 / (2 * Real.pi) : ℂ))).mul (gamma_integral_tendsto L t)))
  exact tendsto_nhds_unique (zero_series_tendsto L t)
    ((show Tendsto (fun n : ℕ => Zeta23.EF.literatureRHS (shiftedTest (approxLaplace n) L t))
      atTop (𝓝 (Zeta23.EF.literatureRHS (shiftedTest laplace L t))) from hR).congr
      (fun n => (he n).symm))

private theorem laplace_log_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    laplace (Real.log y - Real.log x) = min (y / x) (x / y) := by
  unfold laplace
  by_cases hyx : y ≤ x
  · have h : Real.log y - Real.log x ≤ 0 := sub_nonpos.mpr (Real.log_le_log hy hyx)
    rw [abs_of_nonpos h, neg_neg, ← Real.log_div hy.ne' hx.ne', Real.exp_log (by positivity),
      min_eq_left]
    rw [div_le_div_iff₀ hx hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (show 0 ≤ x+y by positivity)]
  · have hxy : x ≤ y := le_of_not_ge hyx
    have h : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log hx hxy)
    rw [abs_of_nonneg h, neg_sub, ← Real.log_div hx.ne' hy.ne', Real.exp_log (by positivity),
      min_eq_right]
    rw [div_le_div_iff₀ hy hx]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y by positivity)]

private theorem laplace_log_neg (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    laplace (-Real.log y - Real.log x) = 1 / (x*y) := by
  unfold laplace
  have h : -Real.log y - Real.log x ≤ 0 :=
    by linarith [Real.log_nonneg hx, Real.log_nonneg hy]
  rw [abs_of_nonpos h, neg_neg, sub_eq_add_neg, ← neg_add, ← Real.log_mul
    (show y ≠ 0 by linarith) (show x ≠ 0 by linarith), Real.exp_neg, Real.exp_log (by positivity),
    mul_comm y x, one_div]

private theorem actual_zero_expr (L t : ℝ) (ρ : zetaZeroConfig.carrier) :
    paperFT (shiftedTest laplace L t) (gammaOf (ρ : ℂ)) =
      Complex.exp (I * (((ρ : ℂ).im-t : ℝ) : ℂ) * L) *
        (2 / (1 + (((ρ : ℂ).im-t : ℝ) : ℂ)^2)) := by
  rw [zetaGamma_real, shiftedTest_transform]
  congr 1
  exact abs_exp_transform ((ρ : ℂ).im-t)

private theorem zero_abs_summable (L t : ℝ) :
    Summable (fun ρ : zetaZeroConfig.carrier => ‖(zetaZeroConfig.mult ρ : ℂ) *
      paperFT (shiftedTest laplace L t) (gammaOf (ρ : ℂ))‖) := by
  let C := 8 * (1 + t^2)
  have hS : Summable (fun ρ : zetaZeroConfig.carrier =>
      (zetaZeroConfig.mult ρ : ℝ) / (1 + (ρ : ℂ).im^2)) := by
    have h := zero_sum_inv_sq zetaSeam
    change Summable (fun ρ : zetaZeroConfig.carrier =>
      (zetaZeroConfig.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) at h
    simpa only [zetaGamma_real, Complex.normSq_ofReal, pow_two] using h
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => by
    rw [zetaGamma_real, norm_mul, Complex.norm_natCast]
    calc
      _ ≤ (zetaZeroConfig.mult ρ : ℝ) * (C / (1 + (ρ : ℂ).im^2)) :=
        mul_le_mul_of_nonneg_left (shiftedTest_transform_limit_bound L t (ρ : ℂ).im)
          (Nat.cast_nonneg _)
      _ = _ := by ring) (hS.mul_left C)

private theorem gamma_abs_integrable (L t : ℝ) :
    Integrable (fun r : ℝ =>
      paperFT (shiftedTest laplace L t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)) := by
  let C := 8 * (1 + t^2)
  have hΓ (r : ℝ) : (Zeta23.EF.gammaBracket r : ℂ) =
      logDeriv Complex.Gammaℝ (((1/2 : ℝ) : ℂ) + r * I) +
        logDeriv Complex.Gammaℝ (((1/2 : ℝ) : ℂ) + (-r : ℝ) * I) := by
    have h := (gammaR_bracket r).symm
    unfold Zeta23.EF.gammaBracket
    norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one,
      Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    convert h using 3; ring
  have hΓc : Continuous (fun r : ℝ => (Zeta23.EF.gammaBracket r : ℂ)) := by
    simp_rw [hΓ]
    have hc := continuous_logDeriv_Gammaℝ_line (σ := 1/2) (by norm_num) (by norm_num)
    exact hc.add (hc.comp continuous_neg)
  refine (gamma_weight_integrable.const_mul C).mono' ?_ ?_
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n : ℕ => fun r : ℝ =>
        paperFT (shiftedTest (approxLaplace n) L t) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)) ?_ ?_
    · intro n
      have hd := differentiable_paperFT (shiftedTest_contDiff (approxLaplace_contDiff n) L t).continuous
        (shiftedTest_hasCompactSupport (approxLaplace_hasCompactSupport n) L t)
      have hFT : Continuous (fun r : ℝ => paperFT (shiftedTest (approxLaplace n) L t) (r : ℂ)) :=
        hd.continuous.comp Complex.ofRealCLM.continuous
      exact (hFT.mul hΓc).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun r =>
        (shiftedTest_transform_tendsto L t (r : ℂ) (by simp)).mul tendsto_const_nhds)
  · apply Filter.Eventually.of_forall
    intro r
    rw [norm_mul, ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (shiftedTest_transform_limit_bound L t r) (norm_nonneg _)

/-- The von Mangoldt term from evaluation at the positive log-prime argument. -/
def positivePrimeTerm (x t : ℝ) (j : ℕ) : ℂ :=
  ((primeWeight j * min ((j : ℝ) / x) (x / (j : ℝ)) : ℝ) : ℂ) *
    Complex.exp (-I * (t : ℂ) * (Real.log j : ℂ))

/-- The reflected log-prime term, with its additional inverse power of the index. -/
def negativePrimeTerm (x t : ℝ) (j : ℕ) : ℂ :=
  ((primeWeight j / (x * (j : ℝ)) : ℝ) : ℂ) *
    Complex.exp (I * (t : ℂ) * (Real.log j : ℂ))

private theorem positivePrimeTerm_eq (x t : ℝ) (hx : 1 ≤ x) (j : ℕ) :
    positivePrimeTerm x t j = (primeWeight j : ℂ) * shiftedTest laplace (Real.log x) t (Real.log j) := by
  by_cases hj : j = 0
  · subst j
    simp [positivePrimeTerm, primeWeight]
  rw [positivePrimeTerm, shiftedTest,
    laplace_log_pos x j (by linarith) (by exact_mod_cast Nat.pos_of_ne_zero hj), Complex.ofReal_mul,
    mul_assoc]

private theorem negativePrimeTerm_eq (x t : ℝ) (hx : 1 ≤ x) (j : ℕ) :
    negativePrimeTerm x t j = (primeWeight j : ℂ) * shiftedTest laplace (Real.log x) t (-Real.log j) := by
  by_cases hj : j = 0
  · subst j
    simp [negativePrimeTerm, primeWeight]
  rw [negativePrimeTerm, shiftedTest,
    laplace_log_neg x j hx (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj)]
  push_cast
  rw [show -I * (t : ℂ) * -(Complex.log (j : ℂ)) = I * (t : ℂ) * Complex.log (j : ℂ) by ring]
  ring

private theorem prime_halves_summable (L t : ℝ) (s : Bool) :
    Summable (fun j : ℕ => ‖(primeWeight j : ℂ) *
      shiftedTest laplace L t (if s then Real.log j else -Real.log j)‖) := by
  let C := Real.exp |L|
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (primeDecay_summable.mul_left C)
  intro j
  by_cases hj : j = 0
  · subst j
    simp [primeWeight]
  have hj₀ : 0 ≤ primeWeight j := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hjp : (0 : ℝ) < j := by linarith
  let u := if s then Real.log j else -Real.log j
  have hlog : |u| = Real.log j := by
    cases s <;> simp [u, abs_of_nonneg (Real.log_nonneg hj₁)]
  have hu : laplace (u-L) ≤ C / (j : ℝ) := by
    unfold laplace C
    rw [div_eq_mul_inv, ← Real.exp_log hjp, ← Real.exp_neg, ← Real.exp_add]
    have ht := abs_sub_abs_le_abs_sub u (u-L)
    rw [show u - (u-L) = L by ring, hlog] at ht
    exact Real.exp_le_exp.mpr (by linarith)
  change ‖(primeWeight j : ℂ) * shiftedTest laplace L t u‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj₀,
    shiftedTest_norm, abs_of_nonneg (by unfold laplace; positivity)]
  calc
    _ ≤ primeWeight j * (C / (j : ℝ)) := mul_le_mul_of_nonneg_left hu hj₀
    _ = _ := by ring

/-- The summand of the full zero sum with the Fourier phase centered at the height parameter. -/
def fullZeroTerm (L t : ℝ) (ρ : zetaZeroConfig.carrier) : ℂ :=
  (zetaZeroConfig.mult ρ : ℂ) *
    (Complex.exp (I * (((ρ : ℂ).im-t : ℝ) : ℂ) * L) *
      (2 / (1 + (((ρ : ℂ).im-t : ℝ) : ℂ)^2)))

/-- The shifted exponential test at the positive scale `x` and real height `t`. -/
def montgomeryTest (x t : ℝ) : ℝ → ℂ :=
  shiftedTest laplace (Real.log x) t

/-- The full Montgomery zero sum equals the two pole terms, minus both prime
sums, plus the Gamma integral. The displayed zero and prime series converge
absolutely and the Gamma integrand is integrable. -/
theorem full_montgomery_explicit_formula (x t : ℝ) (hx : 1 ≤ x) :
    let L := Real.log x
    let k := montgomeryTest x t
    Summable (fun ρ => ‖fullZeroTerm L t ρ‖) ∧
    Summable (fun j => ‖positivePrimeTerm x t j‖) ∧
    Summable (fun j => ‖negativePrimeTerm x t j‖) ∧
    Integrable (fun r : ℝ => paperFT k (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)) ∧
    (∑' ρ, fullZeroTerm L t ρ) =
      paperFT k (I/2) + paperFT k (-I/2) -
        (∑' j, positivePrimeTerm x t j) - (∑' j, negativePrimeTerm x t j) +
        (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ) := by
  dsimp only
  have hz : Summable (fun ρ => ‖fullZeroTerm (Real.log x) t ρ‖) := by
    unfold fullZeroTerm
    simp_rw [← actual_zero_expr]
    exact zero_abs_summable (Real.log x) t
  have hp : Summable (fun j => ‖positivePrimeTerm x t j‖) := by
    simp_rw [positivePrimeTerm_eq x t hx]
    exact prime_halves_summable (Real.log x) t true
  have hm : Summable (fun j => ‖negativePrimeTerm x t j‖) := by
    simp_rw [negativePrimeTerm_eq x t hx]
    exact prime_halves_summable (Real.log x) t false
  refine ⟨hz, hp, hm, gamma_abs_integrable (Real.log x) t, ?_⟩
  have h := exact_shifted_laplace_formula (Real.log x) t
  unfold Zeta23.EF.literatureRHS at h
  simp_rw [actual_zero_expr] at h
  change (∑' ρ, fullZeroTerm (Real.log x) t ρ) = _ at h
  have he (j : ℕ) : (primeWeight j : ℂ) *
      (shiftedTest laplace (Real.log x) t (Real.log j) + shiftedTest laplace (Real.log x) t (-Real.log j)) =
      positivePrimeTerm x t j + negativePrimeTerm x t j := by
    rw [positivePrimeTerm_eq x t hx, negativePrimeTerm_eq x t hx, mul_add]
  change _ = _ + _ - (∑' j, (primeWeight j : ℂ) * _) + _ at h
  simp_rw [he] at h
  rw [Summable.tsum_add (summable_norm_iff.mp hp) (summable_norm_iff.mp hm)] at h
  rw [h]
  unfold montgomeryTest
  ring

end

end D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
