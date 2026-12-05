/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/CenteredCosine
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/CenteredCosine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The centered cosine probe of the integrated explicit formula. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest
import D5.S3.Weil.ZetaCore.PaperFT

open MeasureTheory Set
open D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.Mertens.IntegratedExplicit (actual_complete_H_package)
open scoped ComplexConjugate

noncomputable section

private def cosineTransformFixed (κ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u, Real.cos (t * u) * κ u

/-- The centered cosine probe tests the average of the two shifted transforms
minus the unshifted transform at each actual zero occurrence. -/
private theorem centered_cosine_shift_hasSum {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ) (he : Function.Even κ)
    (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) (y : ℝ) :
    HasSum (fun n : ℕ =>
      (cosineTransformFixed κ ((actualZero n).im + y) +
        cosineTransformFixed κ ((actualZero n).im - y)) / 2 -
        cosineTransformFixed κ (actualZero n).im)
      (2 * ∫ u in Ioi (0 : ℝ),
        (Real.exp (u / 2) - archimedeanKernel u) * (κ u * (Real.cos (y * u) - 1))) := by
  let φ := fun u => κ u * (Real.cos (y * u) - 1)
  have hy : ContDiff ℝ 2 (fun u : ℝ => Real.cos (y * u) - 1) := by fun_prop
  have hφ : ContDiff ℝ 2 φ := hκ.mul hy
  have heφ : Function.Even φ := fun u => by simp [φ, he u]
  have hsφ : tsupport φ ⊆ Ioo (-Real.log 2) (Real.log 2) :=
    tsupport_mul_subset_left.trans hs
  have h₀ : φ 0 = 0 := by simp [φ]
  have hcs : HasCompactSupport κ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -Real.log 2) (b := Real.log 2))
    ((subset_tsupport κ).trans (hs.trans Ioo_subset_Icc_self))
  have hi (t : ℝ) : Integrable (fun u => Real.cos (t * u) * κ u) := by
    have hc : Continuous (fun u : ℝ => Real.cos (t * u) * κ u) :=
      (by fun_prop : Continuous (fun u : ℝ => Real.cos (t * u))).mul hκ.continuous
    exact hc.integrable_of_hasCompactSupport hcs.mul_left
  refine (hasSum_cosine_of_integrated_explicit_formula hφ heφ (hsφ.trans Ioo_subset_Icc_self) h₀).2.congr_fun
    fun n => ?_
  let t := (actualZero n).im
  change (cosineTransformFixed κ (t + y) + cosineTransformFixed κ (t - y)) / 2 -
    cosineTransformFixed κ t = ∫ u, Real.cos (t * u) * φ u
  have hx : (fun u => Real.cos (t * u) * φ u) = fun u =>
      (Real.cos ((t + y) * u) * κ u + Real.cos ((t - y) * u) * κ u) / 2 -
        Real.cos (t * u) * κ u := by
    funext u
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    unfold φ
    ring
  have hdiv : Integrable (fun u =>
      (Real.cos ((t + y) * u) * κ u + Real.cos ((t - y) * u) * κ u) / 2) :=
    ((hi (t + y)).add (hi (t - y))).div_const 2
  rw [hx, integral_sub hdiv (hi t), integral_div, integral_add (hi (t + y)) (hi (t - y))]
  rfl

private lemma cosineTransform_decay {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ)
    (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |cosineTransformFixed κ t| * (1 + t ^ 2) ≤ C := by
  let f : ℝ → ℂ := fun u => (κ u : ℂ)
  have hf : ContDiff ℝ 2 f := Complex.ofRealCLM.contDiff.comp hκ
  have hsupport (u : ℝ) (hu : f u ≠ 0) : |u| ≤ Real.log 2 := by
    have hm : κ u ≠ 0 := by
      intro h
      exact hu (by simp [f, h])
    have hh := hs (subset_tsupport κ (Function.mem_support.mpr hm))
    exact abs_le.mpr ⟨hh.1.le, hh.2.le⟩
  have hcs : HasCompactSupport f := Zeta23.hasCompactSupport_of_support_subset_abs hsupport
  have hint : Integrable f (volume : Measure ℝ) := hf.continuous.integrable_of_hasCompactSupport hcs
  refine ⟨(∫ u, ‖f u‖) + (∫ u, ‖deriv (deriv f) u‖), by positivity, ?_⟩
  intro t
  have hmeas : Integrable (fun u => f u * Complex.exp (Complex.I * (t : ℂ) * u)) :=
    hint.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun u => by
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im])
  have hreal : cosineTransformFixed κ t = (Zeta23.paperFT f (t : ℂ)).re := by
    rw [Zeta23.paperFT_def]
    unfold cosineTransformFixed
    refine Eq.trans ?_ (integral_re hmeas)
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      simp [f, Complex.mul_re, Complex.mul_im, Complex.exp_re, mul_comm]
  have hnorm : |cosineTransformFixed κ t| ≤ ‖Zeta23.paperFT f (t : ℂ)‖ := by
    rw [hreal]
    exact Complex.abs_re_le_norm _
  have hb₁ := Zeta23.norm_paperFT_le hint hsupport (t : ℂ)
  have hb₂ := Zeta23.norm_paperFT_mul_sq_le hf hsupport (t : ℂ)
  simp only [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul] at hb₁ hb₂
  have hsq : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsq] at hb₂
  calc
    _ ≤ ‖Zeta23.paperFT f (t : ℂ)‖ * (1 + t ^ 2) :=
      mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ ≤ _ := by linarith [hb₁, hb₂]

private lemma summable_shifted_cosineTransformFixed {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ)
    (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) (y : ℝ) :
    Summable (fun n : ℕ => cosineTransformFixed κ ((actualZero n).im + y)) := by
  obtain ⟨C, hC, hbound⟩ := cosineTransform_decay hκ hs
  have hsquare : Summable (fun n : ℕ => ((actualZero n).im)⁻¹ ^ 2) := by
    simpa only [Function.comp_def, actualZero] using
      actualOccurrenceEquiv.summable_iff.mpr actual_sigma_inverse_square_summable
  apply Summable.of_norm_bounded (hsquare.mul_left (C * (2 + 2 * y ^ 2)))
  intro n
  let g := (actualZero n).im
  have hg : g ≠ 0 := by
    have hh := actual_height_gt_ten (actualZero n)
      (actualData.zero_isNontrivial (actualOccurrenceEquiv n).1)
    change 10 < |g| at hh
    exact abs_pos.mp (by linarith)
  have hdenom : g ^ 2 ≤ (2 + 2 * y ^ 2) * (1 + (g + y) ^ 2) := by
    nlinarith [sq_nonneg (g + 2 * y), mul_nonneg (sq_nonneg y) (sq_nonneg (g + y))]
  change ‖cosineTransformFixed κ (g + y)‖ ≤ C * (2 + 2 * y ^ 2) * g⁻¹ ^ 2
  rw [Real.norm_eq_abs, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_ne_zero hg)]
  calc
    _ ≤ |cosineTransformFixed κ (g + y)| * ((2 + 2 * y ^ 2) * (1 + (g + y) ^ 2)) :=
      mul_le_mul_of_nonneg_left hdenom (abs_nonneg _)
    _ = (2 + 2 * y ^ 2) * (|cosineTransformFixed κ (g + y)| * (1 + (g + y) ^ 2)) := by ring
    _ ≤ _ := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hbound (g + y)) (by positivity)

private def smoothedOccurrenceDensity (κ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, cosineTransformFixed κ (y - (actualZero n).im)

/-- A centered cosine probe gives the smoothed occurrence density up to its
value at zero, with both ordinate signs and exact analytic multiplicities. -/
theorem centered_smoothed_occurrence_density {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ) (he : Function.Even κ)
    (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) (y : ℝ) :
    smoothedOccurrenceDensity κ y - smoothedOccurrenceDensity κ 0 =
      2 * ∫ u in Ioi (0 : ℝ),
        (Real.exp (u / 2) - archimedeanKernel u) * (κ u * (Real.cos (y * u) - 1)) := by
  have hneg (t : ℝ) : cosineTransformFixed κ (-t) = cosineTransformFixed κ t := by
    unfold cosineTransformFixed
    simp only [neg_mul, Real.cos_neg]
  let γ : ℕ → ℝ := fun n => (actualZero n).im
  have hp := summable_shifted_cosineTransformFixed hκ hs y
  have hm : Summable (fun n => cosineTransformFixed κ (γ n - y)) := by
    simpa only [sub_eq_add_neg] using summable_shifted_cosineTransformFixed hκ hs (-y)
  have hz : Summable (fun n => cosineTransformFixed κ (γ n)) := by
    simpa only [add_zero] using summable_shifted_cosineTransformFixed hκ hs 0
  have hsum := ((((hp.hasSum.add hm.hasSum).div_const 2).sub hz.hasSum).unique
    (centered_cosine_shift_hasSum hκ he hs y)).symm
  obtain ⟨p, hpconj, _⟩ := actual_complete_H_package.2
  have hpneg (n : ℕ) : γ (p n) = -γ n := by simp [γ, hpconj]
  have hsame : (∑' n, cosineTransformFixed κ (γ n + y)) =
      ∑' n, cosineTransformFixed κ (γ n - y) := by
    rw [← p.tsum_eq (fun n => cosineTransformFixed κ (γ n + y))]
    apply tsum_congr
    intro n
    rw [hpneg, show -γ n + y = -(γ n - y) by ring, hneg]
  unfold smoothedOccurrenceDensity
  change (∑' n, cosineTransformFixed κ (y - γ n)) -
    ∑' n, cosineTransformFixed κ (0 - γ n) = _
  have hD : (∑' n, cosineTransformFixed κ (y - γ n)) =
      ∑' n, cosineTransformFixed κ (γ n - y) := by
    apply tsum_congr
    intro n
    rw [show y - γ n = -(γ n - y) by ring, hneg]
  have h0D : (∑' n, cosineTransformFixed κ (0 - γ n)) =
      ∑' n, cosineTransformFixed κ (γ n) := by
    apply tsum_congr
    intro n
    rw [zero_sub]
    exact hneg _
  rw [hD, h0D, ← hsum.symm, hsame]
  ring
