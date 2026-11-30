/- GID: D5/S3/Weil/Analytic/NymanDampedMobiusRiesz
   generality: I
   mirror-B: D5/B/S3/Weil/Analytic/NymanDampedMobiusRiesz
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A uniform height and cutoff estimate for Riesz-weighted Möbius sums. -/

import D5.S3.Weil.Mertens.Cryptids.WeightedStieltjes.Contour
import D5.S3.Weil.Mertens.LittlewoodUpstream.ZetaReciprocalSubpolynomial
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! First-order Riesz truncation of the reciprocal zeta Dirichlet series. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.Analytic.NymanDampedMobiusRiesz

open Complex

private theorem height_le_scaled_norm {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    1 + |u| ≤ (1 + |c|⁻¹) * ‖(c : ℂ) + (u : ℂ) * I‖ := by
  let z : ℂ := (c : ℂ) + (u : ℂ) * I
  have hr : |c| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have hi : |u| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hinv : 1 ≤ |c|⁻¹ * ‖z‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hcpos, one_mul]
    exact hr
  change 1 + |u| ≤ (1 + |c|⁻¹) * ‖z‖
  rw [add_mul, one_mul]
  linarith

private theorem shifted_kernel_majorant {x c : ℝ} (hx : 0 < x)
    (hc : c ≠ 0) (hc₁ : c + 1 ≠ 0) (u : ℝ) :
    ‖(x : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) /
      (((c : ℂ) + (u : ℂ) * I) * ((c : ℂ) + (u : ℂ) * I + 1))‖ ≤
        (1 + |c|⁻¹) * (1 + |c + 1|⁻¹) * x ^ c / (1 + |u|) ^ 2 := by
  let z : ℂ := (c : ℂ) + (u : ℂ) * I
  have hzre : z.re = c := by simp [z]
  have hzne : z ≠ 0 := by
    intro h
    exact hc (by simpa [h] using hzre.symm)
  have hz₁ne : z + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    exact hc₁ (by simpa [hzre] using hr)
  have heq : z + 1 = ((c + 1 : ℝ) : ℂ) + (u : ℂ) * I := by
    push_cast
    dsimp [z]
    ring
  have hleft : 1 + |u| ≤ (1 + |c|⁻¹) * ‖z‖ :=
    height_le_scaled_norm hc u
  have hright : 1 + |u| ≤ (1 + |c + 1|⁻¹) * ‖z + 1‖ := by
    rw [heq]
    exact height_le_scaled_norm hc₁ u
  have hbase : 0 < 1 + |u| := by positivity
  have hden : 0 < ‖z‖ * ‖z + 1‖ :=
    mul_pos (norm_pos_iff.mpr hzne) (norm_pos_iff.mpr hz₁ne)
  have hprod : (1 + |u|) ^ 2 ≤
      ((1 + |c|⁻¹) * (1 + |c + 1|⁻¹)) * (‖z‖ * ‖z + 1‖) := by
    calc
      (1 + |u|) ^ 2 = (1 + |u|) * (1 + |u|) := sq _
      _ ≤ ((1 + |c|⁻¹) * ‖z‖) * ((1 + |c + 1|⁻¹) * ‖z + 1‖) :=
        mul_le_mul hleft hright hbase.le (by positivity)
      _ = _ := by ring
  change ‖(x : ℂ) ^ z / (z * (z + 1))‖ ≤ _
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hzre]
  apply (div_le_div_iff₀ hden (sq_pos_of_pos hbase)).mpr
  calc
    x ^ c * (1 + |u|) ^ 2 ≤
        x ^ c * (((1 + |c|⁻¹) * (1 + |c + 1|⁻¹)) * (‖z‖ * ‖z + 1‖)) :=
      mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hx.le _)
    _ = _ := by ring

private theorem translated_height_power {δ : ℝ} (hδ : 0 ≤ δ) (t u : ℝ) :
    (1 + |t + u|) ^ δ ≤ (1 + |t|) ^ δ * (1 + |u|) ^ δ := by
  rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + |t|) (by positivity : 0 ≤ 1 + |u|)]
  apply Real.rpow_le_rpow (by positivity) _ hδ
  calc
    1 + |t + u| ≤ 1 + (|t| + |u|) := by linarith [abs_add_le t u]
    _ ≤ (1 + |t|) * (1 + |u|) := by
      nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg u)]

open MeasureTheory

private theorem integrable_height_majorant {δ : ℝ} (hδ : δ < 1) :
    Integrable (fun u : ℝ => (1 + |u|) ^ (δ - 2)) := by
  have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 - δ := by simpa using (show (1 : ℝ) < 2 - δ by linarith)
  simpa only [Real.norm_eq_abs, neg_sub] using
    (integrable_one_add_norm hdim :
      Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-(2 - δ))))

private theorem shifted_kernel_integral_bound {x c δ A t : ℝ} {f : ℝ → ℂ}
    (hx : 0 < x) (hc : c ≠ 0) (hc₁ : c + 1 ≠ 0)
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hf : AEStronglyMeasurable f)
    (hfbound : ∀ u, ‖f u‖ ≤ A * (1 + |t + u|) ^ δ)
    (hA : 0 ≤ A) :
    Integrable (fun u : ℝ => f u * ((x : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) /
      (((c : ℂ) + (u : ℂ) * I) * ((c : ℂ) + (u : ℂ) * I + 1)))) ∧
    ‖∫ u : ℝ, f u * ((x : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) /
      (((c : ℂ) + (u : ℂ) * I) * ((c : ℂ) + (u : ℂ) * I + 1)))‖ ≤
      A * (1 + |t|) ^ δ * (1 + |c|⁻¹) * (1 + |c + 1|⁻¹) * x ^ c *
        (∫ u : ℝ, (1 + |u|) ^ (δ - 2)) := by
  let Z (u : ℝ) : ℂ := (c : ℂ) + (u : ℂ) * I
  let ker (u : ℝ) : ℂ := (x : ℂ) ^ Z u / (Z u * (Z u + 1))
  let C : ℝ := A * (1 + |t|) ^ δ * (1 + |c|⁻¹) * (1 + |c + 1|⁻¹) * x ^ c
  have hg : Integrable (fun u : ℝ => C * (1 + |u|) ^ (δ - 2)) :=
    (integrable_height_majorant hδ₁).const_mul _
  have hk : Continuous ker := by
    have hz : Continuous Z := by dsimp [Z]; fun_prop
    have hpow : Continuous (fun z : ℂ => (x : ℂ) ^ z) := by
      simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
      fun_prop
    refine (hpow.comp hz).div (hz.mul (hz.add continuous_const)) (fun u => ?_)
    apply mul_ne_zero
    · intro hu
      exact hc (by simpa [Z] using congrArg Complex.re hu)
    · intro hu
      exact hc₁ (by simpa [Z] using congrArg Complex.re hu)
  have hpoint (u : ℝ) : ‖f u * ker u‖ ≤ C * (1 + |u|) ^ (δ - 2) := by
    rw [norm_mul]
    have hbase : 0 < 1 + |u| := by positivity
    have hheight := mul_le_mul_of_nonneg_left (translated_height_power hδ t u) hA
    calc
      ‖f u‖ * ‖ker u‖ ≤
          (A * ((1 + |t|) ^ δ * (1 + |u|) ^ δ)) *
            ((1 + |c|⁻¹) * (1 + |c + 1|⁻¹) * x ^ c / (1 + |u|) ^ 2) :=
        mul_le_mul ((hfbound u).trans hheight) (shifted_kernel_majorant hx hc hc₁ u)
          (norm_nonneg _) (by positivity)
      _ = C * ((1 + |u|) ^ δ / (1 + |u|) ^ 2) := by dsimp [C]; ring
      _ = C * (1 + |u|) ^ (δ - 2) := by
        rw [Real.rpow_sub hbase, Real.rpow_two]
  have hi : Integrable (fun u => f u * ker u) :=
    hg.mono' (hf.mul hk.aestronglyMeasurable) (Filter.Eventually.of_forall hpoint)
  refine ⟨hi, ?_⟩
  change ‖∫ u : ℝ, f u * ker u‖ ≤ _
  calc
    ‖∫ u : ℝ, f u * ker u‖ ≤ ∫ u : ℝ, ‖f u * ker u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, C * (1 + |u|) ^ (δ - 2) := integral_mono hi.norm hg hpoint
    _ = _ := integral_const_mul C _

open ConjectureMachines.Semantics.Riemann.WeightedStieltjes
open scoped ArithmeticFunction.Moebius

private theorem damped_mobius_term (s z : ℂ) (n : ℕ) :
    LSeries.term (fun n : ℕ => (μ n : ℂ) / (n : ℂ) ^ s) z n =
      LSeries.term (fun n : ℕ => (μ n : ℂ)) (s + z) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn]
  rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), div_div]

private theorem mobius_series_eq_zetaInv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (μ n : ℂ)) s = zetaInv s := by
  have hs₁ : s ≠ 1 := by
    intro h
    norm_num [h] at hs
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  change riemannZeta s * LSeries (fun n : ℕ => (μ n : ℂ)) s = 1 at h
  rw [zetaInv, ite_eq_right hs₁, ← one_div]
  apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)).2
  rw [mul_comm]
  exact h

private theorem damped_riesz_on_two {x : ℝ} {s : ℂ} (hx : 0 < x) (hs : 0 < s.re) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℂ) / (n : ℂ) ^ s) * ((x : ℂ) - (n : ℂ))) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ,
        zetaInv (s + (2 + (u : ℂ) * I)) * smoothedPerronKernel x (2 + (u : ℂ) * I) := by
  let f (n : ℕ) : ℂ := (μ n : ℂ) / (n : ℂ) ^ s
  have hsum0 : LSeriesSummable (fun n : ℕ => (μ n : ℂ)) (s + 2) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simp; linarith)
  have hsum : LSeriesSummable f (2 : ℂ) := by
    unfold LSeriesSummable at hsum0 ⊢
    exact hsum0.congr (fun n => (damped_mobius_term s 2 n).symm)
  have hseries (u : ℝ) :
      LSeries f (2 + (u : ℂ) * I) = zetaInv (s + (2 + (u : ℂ) * I)) := by
    unfold LSeries
    simp only [f, damped_mobius_term]
    exact mobius_series_eq_zetaInv (by simp; linarith)
  simpa only [Complex.ofReal_ofNat, hseries, f] using
    smoothed_perron_LSeries hx (show (0 : ℝ) < 2 by norm_num) hsum

open Set Filter
open scoped Topology

private theorem rect_div_residue_at_zero {F : ℂ → ℂ} {U : Set ℂ} {c₁ c₂ T : ℝ}
    (hU : IsOpen U) (hzero : (0 : ℂ) ∈ U)
    (hF : DifferentiableOn ℂ F U) (hrect : closedRect c₁ c₂ T ⊆ U)
    (hc₁ : c₁ < 0) (hc₂ : 0 < c₂) (hT : 0 < T) :
    rectBoundaryIntegral (fun z => F z / z) c₁ c₂ T = 2 * Real.pi * I * F 0 := by
  have hd := (Complex.differentiableOn_dslope (hU.mem_nhds hzero)).mpr hF
  have hP : ∀ p ∈ ({0} : Finset ℂ), p ∈ openRect c₁ c₂ T := by
    intro p hp
    obtain rfl : p = 0 := by simpa using hp
    simpa using And.intro ⟨hc₁, hc₂⟩ (And.intro (neg_neg_of_pos hT) hT)
  have hdiff : ∀ z ∈ openRect c₁ c₂ T \ (∅ : Set ℂ), DifferentiableAt ℂ (dslope F 0) z := by
    intro z hz
    have hclosed : z ∈ closedRect c₁ c₂ T :=
      ⟨⟨hz.1.1.1.le, hz.1.1.2.le⟩, ⟨hz.1.2.1.le, hz.1.2.2.le⟩⟩
    have hu := hrect hclosed
    exact (hd z hu).differentiableAt (hU.mem_nhds hu)
  have hform : ∀ z ∈ closedRect c₁ c₂ T \ (({0} : Finset ℂ) : Set ℂ),
      F z / z = dslope F 0 z + ∑ p ∈ ({0} : Finset ℂ), F p / (z - p) := by
    intro z hz
    have hne : z ≠ 0 := by simpa using hz.2
    rw [dslope_of_ne _ hne, slope_def_field]
    simp only [sub_zero, Finset.sum_singleton]
    ring
  simpa only [Finset.sum_singleton] using
    rectBoundaryIntegral_eq_sum_residues_off_countable (hc₁.le.trans hc₂.le) hT.le
      Set.countable_empty hP (hd.continuousOn.mono hrect) hdiff hform

private theorem integral_div_shift_at_zero {F : ℂ → ℂ} {U : Set ℂ} {c₁ c₂ : ℝ}
    (hU : IsOpen U) (hzero : (0 : ℂ) ∈ U)
    (hF : DifferentiableOn ℂ F U)
    (hstrip : ∀ z : ℂ, z.re ∈ Set.Icc c₁ c₂ → z ∈ U)
    (hc₁ : c₁ < 0) (hc₂ : 0 < c₂)
    (hleft : Integrable (fun t : ℝ => F ((c₁ : ℂ) + (t : ℂ) * I) / ((c₁ : ℂ) + (t : ℂ) * I)))
    (hright : Integrable (fun t : ℝ => F ((c₂ : ℂ) + (t : ℂ) * I) / ((c₂ : ℂ) + (t : ℂ) * I)))
    {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (htop : ∀ᶠ T : ℝ in atTop, ∀ c ∈ Set.Icc c₁ c₂,
      ‖F ((c : ℂ) + (T : ℂ) * I) / ((c : ℂ) + (T : ℂ) * I)‖ ≤ B T)
    (hbot : ∀ᶠ T : ℝ in atTop, ∀ c ∈ Set.Icc c₁ c₂,
      ‖F ((c : ℂ) + ((-T : ℝ) : ℂ) * I) / ((c : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B T) :
    (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F ((c₂ : ℂ) + (t : ℂ) * I) / ((c₂ : ℂ) + (t : ℂ) * I)) =
      F 0 + (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ,
        F ((c₁ : ℂ) + (t : ℂ) * I) / ((c₁ : ℂ) + (t : ℂ) * I)) := by
  let f (z : ℂ) := F z / z
  have hc : c₁ ≤ c₂ := hc₁.le.trans hc₂.le
  have hlimL := intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id
  have hlimR := intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id
  have hlimH (sign : ℝ) (hside : ∀ᶠ T : ℝ in atTop, ∀ c ∈ Set.Icc c₁ c₂,
      ‖f ((c : ℂ) + ((sign * T : ℝ) : ℂ) * I)‖ ≤ B T) :
      Tendsto (fun T : ℝ => ∫ c in c₁..c₂, f ((c : ℂ) + ((sign * T : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hB.mul_const |c₂ - c₁|)
    filter_upwards [hside] with T hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro c hmem
    exact hT c (by simpa only [uIcc_of_le hc] using uIoc_subset_uIcc hmem)
  have htop₀ := hlimH 1 (by simpa only [one_mul, f] using htop)
  have hbot₀ := hlimH (-1) (by simpa only [neg_one_mul, f] using hbot)
  have hlimA := hlimR.const_mul (2 * (Real.pi : ℂ))⁻¹
  have hlimB := ((tendsto_const_nhds (x := F 0)).add
    (hlimL.const_mul (2 * (Real.pi : ℂ))⁻¹)).add
      (htop₀.const_mul (2 * (Real.pi : ℂ) * I)⁻¹) |>.sub
      (hbot₀.const_mul (2 * (Real.pi : ℂ) * I)⁻¹)
  have hlimB' : Tendsto
      (fun T : ℝ => (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T)..T, f ((c₂ : ℂ) + (t : ℂ) * I)))
      atTop (𝓝 (F 0 + (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, f ((c₁ : ℂ) + (t : ℂ) * I)))) := by
    apply (by simpa only [f, ofReal_mul, ofReal_one, ofReal_neg, one_mul, neg_mul,
      mul_zero, add_zero, sub_zero] using hlimB : Tendsto _ _ _).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hres := rect_div_residue_at_zero hU hzero hF (fun z hz => hstrip z hz.1) hc₁ hc₂ hT
    have h := right_vertical_integral_eq_rectBoundaryIntegral_add f c₁ c₂ T
    rw [show rectBoundaryIntegral f c₁ c₂ T = 2 * Real.pi * I * F 0 from hres,
      inv_two_pi_I_mul_two_pi_I_mul] at h
    exact h.symm
  exact tendsto_nhds_unique hlimA hlimB'

private theorem horizontal_kernel_majorant {x c : ℝ} (hx : 1 ≤ x) (hc : c ≤ 2)
    {u : ℝ} (hu : 1 ≤ |u|) :
    ‖(x : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) /
      (((c : ℂ) + (u : ℂ) * I) * ((c : ℂ) + (u : ℂ) * I + 1))‖ ≤
        4 * x ^ (2 : ℝ) / (1 + |u|) ^ 2 := by
  let z : ℂ := (c : ℂ) + (u : ℂ) * I
  have hxpos : 0 < x := by linarith
  have hleft : |u| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have hright : |u| ≤ ‖z + 1‖ := by simpa [z] using Complex.abs_im_le_norm (z + 1)
  have hZ : 0 < ‖z‖ := by linarith
  have hZ₁ : 0 < ‖z + 1‖ := by linarith
  have hbase : 0 < 1 + |u| := by positivity
  have hden : (1 + |u|) ^ 2 ≤ 4 * (‖z‖ * ‖z + 1‖) := by
    calc
      (1 + |u|) ^ 2 = (1 + |u|) * (1 + |u|) := sq _
      _ ≤ (2 * ‖z‖) * (2 * ‖z + 1‖) :=
        mul_le_mul (by linarith) (by linarith) hbase.le (by positivity)
      _ = _ := by ring
  have hnum : x ^ c ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hc
  change ‖(x : ℂ) ^ z / (z * (z + 1))‖ ≤ _
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, show z.re = c by simp [z]]
  apply (div_le_div_iff₀ (mul_pos hZ hZ₁) (sq_pos_of_pos hbase)).mpr
  calc
    x ^ c * (1 + |u|) ^ 2 ≤ x ^ (2 : ℝ) * (1 + |u|) ^ 2 :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ x ^ (2 : ℝ) * (4 * (‖z‖ * ‖z + 1‖)) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = _ := by ring

private theorem damped_riesz_normalized_on_two {x : ℝ} {s : ℂ} (hx : 0 < x) (hs : 0 < s.re) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℂ) / (n : ℂ) ^ s) * (1 - (n : ℂ) / (x : ℂ))) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ,
        zetaInv (s + (2 + (u : ℂ) * I)) *
          ((x : ℂ) ^ (2 + (u : ℂ) * I) / ((2 + (u : ℂ) * I) * (2 + (u : ℂ) * I + 1))) := by
  have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h := congrArg (fun w : ℂ => (x : ℂ)⁻¹ * w) (damped_riesz_on_two hx hs)
  change (x : ℂ)⁻¹ * _ = (x : ℂ)⁻¹ * _ at h
  rw [Finset.mul_sum, mul_left_comm ((x : ℂ)⁻¹), ← integral_const_mul] at h
  have hfinite (n : ℕ) :
      (x : ℂ)⁻¹ * (((μ n : ℂ) / (n : ℂ) ^ s) * ((x : ℂ) - (n : ℂ))) =
        ((μ n : ℂ) / (n : ℂ) ^ s) * (1 - (n : ℂ) / (x : ℂ)) := by
    field_simp [hx₀]
  have hkernel (u : ℝ) :
      (x : ℂ)⁻¹ * (zetaInv (s + (2 + (u : ℂ) * I)) *
        smoothedPerronKernel x (2 + (u : ℂ) * I)) =
      zetaInv (s + (2 + (u : ℂ) * I)) *
        ((x : ℂ) ^ (2 + (u : ℂ) * I) / ((2 + (u : ℂ) * I) * (2 + (u : ℂ) * I + 1))) := by
    unfold smoothedPerronKernel
    rw [Complex.cpow_add _ _ hx₀, Complex.cpow_one]
    field_simp [hx₀]
  simpa only [hfinite, hkernel] using h

/-- On a line with positive distance from the critical line, a first-order Riesz cutoff
approximates the reciprocal zeta function with a uniform joint cutoff and height bound. -/
theorem weighted_mobius_error
    (hzero : ∀ w : ℂ, 1 / 2 < w.re → w ≠ 1 → riemannZeta w ≠ 0)
    {e b δ : ℝ} (he : 0 < e) (hemax : e < 1 / 2)
    (hb : 0 < b) (hbe : b < e) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x →
      let s : ℂ := ((1 / 2 + e : ℝ) : ℂ) + (t : ℂ) * I
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℂ) / (n : ℂ) ^ s) *
        (1 - (n : ℂ) / (x : ℂ))) - (riemannZeta s)⁻¹‖ ≤
        C * x ^ (-b) * (1 + |t|) ^ δ := by
  let a : ℝ := min δ (1 / 2)
  have ha : 0 < a := lt_min hδ (by norm_num)
  have ha₁ : a < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  let c : ℝ := -b
  have hc : c < 0 := by dsimp [c]; linarith
  have hc₁ : -1 < c := by dsimp [c]; linarith
  have hc1ne : c + 1 ≠ 0 := by linarith
  obtain ⟨A, hA, hAinv⟩ := inv_zeta_isBigO_im_of_zero_free
    (θ := (1 / 2 : ℝ)) le_rfl (by norm_num) hzero
    (σ₀ := 1 / 2 + e + c) (by dsimp [c]; linarith) ha
  let J : ℝ := ∫ u : ℝ, (1 + |u|) ^ (a - 2)
  let C : ℝ := (2 * Real.pi)⁻¹ * A * (1 + |c|⁻¹) * (1 + |c + 1|⁻¹) * (1 + J)
  have hJ : 0 ≤ J := integral_nonneg (fun _ => by positivity)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x t hx
  dsimp only
  let s : ℂ := ((1 / 2 + e : ℝ) : ℂ) + (t : ℂ) * I
  let Z (b u : ℝ) : ℂ := (b : ℂ) + (u : ℂ) * I
  let k (z : ℂ) : ℂ := (x : ℂ) ^ z / (z * (z + 1))
  let F (z : ℂ) : ℂ := zetaInv (s + z) * (x : ℂ) ^ z / (z + 1)
  let U : Set ℂ := {z : ℂ | 1 / 2 < (s + z).re ∧ -1 < z.re}
  have hxpos : 0 < x := by linarith
  have hRe : s.re = 1 / 2 + e := by simp [s]
  have hIm : s.im = t := by simp [s]
  have hspos : 0 < s.re := by rw [hRe]; linarith only [he]
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.add continuous_id))).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hzU (z : ℂ) (hz : c ≤ z.re) : z ∈ U := by
    change 1 / 2 < (s + z).re ∧ -1 < z.re
    rw [Complex.add_re, hRe]
    exact ⟨by dsimp [c] at hz; linarith, hc₁.trans_le hz⟩
  have hzeroU : (0 : ℂ) ∈ U := hzU 0 (by simpa using hc.le)
  have hDiffInv : DifferentiableOn ℂ (fun z => zetaInv (s + z)) U := by
    refine (differentiableOn_zetaInv_of_zero_free hzero).comp
      ((differentiableOn_const s).add differentiableOn_id) (fun z hz => ?_)
    exact hz.1
  have hDiffPow : Differentiable ℂ (fun z : ℂ => (x : ℂ) ^ z) :=
    fun z => differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hxpos.ne'))
  have hF : DifferentiableOn ℂ F U := by
    refine (hDiffInv.mul hDiffPow.differentiableOn).div
      (differentiableOn_id.add (differentiableOn_const (1 : ℂ))) (fun z hz => ?_)
    intro hEq
    have h := congrArg Complex.re hEq
    simp at h
    have hd := hz.2
    linarith
  have hident (z : ℂ) : F z / z = zetaInv (s + z) * k z := by
    dsimp [F, k]
    rw [div_div, mul_comm (z + 1), mul_div_assoc]
  have hnormInv (b : ℝ) (hb : c ≤ b) (u : ℝ) :
      ‖zetaInv (s + Z b u)‖ ≤ A * (1 + |t + u|) ^ a := by
    have hu : 1 / 2 + e + c ≤ (s + Z b u).re := by
      simp [Z, Complex.add_re, hRe]
      linarith
    simpa [Z, Complex.add_im, hIm] using hAinv _ hu
  have hVertical (b : ℝ) (hb : c ≤ b) (hb0 : b ≠ 0) (hb1 : b + 1 ≠ 0) :
      Integrable (fun u : ℝ => F (Z b u) / Z b u) ∧
      ‖∫ u : ℝ, F (Z b u) / Z b u‖ ≤
        A * (1 + |t|) ^ a * (1 + |b|⁻¹) * (1 + |b + 1|⁻¹) * x ^ b * J := by
    have hZ : Continuous (Z b) := by dsimp [Z]; fun_prop
    have hMaps : MapsTo (Z b) Set.univ U := fun u _ => hzU _ (by simpa [Z] using hb)
    have hf : Continuous (fun u => zetaInv (s + Z b u)) :=
      hDiffInv.continuousOn.comp_continuous hZ (fun u => hMaps (Set.mem_univ u))
    simpa only [hident, Z, k, J] using
      shifted_kernel_integral_bound hxpos hb0 hb1 ha.le ha₁
        hf.aestronglyMeasurable (hnormInv b hb) hA.le
  have hHorizontal (b : ℝ) (hb : b ∈ Set.Icc c 2) (u : ℝ) (hu : 1 ≤ |u|) :
      ‖F (Z b u) / Z b u‖ ≤
        (A * (1 + |t|) ^ a * (4 * x ^ (2 : ℝ))) * (1 + |u|) ^ (a - 2) := by
    rw [hident, norm_mul]
    have hh := mul_le_mul_of_nonneg_left (translated_height_power ha.le t u) hA.le
    have hp := (hnormInv b hb.1 u).trans hh
    have hbase : 0 < 1 + |u| := by positivity
    calc
      ‖zetaInv (s + Z b u)‖ * ‖k (Z b u)‖ ≤
          (A * ((1 + |t|) ^ a * (1 + |u|) ^ a)) *
            (4 * x ^ (2 : ℝ) / (1 + |u|) ^ 2) :=
        mul_le_mul hp (horizontal_kernel_majorant (by linarith) hb.2 hu)
          (norm_nonneg _) (by positivity)
      _ = (A * (1 + |t|) ^ a * (4 * x ^ (2 : ℝ))) * ((1 + |u|) ^ a / (1 + |u|) ^ 2) := by ring
      _ = _ := by
        rw [Real.rpow_sub hbase, Real.rpow_two (1 + |u|)]
  let B (u : ℝ) := (A * (1 + |t|) ^ a * (4 * x ^ (2 : ℝ))) * (1 + |u|) ^ (a - 2)
  have hbaseTop : Tendsto (fun u : ℝ => 1 + |u|) atTop atTop :=
    tendsto_atTop_mono (fun u => by simpa only [id_eq] using (show u ≤ 1 + |u| by linarith [le_abs_self u])) tendsto_id
  have hB : Tendsto B atTop (𝓝 0) := by
    have hdec := (tendsto_rpow_neg_atTop (show 0 < 2 - a by linarith)).comp hbaseTop
    simpa only [Function.comp_def, neg_sub, B, mul_zero] using
      hdec.const_mul (A * (1 + |t|) ^ a * (4 * x ^ (2 : ℝ)))
  have htop : ∀ᶠ u : ℝ in atTop, ∀ b ∈ Set.Icc c 2, ‖F (Z b u) / Z b u‖ ≤ B u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu b hb
    exact hHorizontal b hb u (hu.trans (le_abs_self u))
  have hbot : ∀ᶠ u : ℝ in atTop, ∀ b ∈ Set.Icc c 2, ‖F (Z b (-u)) / Z b (-u)‖ ≤ B u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu b hb
    simpa only [B, abs_neg] using
      hHorizontal b hb (-u) (by simpa only [abs_neg] using hu.trans (le_abs_self u))
  have hleft := hVertical c le_rfl hc.ne hc1ne
  have hright := hVertical 2 (by linarith) (by norm_num) (by norm_num)
  have hshift := integral_div_shift_at_zero hU hzeroU hF (fun z hz => hzU z hz.1)
    hc (by norm_num : (0 : ℝ) < 2) hleft.1 hright.1 hB htop hbot
  have hsone : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hRe
    linarith
  have hFzero : F 0 = (riemannZeta s)⁻¹ := by
    simp [F, zetaInv, hsone]
  change ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℂ) / (n : ℂ) ^ s) *
    (1 - (n : ℂ) / (x : ℂ))) - (riemannZeta s)⁻¹‖ ≤ _
  rw [damped_riesz_normalized_on_two hxpos hspos]
  have hshift' : (2 * (Real.pi : ℂ))⁻¹ * (∫ u : ℝ, zetaInv (s + Z 2 u) * k (Z 2 u)) =
      (riemannZeta s)⁻¹ + (2 * (Real.pi : ℂ))⁻¹ * (∫ u : ℝ, F (Z c u) / Z c u) := by
    have hs' := hshift
    change (2 * (Real.pi : ℂ))⁻¹ * (∫ u : ℝ, F (Z 2 u) / Z 2 u) =
      F 0 + (2 * (Real.pi : ℂ))⁻¹ * (∫ u : ℝ, F (Z c u) / Z c u) at hs'
    rw [hFzero] at hs'
    simpa only [hident] using hs'
  change ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ u : ℝ, zetaInv (s + Z 2 u) * k (Z 2 u)) -
      (riemannZeta s)⁻¹‖ ≤ _
  rw [hshift', add_sub_cancel_left, norm_inv_two_pi_mul]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (A * (1 + |t|) ^ a * (1 + |c|⁻¹) * (1 + |c + 1|⁻¹) * x ^ c * J) :=
      mul_le_mul_of_nonneg_left hleft.2 (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (A * (1 + |t|) ^ a * (1 + |c|⁻¹) * (1 + |c + 1|⁻¹) * x ^ c * (1 + J)) := by
      gcongr
      linarith
    _ = C * x ^ (-b) * (1 + |t|) ^ a := by
      change _ = C * x ^ c * (1 + |t|) ^ a
      dsimp [C]
      ring
    _ ≤ C * x ^ (-b) * (1 + |t|) ^ δ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (min_le_left _ _)

end D5.S3.Weil.Analytic.NymanDampedMobiusRiesz
