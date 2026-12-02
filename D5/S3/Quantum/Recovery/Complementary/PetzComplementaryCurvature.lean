/- GID: D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Log.Deriv]
   utility: none
   digest: Sharp scalar and finite matrix comparisons of BKM, SLD and RLD curvatures. -/

import D5.S3.Quantum.Recovery.BKMSpectralVariance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import D5.S3.Quantum.Information.SLDSpectralEnergy

/-! # Sharp comparison of finite BKM, SLD and RLD curvatures -/

noncomputable section

open scoped BigOperators
open D5.S3.Quantum.Recovery.BKMSpectralVariance
  (logMean logMean_self logMean_mul_logRatio)

namespace D5.S3.Quantum.Recovery.Complementary.PetzComplementaryCurvature

/-- The entropy Hessian coefficient in the existing BKM coordinates. -/
def bkmCoeff (a b : ℝ) : ℝ := (logMean a b)⁻¹

/-- The symmetric logarithmic derivative coefficient. -/
def sldCoeff (a b : ℝ) : ℝ := 2 / (a + b)

/-- The symmetrized right logarithmic derivative coefficient. -/
def rldCoeff (a b : ℝ) : ℝ := (a + b) / (2 * a * b)

private theorem bkm_coeff_self {a : ℝ} (ha : 0 < a) : bkmCoeff a a = a⁻¹ := by
  rw [bkmCoeff, logMean_self ha]

private theorem bkm_coeff_eq_divided_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) : bkmCoeff a b = (Real.log a - Real.log b) / (a - b) := by
  have hd := sub_ne_zero.mpr hab
  have h := logMean_mul_logRatio ha hb
  rw [Real.log_div ha.ne' hb.ne'] at h
  have hmean : logMean a b ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact hd h.symm
  apply (eq_div_iff hd).2
  unfold bkmCoeff
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hmean, one_mul]

private theorem sq_lt_one_of_abs_lt_one {u : ℝ} (hu : |u| < 1) : u ^ 2 < 1 := by
  have h : |u| ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).2 hu
  simpa only [sq_abs, one_pow] using h

private theorem hasSum_atanh_div {u : ℝ} (hu : |u| < 1) (hu0 : u ≠ 0) :
    HasSum (fun n : ℕ => (u ^ 2) ^ n / (2 * (n : ℝ) + 1))
      ((Real.log (1 + u) - Real.log (1 - u)) / (2 * u)) := by
  convert (Real.hasSum_log_sub_log_of_abs_lt_one hu).mul_left ((2 * u)⁻¹) using 1
  · funext n
    rw [← pow_mul, pow_succ]
    have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hu0, hn] <;> ring
  · rw [div_eq_mul_inv, mul_comm]

/-- The quadratic term is a lower bound. Bounding every later coefficient by
`1/3` gives the geometric upper bound. Both bounds hold on the signed interval. -/
private theorem atanh_div_bounds {u : ℝ} (hu : |u| < 1) (hu0 : u ≠ 0) :
    1 + u ^ 2 / 3 ≤ (Real.log (1 + u) - Real.log (1 - u)) / (2 * u) ∧
      (Real.log (1 + u) - Real.log (1 - u)) / (2 * u) ≤
        1 + u ^ 2 / (3 * (1 - u ^ 2)) := by
  let f : ℕ → ℝ := fun n => (u ^ 2) ^ n / (2 * (n : ℝ) + 1)
  have hf : HasSum f ((Real.log (1 + u) - Real.log (1 - u)) / (2 * u)) :=
    hasSum_atanh_div hu hu0
  have hg : HasSum (fun n : ℕ => (u ^ 2) ^ n) (1 - u ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg u) (sq_lt_one_of_abs_lt_one hu)
  constructor
  · have h := hf.summable.sum_le_tsum (Finset.range 2)
      (fun n _ => show 0 ≤ f n from by dsimp [f]; positivity)
    rw [hf.tsum_eq] at h
    norm_num [f, Finset.sum_range_succ] at h ⊢
    exact h
  · have htail := (hasSum_nat_add_iff' 1 (f := f)).2 hf
    have hmajor := hg.mul_left (u ^ 2 / 3)
    have hle := htail.summable.tsum_le_tsum
      (fun n => show f (n + 1) ≤ (u ^ 2 / 3) * (u ^ 2) ^ n from by
        have hn : (3 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) n]
        calc
          f (n + 1) ≤ (u ^ 2) ^ (n + 1) / 3 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hn
          _ = _ := by rw [pow_succ]; ring)
      hmajor.summable
    rw [htail.tsum_eq, hmajor.tsum_eq] at hle
    have ht : (u ^ 2 / 3) * (1 - u ^ 2)⁻¹ = u ^ 2 / (3 * (1 - u ^ 2)) := by
      field_simp [(sub_pos.mpr (sq_lt_one_of_abs_lt_one hu)).ne']
    rw [ht] at hle
    norm_num [f, Finset.sum_range_one] at hle
    linarith only [hle]

private theorem spectral_bias_abs_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |(a - b) / (a + b)| < 1 := by
  have hs := add_pos ha hb
  apply abs_lt.mpr
  exact ⟨(lt_div_iff₀ hs).2 (by linarith), (div_lt_iff₀ hs).2 (by linarith)⟩

private theorem scaled_bkm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    let u := (a - b) / (a + b)
    ((a + b) / 2) * bkmCoeff a b = (Real.log (1 + u) - Real.log (1 - u)) / (2 * u) := by
  let u := (a - b) / (a + b)
  change ((a + b) / 2) * bkmCoeff a b = (Real.log (1 + u) - Real.log (1 - u)) / (2 * u)
  have hs := add_pos ha hb
  have hu : |u| < 1 := spectral_bias_abs_lt_one ha hb
  have hp : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have hm : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hratio : (1 + u) / (1 - u) = a / b := by
    apply (div_eq_iff hm.ne').2
    dsimp only [u]
    field_simp [hs.ne', hb.ne']
    ring
  have hlog : Real.log (1 + u) - Real.log (1 - u) = Real.log a - Real.log b := by
    rw [← Real.log_div hp.ne' hm.ne', hratio, Real.log_div ha.ne' hb.ne']
  rw [bkm_coeff_eq_divided_difference ha hb hab, hlog]
  dsimp only [u]
  field_simp [hs.ne', sub_ne_zero.mpr hab]

private theorem scaled_sld {a b : ℝ} (hs : a + b ≠ 0) :
    ((a + b) / 2) * sldCoeff a b = 1 := by
  unfold sldCoeff
  field_simp [hs]

private theorem scaled_rld {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a + b) / 2) * rldCoeff a b = 1 / (1 - ((a - b) / (a + b)) ^ 2) := by
  have hs := (add_pos ha hb).ne'
  have hsplit : 1 - ((a - b) / (a + b)) ^ 2 = (4 * a * b) / (a + b) ^ 2 := by
    field_simp [hs]
    ring
  rw [hsplit]
  unfold rldCoeff
  field_simp [ha.ne', hb.ne', hs]
  ring

/-- The all-positive comparison, including coincident eigenvalues. -/
theorem bkm_le_rld_third_add_sld {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bkmCoeff a b ≤ rldCoeff a b / 3 + 2 * sldCoeff a b / 3 := by
  by_cases hab : a = b
  · subst b
    rw [bkm_coeff_self ha]
    unfold rldCoeff sldCoeff
    have hs := (add_pos ha ha).ne'
    apply le_of_eq
    field_simp [ha.ne', hs]
    ring
  · let u := (a - b) / (a + b)
    have hs := add_pos ha hb
    have hu : |u| < 1 := spectral_bias_abs_lt_one ha hb
    have hu0 : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) hs.ne'
    have hden : 0 < 1 - u ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hu)
    apply le_of_mul_le_mul_left _ (show 0 < (a + b) / 2 by positivity)
    calc
      ((a + b) / 2) * bkmCoeff a b =
          (Real.log (1 + u) - Real.log (1 - u)) / (2 * u) := scaled_bkm ha hb hab
      _ ≤ 1 + u ^ 2 / (3 * (1 - u ^ 2)) := (atanh_div_bounds hu hu0).2
      _ = (1 / (1 - u ^ 2)) / 3 + 2 * (1 : ℝ) / 3 := by
        field_simp [hden.ne']
        ring
      _ = ((a + b) / 2) * (rldCoeff a b / 3 + 2 * sldCoeff a b / 3) := by
        have hR : ((a + b) / 2) * rldCoeff a b = 1 / (1 - u ^ 2) := scaled_rld ha hb
        calc
          _ = (((a + b) / 2) * rldCoeff a b) / 3 +
              2 * (((a + b) / 2) * sldCoeff a b) / 3 := by rw [hR, scaled_sld hs.ne']
          _ = _ := by ring

/-- Every coefficient below one third fails for positive eigenvalues of sum two. -/
theorem exists_scalar_counterexample_of_lt_third {c : ℝ} (hc : c < 1 / 3) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 2 ∧
      c * rldCoeff a b + (1 - c) * sldCoeff a b < bkmCoeff a b := by
  let u : ℝ := min (1 / 2) ((1 - 3 * c) / 2)
  have hu0 : 0 < u := lt_min (by norm_num) (by linarith)
  have huhalf : u ≤ 1 / 2 := min_le_left _ _
  have hub : u ≤ (1 - 3 * c) / 2 := min_le_right _ _
  have hu1 : u < 1 := by linarith
  have hu : |u| < 1 := by simpa [abs_of_pos hu0] using hu1
  have hden : 0 < 1 - u ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hu)
  have huu : u ^ 2 ≤ u := by
    nlinarith only [mul_nonneg hu0.le (sub_nonneg.mpr hu1.le)]
  have hc' : c / (1 - u ^ 2) < 1 / 3 := (div_lt_iff₀ hden).2 (by linarith)
  let a := 1 + u
  let b := 1 - u
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a ≠ b := by intro h; dsimp [a, b] at h; linarith
  have hs : a + b = 2 := by dsimp [a, b]; ring
  have hscale : (a + b) / 2 = 1 := by rw [hs]; norm_num
  have hu_eq : (a - b) / (a + b) = u := by
    rw [hs]
    dsimp only [a, b]
    ring
  have hB := scaled_bkm ha hb hab
  dsimp only at hB
  rw [hu_eq, hscale, one_mul] at hB
  have hR := scaled_rld ha hb
  rw [hu_eq, hscale, one_mul] at hR
  have hS := scaled_sld (add_pos ha hb).ne'
  rw [hscale, one_mul] at hS
  refine ⟨a, b, ha, hb, hs, ?_⟩
  rw [hR, hS, hB]
  calc
    c * (1 / (1 - u ^ 2)) + (1 - c) * 1 =
        1 + (c / (1 - u ^ 2)) * u ^ 2 := by field_simp [hden.ne'] <;> ring
    _ < 1 + (1 / 3 : ℝ) * u ^ 2 :=
      by linarith only [mul_lt_mul_of_pos_right hc' (sq_pos_of_ne_zero hu0.ne')]
    _ = 1 + u ^ 2 / 3 := by ring
    _ ≤ _ := (atanh_div_bounds hu hu0.ne').1

section Spectral

open scoped ComplexOrder
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (spectralQFI)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form obtained by applying a real spectral weight to each matrix
entry in the eigenbasis of the positive definite reference. -/
def spectralForm (coeff : ℝ → ℝ → ℝ) (ρ B : Matrix ι ι ℂ) (hρ : ρ.PosDef) : ℝ :=
  let U := hρ.isHermitian.eigenvectorUnitary
  let M := star (U : Matrix ι ι ℂ) * B * U
  let w := hρ.isHermitian.eigenvalues
  ∑ i, ∑ j, coeff (w i) (w j) * Complex.normSq (M i j)

private theorem spectralForm_sld (ρ B : Matrix ι ι ℂ) (hρ : ρ.PosDef) :
    spectralForm sldCoeff ρ B hρ = spectralQFI ρ B hρ.posSemidef := by
  simp only [spectralForm, sldCoeff, spectralQFI, div_mul_eq_mul_div, mul_comm (Complex.normSq _)]

/-- For a positive definite reference, the BKM curvature is bounded by the
symmetrized RLD quadratic form and the existing SLD spectral energy. -/
theorem spectral_bkm_le_rld_third_add_sld (ρ B : Matrix ι ι ℂ) (hρ : ρ.PosDef) :
    spectralForm bkmCoeff ρ B hρ ≤
      spectralForm rldCoeff ρ B hρ / 3 + 2 * spectralQFI ρ B hρ.posSemidef / 3 := by
  rw [← spectralForm_sld ρ B hρ]
  let U : Matrix ι ι ℂ := hρ.isHermitian.eigenvectorUnitary
  let M := star U * B * U
  let w := hρ.isHermitian.eigenvalues
  unfold spectralForm
  change ∑ i, ∑ j, bkmCoeff (w i) (w j) * Complex.normSq (M i j) ≤
    (∑ i, ∑ j, rldCoeff (w i) (w j) * Complex.normSq (M i j)) / 3 +
      2 * (∑ i, ∑ j, sldCoeff (w i) (w j) * Complex.normSq (M i j)) / 3
  calc
    _ ≤ ∑ i, ∑ j, (rldCoeff (w i) (w j) / 3 + 2 * sldCoeff (w i) (w j) / 3) *
        Complex.normSq (M i j) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right
          (bkm_le_rld_third_add_sld (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j))
          (Complex.normSq_nonneg _)
    _ = _ := by
      have expand (i j : ι) :
          (rldCoeff (w i) (w j) / 3 + 2 * sldCoeff (w i) (w j) / 3) *
              Complex.normSq (M i j) =
            (1 / 3 : ℝ) * (rldCoeff (w i) (w j) * Complex.normSq (M i j)) +
            (2 / 3 : ℝ) * (sldCoeff (w i) (w j) * Complex.normSq (M i j)) := by ring
      simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- The BKM gap controls two thirds of the SLD gap whenever the classical
second moment dominates the symmetrized RLD form. -/
theorem spectral_sld_gap_le_bkm_gap (ρ B : Matrix ι ι ℂ) (hρ : ρ.PosDef) (C : ℝ)
    (hC : spectralForm rldCoeff ρ B hρ ≤ C) :
    (2 / 3 : ℝ) * (C - spectralQFI ρ B hρ.posSemidef) ≤
      C - spectralForm bkmCoeff ρ B hρ := by
  linarith only [spectral_bkm_le_rld_third_add_sld ρ B hρ, hC]

end Spectral

end D5.S3.Quantum.Recovery.Complementary.PetzComplementaryCurvature
