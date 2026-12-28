/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/SelbergGaussianMean
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg Gaussian Mean. -/

-- Copyright 2026 Steve Hubbard. SPDX-License-Identifier: Apache-2.0
-- Modified port of GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/Gallagher/GaussMV.lean
--   PNTPort/Selberg/Weighted.lean
-- Modified by writing multiplicities directly and allowing zero Schur weights.
-- License and notice: docs/reports/third-party/goldbach-lean/.
module

public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergZeros
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval

/-!
Gaussian Fourier and finite quadratic estimates adapted from Steve Hubbard's GoldbachLean
(Copyright 2026 Steve Hubbard, Apache-2.0), commit 05fe86a4649a4bb2728244a8805ec6bbc822d250.
Under `entries/languascozaccagnini2012/LeanLab/PNTPort/`, the origins are
`Gallagher/GaussMV.lean` (`gw_eq`, `integrable_gauss_char`, `integral_gauss_char`, `norm_const`)
and `Selberg/Weighted.lean` (`gauss_mean_value_pair`, with the Schur step adapted from
`gauss_mean_value_weighted`). This version uses the existing Selberg Gaussian and writes the
multiplicity factors directly, so the Schur estimate also allows zero weights.
License and notice: docs/reports/third-party/goldbach-lean/.
-/

@[expose] public section

namespace PetojevicTamura.SelbergPort

open Complex MeasureTheory Finset
private lemma gw_eq (U k u : ℝ) : cexp (k * u * I) * (gw U u : ℂ)
    = cexp ((-1 / 2 : ℂ) * (u : ℂ) ^ 2 + (U + k * I) * u + (-(U : ℂ) ^ 2 / 2)) := by
  unfold gw
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma integrable_gauss_char (U k : ℝ) :
    Integrable (fun u : ℝ => cexp (k * u * I) * (gw U u : ℂ)) := by
  simp_rw [gw_eq]
  exact integrable_cexp_quadratic' (by norm_num) _ _

/-- `∫ e^{iku} e^{-(u - U)²/2} du = (π/(1/2))^{1/2} e^{ikU - k²/2}`. -/
theorem integral_gauss_char (U k : ℝ) :
    ∫ u : ℝ, cexp (k * u * I) * (gw U u : ℂ)
      = ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) * cexp (k * U * I - (k : ℂ) ^ 2 / 2) := by
  simp_rw [gw_eq]
  rw [integral_cexp_quadratic (by norm_num)]
  rw [show -(-1 / 2 : ℂ) = 1 / 2 by ring]
  congr 2
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma norm_const : ‖((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)‖ = (2 * Real.pi) ^ (1 / 2 : ℝ) := by
  have h : ((Real.pi : ℂ) / (1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  norm_num

private theorem gauss_mean_value_pair {ι : Type*} (s : Finset ι) (a : ι → ℂ) (γ : ι → ℝ) (U : ℝ) :
    ∫ u : ℝ, ‖∑ j ∈ s, a j * cexp (γ j * u * I)‖ ^ 2 * gw U u
      ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) *
          ∑ j ∈ s, ∑ k ∈ s, ‖a j‖ * ‖a k‖ * Real.exp (-(γ j - γ k) ^ 2 / 2) := by
  set κ : ℂ := ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)
  -- expand the square and integrate term by term
  have hterm : ∀ j k : ι, ∫ u : ℝ, a j * (starRingEnd ℂ) (a k) *
      (cexp (((γ j - γ k : ℝ) : ℂ) * u * I) * (gw U u : ℂ))
      = a j * (starRingEnd ℂ) (a k) * (κ * cexp (((γ j - γ k : ℝ) : ℂ) * U * I
          - (((γ j - γ k : ℝ) : ℂ)) ^ 2 / 2)) := by
    intro j k
    rw [integral_const_mul, integral_gauss_char]
  have hint : ∀ j k : ι, Integrable (fun u : ℝ => a j * (starRingEnd ℂ) (a k) *
      (cexp (((γ j - γ k : ℝ) : ℂ) * u * I) * (gw U u : ℂ))) :=
    fun j k => (integrable_gauss_char U (γ j - γ k)).const_mul _
  have hexp : ∀ u : ℝ, ((‖∑ j ∈ s, a j * cexp (γ j * u * I)‖ ^ 2 * gw U u : ℝ) : ℂ)
      = ∑ j ∈ s, ∑ k ∈ s, a j * (starRingEnd ℂ) (a k) *
          (cexp (((γ j - γ k : ℝ) : ℂ) * u * I) * (gw U u : ℂ)) := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum,
      sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have : (starRingEnd ℂ) ((γ k : ℂ) * u * I) = -((γ k : ℂ) * u * I) := by
      simp [Complex.conj_ofReal]
    rw [this]
    have h2 : cexp (((γ j - γ k : ℝ) : ℂ) * u * I)
        = cexp ((γ j : ℂ) * u * I) * cexp (-((γ k : ℂ) * u * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2]; ring
  -- the real integral is the real part of the complex one
  have hC : ((∫ u : ℝ, ‖∑ j ∈ s, a j * cexp (γ j * u * I)‖ ^ 2 * gw U u : ℝ) : ℂ)
      = ∑ j ∈ s, ∑ k ∈ s, a j * (starRingEnd ℂ) (a k) * (κ * cexp (((γ j - γ k : ℝ) : ℂ) * U * I
          - (((γ j - γ k : ℝ) : ℂ)) ^ 2 / 2)) := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k]
    exact sum_congr rfl fun k _ => hterm j k
  have hle : (∫ u : ℝ, ‖∑ j ∈ s, a j * cexp (γ j * u * I)‖ ^ 2 * gw U u)
      ≤ ‖((∫ u : ℝ, ‖∑ j ∈ s, a j * cexp (γ j * u * I)‖ ^ 2 * gw U u : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  refine hle.trans ?_
  rw [hC]
  -- each term has norm `√(2π) ‖a j‖ ‖a k‖ e^{-(γ_j - γ_k)²/2}`
  have hnorm : ∀ j k : ι, ‖a j * (starRingEnd ℂ) (a k) * (κ * cexp (((γ j - γ k : ℝ) : ℂ) * U * I
      - (((γ j - γ k : ℝ) : ℂ)) ^ 2 / 2))‖
      = (2 * Real.pi) ^ (1 / 2 : ℝ) * (‖a j‖ * ‖a k‖ * Real.exp (-(γ j - γ k) ^ 2 / 2)) := by
    intro j k
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_const, Complex.norm_exp]
    have : (((γ j - γ k : ℝ) : ℂ) * U * I - (((γ j - γ k : ℝ) : ℂ)) ^ 2 / 2).re
        = -(γ j - γ k) ^ 2 / 2 := by
      rw [show (((γ j - γ k : ℝ) : ℂ)) ^ 2 / 2 = (((γ j - γ k) ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.sub_re, Complex.ofReal_re]
      simp
      ring
    rw [this]; ring
  calc ‖∑ j ∈ s, ∑ k ∈ s, a j * (starRingEnd ℂ) (a k) * (κ * cexp (((γ j - γ k : ℝ) : ℂ) * U * I
          - (((γ j - γ k : ℝ) : ℂ)) ^ 2 / 2))‖
      ≤ ∑ j ∈ s, ∑ k ∈ s, (2 * Real.pi) ^ (1 / 2 : ℝ) *
          (‖a j‖ * ‖a k‖ * Real.exp (-(γ j - γ k) ^ 2 / 2)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => hnorm j k))
    _ = (2 * Real.pi) ^ (1 / 2 : ℝ) *
          ∑ j ∈ s, ∑ k ∈ s, ‖a j‖ * ‖a k‖ * Real.exp (-(γ j - γ k) ^ 2 / 2) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [mul_sum]

/-- Finite Gaussian Schur estimate with nonnegative weights, including zero weights. -/
theorem gauss_mean_value_nonneg_weighted {ι : Type*} (s : Finset ι) (c : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (γ : ι → ℝ) (U : ℝ) :
    ∫ u : ℝ, ‖∑ j ∈ s, (w j : ℂ) * c j * cexp (γ j * u * I)‖ ^ 2 * gw U u
      ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) *
        ∑ j ∈ s, w j * ‖c j‖ ^ 2 * ∑ k ∈ s, w k * Real.exp (-(γ j - γ k) ^ 2 / 2) := by
  let K : ι → ι → ℝ := fun j k => w j * w k * Real.exp (-(γ j - γ k) ^ 2 / 2)
  have hK (j k : ι) : K k j = K j k := by
    dsimp [K]
    rw [mul_comm (w k) (w j), show (γ k - γ j) ^ 2 = (γ j - γ k) ^ 2 by ring]
  have hn (j : ι) (hj : j ∈ s) : ‖(w j : ℂ) * c j‖ = w j * ‖c j‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j hj)]
  refine (gauss_mean_value_pair s (fun j => (w j : ℂ) * c j) γ U).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s, (‖c j‖ * ‖c k‖) * K j k := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
      rw [hn j hj, hn k hk]
      dsimp [K]
      ring
    _ ≤ ∑ j ∈ s, ∑ k ∈ s, ((‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2) * K j k := by
      refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
      have hnonneg : 0 ≤ K j k := mul_nonneg (mul_nonneg (hw j hj) (hw k hk)) (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖c j‖ - ‖c k‖)]) hnonneg
    _ = ((∑ j ∈ s, ∑ k ∈ s, ‖c j‖ ^ 2 * K j k) +
         (∑ j ∈ s, ∑ k ∈ s, ‖c k‖ ^ 2 * K j k)) / 2 := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun k _ => by rw [div_mul_eq_mul_div, add_mul]
    _ = ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ ^ 2 * K j k := by
      have hsym : (∑ j ∈ s, ∑ k ∈ s, ‖c k‖ ^ 2 * K j k) =
          ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ ^ 2 * K j k := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hK j k]
      rw [hsym, add_self_div_two]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by dsimp [K]; ring

private theorem summable_exp_neg_abs_int :
    Summable (fun j : ℤ => Real.exp (-|(j : ℝ)| / 4)) := by
  have hgeom : Summable (fun n : ℕ => Real.exp (-(1 / 4 : ℝ)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hnat : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / 4)) := by
    convert hgeom using 1
    ext n
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using hnat

/-- Unit-window multiplicity bounds imply a logarithmic Gaussian row bound for each finite
subfamily. The intervals are open on the left and closed on the right. -/
theorem gaussianRowBound_of_localWindows {ι : Type*} (w γ : ι → ℝ) (hw : ∀ ρ, 0 ≤ w ρ)
    {A : ℝ} (hA : 0 < A)
    (localCountWindow : ∀ t : ℝ, ∀ s : Finset ι,
      (∀ ρ ∈ s, t < γ ρ ∧ γ ρ ≤ t + 1) →
      (∑ ρ ∈ s, w ρ) ≤ A * Real.log (|t| + 3)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : ℝ) (s : Finset ι),
      ∑ ρ ∈ s, w ρ * Real.exp (-(t - γ ρ) ^ 2 / 2) ≤ B * Real.log (|t| + 4) := by
  classical
  let q : ℤ → ℝ := fun j => Real.exp (-|(j : ℝ)| / 4)
  let M := ∑' j, q j
  have hM : 0 < M := by
    have h := summable_exp_neg_abs_int.sum_le_tsum ({0} : Finset ℤ)
      (fun j _ => (Real.exp_pos (-|(j : ℝ)| / 4)).le)
    exact lt_of_lt_of_le (show (0 : ℝ) < ∑ j ∈ ({0} : Finset ℤ), q j by simp [q]) h
  refine ⟨A * (4 * Real.exp 1) * M, by positivity, ?_⟩
  intro t s
  let L := Real.log (|t| + 4)
  have hL : 1 ≤ L := one_le_log_add_four (abs_nonneg t)
  have hL₀ : 0 ≤ L := by linarith
  let key : ι → ℤ := fun ρ => ⌈γ ρ - t⌉ - 1
  have hkey (ρ : ι) : t + (key ρ : ℝ) < γ ρ ∧ γ ρ ≤ t + (key ρ : ℝ) + 1 := by
    dsimp [key]
    push_cast
    constructor
    · linarith [Int.ceil_lt_add_one (γ ρ - t)]
    · linarith [Int.le_ceil (γ ρ - t)]
  have hkernel (ρ : ι) {j : ℤ} (hj : key ρ = j) :
      Real.exp (-(t - γ ρ) ^ 2 / 2) ≤ Real.exp (1 - |(j : ℝ)| / 2) := by
    obtain ⟨h₁, h₂⟩ := hkey ρ
    rw [hj] at h₁ h₂
    have hdist : |(j : ℝ) - (γ ρ - t)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |(j : ℝ)| ≤ 1 + |γ ρ - t| := by
      have h := abs_sub_le (j : ℝ) (γ ρ - t) 0
      simp only [sub_zero] at h
      linarith
    have hsquare : |γ ρ - t| ^ 2 = (γ ρ - t) ^ 2 := sq_abs _
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (|γ ρ - t| - 1 / 2)]
  have hlog (j : ℤ) : Real.log (|t + (j : ℝ)| + 3) ≤ L * (1 + |(j : ℝ)|) := by
    have harg : |t + (j : ℝ)| + 3 ≤ (|t| + 4) * (1 + |(j : ℝ)|) := by
      nlinarith [abs_add_le t (j : ℝ), abs_nonneg (j : ℝ), mul_nonneg (abs_nonneg t)
        (abs_nonneg (j : ℝ))]
    calc
      _ ≤ Real.log ((|t| + 4) * (1 + |(j : ℝ)|)) := Real.log_le_log (by positivity) harg
      _ = L + Real.log (1 + |(j : ℝ)|) := Real.log_mul (by positivity) (by positivity)
      _ ≤ L + |(j : ℝ)| := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + |(j : ℝ)| by positivity)]
      _ ≤ L * (1 + |(j : ℝ)|) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) (abs_nonneg (j : ℝ))]
  have hq (j : ℤ) :
      (1 + |(j : ℝ)|) * Real.exp (1 - |(j : ℝ)| / 2) ≤ (4 * Real.exp 1) * q j := by
    calc
      _ ≤ (4 * Real.exp (|(j : ℝ)| / 4)) * Real.exp (1 - |(j : ℝ)| / 2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (|(j : ℝ)| / 4)]) (by positivity)
      _ = (4 * Real.exp 1) * q j := by
        dsimp [q]
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hfiber (j : ℤ) :
      (∑ ρ ∈ s with key ρ = j, w ρ * Real.exp (-(t - γ ρ) ^ 2 / 2)) ≤
        (A * L * (4 * Real.exp 1)) * q j := by
    let f := s.filter fun ρ => key ρ = j
    have hcount := localCountWindow (t + (j : ℝ)) f (fun ρ hρ => by
      have hj := (mem_filter.mp hρ).2
      simpa only [hj] using hkey ρ)
    calc
      _ ≤ ∑ ρ ∈ f, w ρ * Real.exp (1 - |(j : ℝ)| / 2) :=
        sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hkernel ρ (mem_filter.mp hρ).2) (hw ρ)
      _ = (∑ ρ ∈ f, w ρ) * Real.exp (1 - |(j : ℝ)| / 2) := by rw [sum_mul]
      _ ≤ (A * (L * (1 + |(j : ℝ)|))) * Real.exp (1 - |(j : ℝ)| / 2) :=
        mul_le_mul_of_nonneg_right
          (hcount.trans (mul_le_mul_of_nonneg_left (hlog j) hA.le)) (by positivity)
      _ = (A * L) * ((1 + |(j : ℝ)|) * Real.exp (1 - |(j : ℝ)| / 2)) := by ring
      _ ≤ (A * L) * ((4 * Real.exp 1) * q j) :=
        mul_le_mul_of_nonneg_left (hq j) (mul_nonneg hA.le hL₀)
      _ = _ := by ring
  have mapsTo : ∀ ρ ∈ s, key ρ ∈ s.image key := fun ρ hρ => mem_image_of_mem key hρ
  rw [← Finset.sum_fiberwise_of_maps_to mapsTo]
  calc
    _ ≤ ∑ j ∈ s.image key, (A * L * (4 * Real.exp 1)) * q j := sum_le_sum fun j _ => hfiber j
    _ = (A * L * (4 * Real.exp 1)) * ∑ j ∈ s.image key, q j := by rw [mul_sum]
    _ ≤ (A * L * (4 * Real.exp 1)) * M :=
      mul_le_mul_of_nonneg_left
        (summable_exp_neg_abs_int.sum_le_tsum _ fun j _ => (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

/-- The finite-window interface of `Zeta23.Tail.LocalCount.window` supplies the exact
Selberg Gaussian mean bound. -/
theorem finiteZeroMeanBound_of_localWindows {A : ℝ} (hA : 1 ≤ A)
    (localCountWindow : ∀ t : ℝ, ∀ s : Finset NZs,
      (∀ ρ ∈ s, t < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ t + 1) →
      (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) ≤
        A * Real.log (|t| + 3)) :
    FiniteZeroMeanBound := by
  classical
  let w : NZs → ℝ := fun ρ => mz (ρ : ℂ)
  let γ : NZs → ℝ := fun ρ => (ρ : ℂ).im
  have hw (ρ : NZs) : 0 ≤ w ρ := mz_nonneg (ρ : ℂ)
  obtain ⟨B, hB, hrow⟩ :=
    gaussianRowBound_of_localWindows w γ hw (lt_of_lt_of_le zero_lt_one hA) localCountWindow
  refine ⟨(2 * Real.pi) ^ (1 / 2 : ℝ) * B, by positivity, ?_⟩
  intro S hS c U
  let s : Finset NZs := S.subtype NZ
  have hphase (u : ℝ) :
      (∑ ρ ∈ s, (w ρ : ℂ) * c ρ * cexp (γ ρ * u * I)) =
        ∑ ρ ∈ S, (mz ρ : ℂ) * c ρ * cexp (ρ.im * u * I) :=
    sum_subtype_of_mem (f := fun ρ => (mz ρ : ℂ) * c ρ * cexp (ρ.im * u * I)) hS
  have hcost :
      (∑ ρ ∈ s, w ρ * ‖c ρ‖ ^ 2 * Real.log (‖(ρ : ℂ)‖ + 4)) =
        ∑ ρ ∈ S, mz ρ * ‖c ρ‖ ^ 2 * Real.log (‖ρ‖ + 4) :=
    sum_subtype_of_mem (f := fun ρ => mz ρ * ‖c ρ‖ ^ 2 * Real.log (‖ρ‖ + 4)) hS
  simp_rw [← hphase, ← hcost]
  refine (gauss_mean_value_nonneg_weighted s (fun ρ => c ρ) w (fun ρ _ => hw ρ) γ U).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun ρ _ => ?_
  have hlog : Real.log (|γ ρ| + 4) ≤ Real.log (‖(ρ : ℂ)‖ + 4) :=
    Real.log_le_log (by positivity) (add_le_add_left (Complex.abs_im_le_norm (ρ : ℂ)) 4)
  have hbound := (hrow (γ ρ) s).trans (mul_le_mul_of_nonneg_left hlog hB.le)
  calc
    _ ≤ (w ρ * ‖c ρ‖ ^ 2) * (B * Real.log (‖(ρ : ℂ)‖ + 4)) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (hw ρ) (sq_nonneg _))
    _ = _ := by ring

end PetojevicTamura.SelbergPort
