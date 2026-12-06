/- GID: D5/S3/Geometry/Metric/DiskCentroid
   generality: G
   mirror-B: D5/B/S3/Geometry/Metric/DiskCentroid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Balance, mathlib/module/Mathlib.Basic.Complex.BigOperators, mathlib/module/Mathlib.Analysis.Complex.Basic]
   utility: none
   digest: Sharp selected-chord bounds relative to the arithmetic centroid of disk tuples. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Selected chords and the arithmetic centroid, with multiplicities retained. -/

open scoped BigOperators ComplexConjugate

namespace D5.Geometry.DiskCentroid

/-- The complex quadratic expression associated with a selected pair. -/
noncomputable def spectralPair (x y : ℂ) : ℂ :=
  x * conj y - (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 : ℝ) : ℂ)

/-- The dimension-dependent optimal coefficient. -/
noncomputable def coefficient (n : ℕ) : ℝ :=
  if n ≤ 6 then (n : ℝ) ^ 2 / (4 * (n - 1))
  else 4 * (n - 2 : ℝ) ^ 2 / n ^ 2

private theorem projection_bound {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (i j : ι) (hij : i ≠ j) {r : ℝ}
    (hy : ∀ k, |y k| ≤ r) (heq : y i = y j) :
    |Fintype.balance y i| ≤
      ((Fintype.card ι : ℝ) - 2) / Fintype.card ι * (r + |y i|) := by
  classical
  let s := (Finset.univ.erase i).erase j
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ.erase i : Finset ι) := by simp [hij.symm]
  have hn : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hcard : (s.card : ℝ) = (Fintype.card ι : ℝ) - 2 := by
    have hnat : s.card + 2 = Fintype.card ι := by
      dsimp [s]
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ]
      omega
    have hc : (s.card : ℝ) + 2 = Fintype.card ι := by exact_mod_cast hnat
    linarith
  have hsum : ∑ k, y k = 2 * y i + ∑ k ∈ s, y k := by
    have h₁ := Finset.sum_erase_add (s := Finset.univ) y hi
    have h₂ := Finset.sum_erase_add (s := Finset.univ.erase i) y hj
    dsimp [s]
    linarith
  have hs : |∑ k ∈ s, y k| ≤ ((Fintype.card ι : ℝ) - 2) * r := by
    calc
      |∑ k ∈ s, y k| ≤ ∑ k ∈ s, |y k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ s, r := Finset.sum_le_sum (fun k _ => hy k)
      _ = _ := by simp [hcard]
  have hn2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := by
    have hc : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  rw [Fintype.balance_apply, Fintype.expect_eq_sum_div_card, hsum]
  have hid : y i - (2 * y i + ∑ k ∈ s, y k) / Fintype.card ι =
      (((Fintype.card ι : ℝ) - 2) * y i - ∑ k ∈ s, y k) / Fintype.card ι := by
    field_simp
    <;> ring
  rw [hid, abs_div, abs_of_pos hn0]
  apply (div_le_iff₀ hn0).mpr
  calc
    |((Fintype.card ι : ℝ) - 2) * y i - ∑ k ∈ s, y k| ≤
        |((Fintype.card ι : ℝ) - 2) * y i| + |∑ k ∈ s, y k| := abs_sub _ _
    _ ≤ ((Fintype.card ι : ℝ) - 2) * |y i| +
        ((Fintype.card ι : ℝ) - 2) * r := by
      rw [abs_mul, abs_of_nonneg hn2]
      exact add_le_add_left hs _
    _ = _ := by field_simp; ring

private theorem pair_coordinates (x y : ℂ) (h : x.im = y.im) :
    ‖spectralPair x y‖ ^ 2 =
      ‖x - y‖ ^ 2 * (((x.re - y.re) / 2) ^ 2 + x.im ^ 2) := by
  simp only [spectralPair, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [h]
  ring

private theorem quadratic_small {k r t : ℝ} (hk : k ^ 2 < 1) :
    r ^ 2 - t ^ 2 + k ^ 2 * (r + t) ^ 2 ≤ r ^ 2 / (1 - k ^ 2) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - k ^ 2)).mpr
  nlinarith [sq_nonneg ((1 - k ^ 2) * t - k ^ 2 * r)]

private theorem quadratic_large {k r t : ℝ} (hk : 1 / 2 ≤ k ^ 2)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r) :
    r ^ 2 - t ^ 2 + k ^ 2 * (r + t) ^ 2 ≤ 4 * k ^ 2 * r ^ 2 := by
  have h₁ : 0 ≤ (2 * k ^ 2 - 1) * (r ^ 2 - t ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h₂ := mul_nonneg (sq_nonneg k) (sq_nonneg (r - t))
  nlinarith

private theorem quadratic_large_strict {k r t : ℝ} (hk : 1 / 2 < k ^ 2)
    (hr : 0 < r) (ht : 0 ≤ t) (htr : t < r) :
    r ^ 2 - t ^ 2 + k ^ 2 * (r + t) ^ 2 < 4 * k ^ 2 * r ^ 2 := by
  have h₁ : 0 < (2 * k ^ 2 - 1) * (r ^ 2 - t ^ 2) :=
    mul_pos (by linarith) (by nlinarith)
  have h₂ := mul_nonneg (sq_nonneg k) (sq_nonneg (r - t))
  nlinarith

private theorem coefficient_bound (n : ℕ) (hn : 2 ≤ n) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r) :
    r ^ 2 - t ^ 2 + (((n : ℝ) - 2) / n) ^ 2 * (r + t) ^ 2 ≤
      coefficient n * r ^ 2 := by
  have hm : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < n := by linarith
  have hk : (((n : ℝ) - 2) / n) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos hm0)]
    nlinarith
  unfold coefficient
  split_ifs with h
  · have hc : 1 / (1 - (((n : ℝ) - 2) / n) ^ 2) =
        (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) := by
      field_simp
      <;> ring
    simpa only [div_eq_mul_inv, ← hc, one_mul] using
      (quadratic_small (r := r) (t := t) hk)
  · have hm7 : (7 : ℝ) ≤ n := by exact_mod_cast (by omega : 7 ≤ n)
    have hhalf : (1 / 2 : ℝ) ≤ (((n : ℝ) - 2) / n) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hm0)]
      nlinarith [sq_nonneg ((n : ℝ) - 7)]
    simpa only [div_pow, div_mul_eq_mul_div, mul_div_assoc] using
      (quadratic_large hhalf hr ht htr)

private theorem coefficient_strict (n : ℕ) (hn : 7 ≤ n) {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (htr : t < r) :
    r ^ 2 - t ^ 2 + (((n : ℝ) - 2) / n) ^ 2 * (r + t) ^ 2 <
      coefficient n * r ^ 2 := by
  have hm : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < n := by linarith
  have hhalf : (1 / 2 : ℝ) < (((n : ℝ) - 2) / n) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hm0)]
    nlinarith [sq_nonneg ((n : ℝ) - 7)]
  simpa only [coefficient, if_neg (by omega : ¬ n ≤ 6), div_pow,
    div_mul_eq_mul_div, mul_div_assoc] using
    (quadratic_large_strict hhalf hr ht htr)

private theorem spectral_rotate (u x y : ℂ) (hu : ‖u‖ = 1) :
    spectralPair (u * x) (u * y) = spectralPair x y := by
  have huc : u * conj u = 1 := by simpa [hu] using Complex.mul_conj' u
  simp only [spectralPair, norm_mul, hu, one_mul, map_mul]
  congr 1
  calc
    u * x * (conj u * conj y) = (u * conj u) * (x * conj y) := by ring
    _ = x * conj y := by rw [huc, one_mul]

private theorem balance_rotate {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℂ) (c u : ℂ) (i : ι) :
    Fintype.balance (fun k => u * (z k - c)) i = u * Fintype.balance z i := by
  simp only [Fintype.balance_apply, Fintype.expect_eq_sum_div_card,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp
  <;> ring

private theorem horizontal_estimate {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (i j : ι) (hij : i ≠ j) {r : ℝ}
    (hr : 0 ≤ r) (hw : ∀ k, ‖w k‖ ≤ r) (heq : (w i).im = (w j).im) :
    let a := ((w i).re - (w j).re) / 2
    let t := |(w i).im|
    let b := (Fintype.balance w i).im
    a ^ 2 + t ^ 2 ≤ r ^ 2 ∧
    |b| ≤ ((Fintype.card ι : ℝ) - 2) / Fintype.card ι * (r + t) := by
  dsimp
  constructor
  · have hi := hw i
    have hj := hw j
    have hsi : ‖w i‖ ^ 2 ≤ r ^ 2 := sq_le_sq₀ (norm_nonneg _) hr |>.mpr hi
    have hsj : ‖w j‖ ^ 2 ≤ r ^ 2 := sq_le_sq₀ (norm_nonneg _) hr |>.mpr hj
    simp only [Complex.sq_norm, Complex.normSq_apply, ← sq] at hsi hsj
    rw [← heq] at hsj
    nlinarith [sq_nonneg ((w i).re + (w j).re), sq_abs (w i).im]
  · rw [Complex.im_balance]
    exact projection_bound (fun k => (w k).im) i j hij
      (fun k => (Complex.abs_im_le_norm (w k)).trans (hw k)) heq

/-- Every selected pair of a finite disk tuple obeys the sharp bound after arithmetic centering.
The indices and values may coincide, and the radius may vanish. -/
theorem disk_centroid_bound {ι : Type*} [Fintype ι]
    (hn : 2 ≤ Fintype.card ι) (z : ι → ℂ) (c : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hz : ∀ k, ‖z k - c‖ ≤ r) (i j : ι) :
    ‖spectralPair (Fintype.balance z i) (Fintype.balance z j)‖ ^ 2 ≤
      coefficient (Fintype.card ι) * r ^ 2 * ‖z i - z j‖ ^ 2 := by
  classical
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨u, hu, hud⟩ := Complex.exists_norm_eq_mul_self (z i - z j)
  let w : ι → ℂ := fun k => u * (z k - c)
  have hw : ∀ k, ‖w k‖ ≤ r := by
    intro k
    simpa [w, norm_mul, hu] using hz k
  have heq : (w i).im = (w j).im := by
    have hd := congrArg Complex.im hud
    simp only [Complex.ofReal_im] at hd
    dsimp [w]
    simp only [mul_sub, Complex.sub_im] at hd ⊢
    linarith
  have hbal : ∀ k, Fintype.balance w k = u * Fintype.balance z k :=
    fun k => balance_rotate z c u k
  have hdif : Fintype.balance w i - Fintype.balance w j = u * (z i - z j) := by
    simp only [Fintype.balance_apply, sub_sub_sub_cancel_right, w]
    ring
  have hbn : ‖Fintype.balance w i - Fintype.balance w j‖ = ‖z i - z j‖ := by
    rw [hdif, norm_mul, hu, one_mul]
  have hbim : (Fintype.balance w i).im = (Fintype.balance w j).im := by
    simp only [Fintype.balance_apply, Complex.sub_im]
    rw [heq]
  have hcoord := pair_coordinates (Fintype.balance w i) (Fintype.balance w j) hbim
  have hare : (Fintype.balance w i).re - (Fintype.balance w j).re =
      (w i).re - (w j).re := by simp [Fintype.balance_apply]
  rw [hbn, hare] at hcoord
  have hspec : spectralPair (Fintype.balance w i) (Fintype.balance w j) =
      spectralPair (Fintype.balance z i) (Fintype.balance z j) := by
    rw [hbal, hbal, spectral_rotate u _ _ hu]
  rw [hspec] at hcoord
  by_cases hij : i = j
  · subst j
    rw [sub_self, norm_zero, zero_pow (by omega), mul_zero] at hcoord ⊢
    exact le_of_eq hcoord
  have hh := horizontal_estimate w i j hij hr hw heq
  have ht : |(w i).im| ≤ r := (Complex.abs_im_le_norm _).trans (hw i)
  have hk : 0 ≤ ((Fintype.card ι : ℝ) - 2) / Fintype.card ι := by
    have hc : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    positivity
  have hb : (Fintype.balance w i).im ^ 2 ≤
      (((Fintype.card ι : ℝ) - 2) / Fintype.card ι) ^ 2 * (r + |(w i).im|) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hk (by positivity))).mpr hh.2
    simpa only [sq_abs, mul_pow] using h
  have hc := coefficient_bound (Fintype.card ι) hn hr (abs_nonneg (w i).im) ht
  rw [hcoord]
  have hf : (((w i).re - (w j).re) / 2) ^ 2 + (Fintype.balance w i).im ^ 2 ≤
      coefficient (Fintype.card ι) * r ^ 2 := by nlinarith [hh.1]
  nlinarith [mul_nonneg (sq_nonneg ‖z i - z j‖)
    (sub_nonneg.mpr hf)]

end D5.Geometry.DiskCentroid

