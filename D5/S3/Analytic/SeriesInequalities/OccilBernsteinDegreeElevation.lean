/- GID: D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation
   generality: G
   mirror-B: D5/B/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hypergeometric coefficients and factorial moments for Bernstein degree elevation. -/

import D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Cast

open Finset Polynomial

noncomputable section

namespace D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation

open OccilBernsteinCorrectionRefutation (B realization)
open Finset.Nat

/-- The hypergeometric average of degree-`n` coefficient data at index `k`
after raising the representation degree by `d`. -/
def elevate (n d : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ ij ∈ antidiagonal k, (n.choose ij.1 : ℝ) * d.choose ij.2 * a ij.1) /
    (n + d).choose k

private lemma basis_mul (n d i j : ℕ) (hi : i ≤ n) (hj : j ≤ d) :
    bernsteinPolynomial ℝ n i * bernsteinPolynomial ℝ d j =
      C ((n.choose i : ℝ) * d.choose j / (n + d).choose (i + j)) *
        bernsteinPolynomial ℝ (n + d) (i + j) := by
  have hchoose : ((n + d).choose (i + j) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i + j ≤ n + d)).ne'
  have hsub : n + d - (i + j) = (n - i) + (d - j) := by omega
  rw [bernsteinPolynomial, bernsteinPolynomial, bernsteinPolynomial, hsub, pow_add, pow_add]
  simp only [← C_eq_natCast]
  calc
    _ = C ((n.choose i : ℝ) * d.choose j) *
        (X ^ i * X ^ j) * ((1 - X) ^ (n - i) * (1 - X) ^ (d - j)) := by
      rw [map_mul]
      ring
    _ = (C ((n.choose i : ℝ) * d.choose j / (n + d).choose (i + j)) *
        C ((n + d).choose (i + j) : ℝ)) *
        (X ^ i * X ^ j) * ((1 - X) ^ (n - i) * (1 - X) ^ (d - j)) := by
      rw [← map_mul, div_mul_cancel₀ _ hchoose]
    _ = _ := by
      ring

/-- The usual polynomial `B n f` has the hypergeometric coefficients in degree `n + d`. -/
theorem degree_elevation (n d : ℕ) (f : ℝ → ℝ) :
    B n f = realization (n + d) (fun k => elevate n d (fun i => f ((i : ℝ) / n)) k) := by
  classical
  let s := range (n + 1) ×ˢ range (d + 1)
  let term (ij : ℕ × ℕ) : ℝ[X] :=
    C ((n.choose ij.1 : ℝ) * d.choose ij.2 * f ((ij.1 : ℝ) / n) /
      (n + d).choose (ij.1 + ij.2)) * bernsteinPolynomial ℝ (n + d) (ij.1 + ij.2)
  have hmap (ij : ℕ × ℕ) (hij : ij ∈ s) : ij.1 + ij.2 ∈ range (n + d + 1) := by
    have hs := mem_product.mp hij
    have hi := mem_range.mp hs.1
    have hj := mem_range.mp hs.2
    exact mem_range.mpr (by omega)
  calc
    B n f =
        (∑ i ∈ range (n + 1), C (f ((i : ℝ) / n)) * bernsteinPolynomial ℝ n i) *
          ∑ j ∈ range (d + 1), bernsteinPolynomial ℝ d j := by
      rw [bernsteinPolynomial.sum, mul_one]
      rfl
    _ = ∑ ij ∈ s, term ij := by
      rw [Finset.sum_mul, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hp := basis_mul n d i j (by simpa using hi) (by simpa using hj)
      dsimp only [term]
      rw [mul_assoc, hp, ← mul_assoc, ← map_mul]
      congr 2
      ring
    _ = ∑ k ∈ range (n + d + 1), ∑ ij ∈ s with ij.1 + ij.2 = k, term ij :=
      (Finset.sum_fiberwise_of_maps_to hmap term).symm
    _ = _ := by
      rw [realization, ← Finset.sum_range
        (fun k => C (elevate n d (fun i => f ((i : ℝ) / n)) k) *
          bernsteinPolynomial ℝ (n + d) k)]
      apply Finset.sum_congr rfl
      intro k _
      have hsubset : s.filter (fun ij => ij.1 + ij.2 = k) ⊆ antidiagonal k :=
        fun ij hij => mem_antidiagonal.mpr (mem_filter.mp hij).2
      rw [Finset.sum_subset hsubset (fun ij hdiag hnot => by
        have hij : ij.1 + ij.2 = k := mem_antidiagonal.mp hdiag
        have hout : n < ij.1 ∨ d < ij.2 := by
          by_contra! h
          exact hnot (mem_filter.mpr ⟨mem_product.mpr ⟨by simpa using h.1,
            by simpa using h.2⟩, hij⟩)
        rcases hout with hi | hj
        · simp [term, Nat.choose_eq_zero_of_lt hi]
        · simp [term, Nat.choose_eq_zero_of_lt hj])]
      simp only [elevate, Finset.sum_div, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      simp [term, mem_antidiagonal.mp hij]

private lemma choose_factorial_sum (n d k r : ℕ) (hrk : r ≤ k) :
    (∑ ij ∈ antidiagonal k, n.choose ij.1 * d.choose ij.2 * ij.1.choose r) =
      n.choose r * (n - r + d).choose (k - r) := by
  classical
  rw [Nat.add_choose_eq, Finset.mul_sum]
  let s := (antidiagonal k).filter (fun ij => r ≤ ij.1)
  have hs : s ⊆ antidiagonal k := Finset.filter_subset _ _
  rw [← Finset.sum_subset hs (fun ij _ hij => by
    have hlt : ij.1 < r := by
      by_contra! h
      exact hij (mem_filter.mpr ⟨‹ij ∈ antidiagonal k›, h⟩)
    simp [Nat.choose_eq_zero_of_lt hlt])]
  apply Finset.sum_nbij' (fun ij : ℕ × ℕ => (ij.1 - r, ij.2))
    (fun ij : ℕ × ℕ => (ij.1 + r, ij.2))
  · intro ij hij
    obtain ⟨hd, hr⟩ := mem_filter.mp hij
    have hh := mem_antidiagonal.mp hd
    exact mem_antidiagonal.mpr (by dsimp; omega)
  · intro ij hij
    have hh := mem_antidiagonal.mp hij
    exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by dsimp; omega), by dsimp; omega⟩
  · intro ij hij
    have hr := (mem_filter.mp hij).2
    ext <;> simp [Nat.sub_add_cancel hr]
  · intro ij _
    ext <;> simp
  · intro ij hij
    have hr := (mem_filter.mp hij).2
    dsimp
    rw [mul_right_comm, Nat.choose_mul hr]
    ring

/-- All binomial moments of the hypergeometric coefficients of degree elevation. -/
lemma choose_moment (n d k r : ℕ) (hk : k ≤ n + d) :
    ((n + d).choose r : ℝ) * elevate n d (fun i => i.choose r) k =
      (n.choose r : ℝ) * k.choose r := by
  have hchoose : ((n + d).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  rw [elevate, ← mul_div_assoc, div_eq_iff hchoose]
  norm_cast
  by_cases hrk : r ≤ k
  · rw [choose_factorial_sum n d k r hrk]
    by_cases hrn : r ≤ n
    · rw [show n - r + d = n + d - r by omega, mul_left_comm,
        ← Nat.choose_mul (n := n + d) hrk]
      ring
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrn)]
  · have hz : (∑ ij ∈ antidiagonal k, n.choose ij.1 * d.choose ij.2 * ij.1.choose r) = 0 := by
      apply Finset.sum_eq_zero
      intro ij hij
      have h := mem_antidiagonal.mp hij
      simp [Nat.choose_eq_zero_of_lt (show ij.1 < r by omega)]
    rw [hz, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrk)]
    simp

/-- The weights have mass one and give the first two falling-factorial moments. -/
theorem factorial_moments (n d k : ℕ) (hk : k ≤ n + d) (hdegree : 2 ≤ n + d) :
    elevate n d (fun _ => 1) k = 1 ∧
    elevate n d (fun i => i) k = (n : ℝ) * k / ((n : ℝ) + d) ∧
    elevate n d (fun i => (i : ℝ) * ((i : ℝ) - 1)) k =
      (n : ℝ) * ((n : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (((n : ℝ) + d) * ((n : ℝ) + d - 1)) := by
  have htotal : (2 : ℝ) ≤ (n : ℝ) + d := by exact_mod_cast hdegree
  have hmass := choose_moment n d k 0 hk
  have hmean := choose_moment n d k 1 hk
  have hsecond := choose_moment n d k 2 hk
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one] at hmass
  simp only [Nat.choose_one_right, Nat.cast_add] at hmean
  simp only [Nat.cast_choose_two, Nat.cast_add] at hsecond
  have hscale : elevate n d (fun i => (i : ℝ) * ((i : ℝ) - 1) / 2) k =
      elevate n d (fun i => (i : ℝ) * ((i : ℝ) - 1)) k / 2 := by
    unfold elevate
    rw [div_right_comm _ ((n + d).choose k : ℝ) 2]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ij _
    rw [mul_div_assoc]
  rw [hscale] at hsecond
  refine ⟨hmass, ?_, ?_⟩
  · apply (eq_div_iff (show (n : ℝ) + d ≠ 0 by linarith)).2
    linarith only [hmean]
  · apply (eq_div_iff (mul_ne_zero (show (n : ℝ) + d ≠ 0 by linarith)
      (show (n : ℝ) + d - 1 ≠ 0 by linarith))).2
    linear_combination 4 * hsecond

#print axioms degree_elevation
#print axioms factorial_moments

end D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation
