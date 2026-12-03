/- GID: D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds
   generality: G
   mirror-B: D5/B/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp bounds on the Bernstein defect of a convex function with Lipschitz derivative. -/

import D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Bernstein

open Finset hiding Icc
open Polynomial Set
open scoped NNReal unitInterval

noncomputable section

namespace D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds

open OccilBernsteinCorrectionRefutation (B realization nonnegativeCoefficients realization_unique)
open OccilBernsteinDegreeElevation (degree_elevation elevate factorial_moments)

private lemma convex_quadratic_sub {M : ℝ≥0} {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hl : LipschitzOnWith M f' (Icc 0 1)) :
    ConvexOn ℝ (Icc 0 1) (fun x => (M : ℝ) / 2 * x ^ 2 - f x) := by
  have hcont : ContinuousOn f (Icc 0 1) := fun x hx => (hd x hx).continuousWithinAt
  have hderiv (x : ℝ) (hx : x ∈ interior (Icc (0 : ℝ) 1)) :
      HasDerivAt (fun y => (M : ℝ) / 2 * y ^ 2 - f y) ((M : ℝ) * x - f' x) x := by
    have hq : HasDerivAt (fun y : ℝ => (M : ℝ) / 2 * y ^ 2) ((M : ℝ) * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul ((M : ℝ) / 2) using 1
      ring
    exact hq.sub ((hd x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx))
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
    (by fun_prop) (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
  have hh := (lipschitzOnWith_iff_dist_le_mul.mp hl) y (interior_subset hy) x (interior_subset hx)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy), mul_sub] at hh
  linarith [le_abs_self (f' y - f' x)]

private lemma affine_quadratic_defect {ι : Type*} {s : Finset ι} {w u : ι → ℝ}
    {p : ℝ} (hmass : ∑ k ∈ s, w k = 1) (hmean : ∑ k ∈ s, w k * u k = p)
    (a b c : ℝ) :
    (∑ k ∈ s, w k * (a * u k ^ 2 + b * u k + c)) - (a * p ^ 2 + b * p + c) =
      a * ∑ k ∈ s, w k * (u k - p) ^ 2 := by
  have hs : (∑ k ∈ s, w k * (a * u k ^ 2 + b * u k + c)) -
      a * ∑ k ∈ s, w k * (u k - p) ^ 2 =
      (b + 2 * a * p) * (∑ k ∈ s, w k * u k) +
        (c - a * p ^ 2) * (∑ k ∈ s, w k) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hmass, hmean] at hs
  linarith

private lemma jensen_variance {ι : Type*} {s : Finset ι} {w u : ι → ℝ}
    {p : ℝ} {M : ℝ≥0} {f f' : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc 0 1) f)
    (hd : ∀ x ∈ Icc 0 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hl : LipschitzOnWith M f' (Icc 0 1))
    (hw : ∀ k ∈ s, 0 ≤ w k) (hu : ∀ k ∈ s, u k ∈ Icc 0 1)
    (hmass : ∑ k ∈ s, w k = 1) (hmean : ∑ k ∈ s, w k * u k = p) :
    0 ≤ (∑ k ∈ s, w k * f (u k)) - f p ∧
    (∑ k ∈ s, w k * f (u k)) - f p ≤ (M : ℝ) / 2 * ∑ k ∈ s, w k * (u k - p) ^ 2 := by
  have hupper := (convex_quadratic_sub hd hl).map_sum_le hw hmass hu
  simp only [smul_eq_mul, hmean, mul_sub, Finset.sum_sub_distrib] at hupper
  have hq := affine_quadratic_defect hmass hmean ((M : ℝ) / 2) 0 0
  simp only [zero_mul, add_zero] at hq
  refine ⟨sub_nonneg.mpr ?_, by linarith⟩
  simpa only [smul_eq_mul, hmean] using hf.map_sum_le hw hmass hu

private lemma eval_B (n : ℕ) (f : ℝ → ℝ) (x : I) :
    (B n f).eval (x : ℝ) =
      ∑ k : Fin (n + 1), bernstein n k x * f (bernstein.z k : ℝ) := by
  unfold B
  rw [Finset.sum_range]
  simp only [eval_finsetSum, eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm, bernstein_apply]
  simp [bernstein.z, bernsteinPolynomial]

private lemma binomial_mean {n : ℕ} (hn : 0 < n) (x : I) :
    (∑ k : Fin (n + 1), bernstein n k x * (bernstein.z k : ℝ)) = (x : ℝ) := by
  have h := congrArg (Polynomial.eval (x : ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [Finset.sum_range, eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast, eval_X] at h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [bernstein.z, ← mul_div_assoc, ← Finset.sum_div]
  calc
    _ = (∑ k : Fin (n + 1), (k : ℝ) * (bernsteinPolynomial ℝ n k).eval (x : ℝ)) / n := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm, bernstein_apply]
      simp [bernsteinPolynomial]
    _ = (x : ℝ) := by
      rw [h]
      exact mul_div_cancel_left₀ _ hn'

private lemma binomial_variance {n : ℕ} (hn : 0 < n) (x : I) :
    (∑ k : Fin (n + 1), bernstein n k x * ((bernstein.z k : ℝ) - x) ^ 2) =
      (x : ℝ) * (1 - x) / n := by
  rw [← bernstein.variance hn.ne' x]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- On the closed unit interval, the Bernstein error is bounded by half the curvature
bound times the binomial variance. Affine perturbations of the extremal quadratic
attain equality. Subtracting c/n with c ≥ M/8 gives a lower approximation. -/
theorem uniform_bounds (n : ℕ) (hn : 0 < n) (M : ℝ≥0) :
    (∀ (f f' : ℝ → ℝ), ConvexOn ℝ (Icc 0 1) f →
      (∀ x ∈ Icc 0 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) →
      LipschitzOnWith M f' (Icc 0 1) →
      ∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ (B n f).eval x - f x ∧
        (B n f).eval x - f x ≤ (M : ℝ) / 2 * (x * (1 - x) / n) ∧
        ∀ c : ℝ, (M : ℝ) / 8 ≤ c →
          0 ≤ f x - ((B n f - C (c / n)).eval x) ∧
          f x - ((B n f - C (c / n)).eval x) ≤ c / n) ∧
    (∀ a b : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      let q := fun t : ℝ => (M : ℝ) / 2 * t ^ 2 + a * t + b
      (B n q).eval x - q x = (M : ℝ) / 2 * (x * (1 - x) / n)) := by
  have binomial_defect (x : I) :=
    affine_quadratic_defect (bernstein.probability n x) (binomial_mean hn x)
  constructor
  · intro f f' hf hd hl x hx
    let y : I := ⟨x, hx⟩
    have h := jensen_variance hf hd hl (s := (univ : Finset (Fin (n + 1))))
      (w := fun k => bernstein n k y) (u := fun k => (bernstein.z k : ℝ))
      (fun _ _ => bernstein_nonneg)
      (fun k _ => (bernstein.z k).property) (bernstein.probability n y) (binomial_mean hn y)
    rw [binomial_variance hn y, ← eval_B n f y] at h
    refine ⟨h.1, h.2, ?_⟩
    intro c hc
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hvar : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hmax : (M : ℝ) / 2 * (x * (1 - x) / n) ≤ c / n := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn'.le
      exact (mul_le_mul_of_nonneg_left hvar (by positivity)).trans (by linarith)
    simp only [eval_sub, eval_C]
    constructor <;> linarith [h.1, h.2.trans hmax]
  · intro a b x hx
    let y : I := ⟨x, hx⟩
    have h := binomial_defect y ((M : ℝ) / 2) a b
    rw [binomial_variance hn y] at h
    dsimp only
    rw [eval_B n _ y]
    exact h

private def elevationSupport (n k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal k).filter (fun ij => ij.1 ≤ n)

private def elevationWeight (n d k : ℕ) (ij : ℕ × ℕ) : ℝ :=
  (n.choose ij.1 : ℝ) * d.choose ij.2 / (n + d).choose k

private lemma sum_elevationWeight (n d k : ℕ) (a : ℕ → ℝ) :
    (∑ ij ∈ elevationSupport n k, elevationWeight n d k ij * a ij.1) =
      elevate n d a k := by
  unfold elevate
  rw [Finset.sum_div]
  calc
    _ = ∑ ij ∈ elevationSupport n k,
        ((n.choose ij.1 : ℝ) * d.choose ij.2 * a ij.1) / (n + d).choose k := by
      apply Finset.sum_congr rfl
      intro ij _
      exact div_mul_eq_mul_div _ _ _
    _ = _ := by
      unfold elevationSupport
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro ij hij hout
      have hi : n < ij.1 :=
        Nat.lt_of_not_ge (fun h => hout (Finset.mem_filter.mpr ⟨hij, h⟩))
      simp [Nat.choose_eq_zero_of_lt hi]

private lemma elevation_moments {n d k : ℕ} (hn : 0 < n) (hk : k ≤ n + d)
    (hdegree : 2 ≤ n + d) :
    let m := (n : ℝ) + d
    (∑ ij ∈ elevationSupport n k, elevationWeight n d k ij) = 1 ∧
    (∑ ij ∈ elevationSupport n k, elevationWeight n d k ij * ((ij.1 : ℝ) / n)) =
      (k : ℝ) / m ∧
    (∑ ij ∈ elevationSupport n k,
        elevationWeight n d k ij * ((ij.1 : ℝ) / n - (k : ℝ) / m) ^ 2) =
      (1 / (n : ℝ) - 1 / m) * ((k : ℝ) * (m - k) / (m * (m - 1))) := by
  intro m
  let s := elevationSupport n k
  let w := elevationWeight n d k
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : (2 : ℝ) ≤ m := by
    change (2 : ℝ) ≤ (n : ℝ) + d
    exact_mod_cast hdegree
  have hm_ne : m ≠ 0 := by linarith only [hm]
  have hm_sub_ne : m - 1 ≠ 0 := by linarith only [hm]
  obtain ⟨hmass, hfirst, hsecond⟩ := factorial_moments n d k hk hdegree
  have hmass_on : (∑ ij ∈ s, w ij) = 1 := by
    simpa only [mul_one] using (sum_elevationWeight n d k (fun _ => 1)).trans hmass
  have hfirst_on : (∑ ij ∈ s, w ij * (ij.1 : ℝ)) = (n : ℝ) * k / m :=
    (sum_elevationWeight n d k (fun i => (i : ℝ))).trans hfirst
  have hsecond_on : (∑ ij ∈ s, w ij * ((ij.1 : ℝ) * ((ij.1 : ℝ) - 1))) =
      (n : ℝ) * ((n : ℝ) - 1) * k * ((k : ℝ) - 1) / (m * (m - 1)) :=
    (sum_elevationWeight n d k (fun i => (i : ℝ) * ((i : ℝ) - 1))).trans hsecond
  have hmean : (∑ ij ∈ s, w ij * ((ij.1 : ℝ) / n)) = (k : ℝ) / m := by
    calc
      _ = (∑ ij ∈ s, w ij * (ij.1 : ℝ)) / n := by
        simp only [Finset.sum_div, mul_div_assoc]
      _ = _ := by
        rw [hfirst_on, div_right_comm, mul_div_cancel_left₀ _ hn_ne]
  have hsquare : (∑ ij ∈ s, w ij * ((ij.1 : ℝ) / n) ^ 2) =
      ((n : ℝ) * ((n : ℝ) - 1) * k * ((k : ℝ) - 1) / (m * (m - 1)) +
        (n : ℝ) * k / m) / (n : ℝ) ^ 2 := by
    rw [← hsecond_on, ← hfirst_on, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ij _
    rw [div_pow]
    ring
  have hcentered := affine_quadratic_defect hmass_on hmean 1 0 0
  simp only [one_mul, zero_mul, add_zero] at hcentered
  refine ⟨hmass_on, hmean, ?_⟩
  calc
    _ = (∑ ij ∈ s, w ij * ((ij.1 : ℝ) / n) ^ 2) - ((k : ℝ) / m) ^ 2 :=
      hcentered.symm
    _ = _ := by
      rw [hsquare]
      field_simp [hn_ne, hm_ne, hm_sub_ne] <;> ring

/-- The degree-`n + d` Bernstein coefficients of the polynomial difference. -/
theorem coefficient_defect_realization (n d : ℕ) (f : ℝ → ℝ) :
    B n f - B (n + d) f = realization (n + d) (fun k =>
      elevate n d (fun i => f ((i : ℝ) / n)) k - f ((k.val : ℝ) / ((n : ℝ) + d))) := by
  rw [degree_elevation n d f]
  simp only [B, realization, Finset.sum_range, Nat.cast_add, map_sub, sub_mul,
    Finset.sum_sub_distrib]

/-- Finite Jensen bounds the degree-elevated coefficient defect by half the
curvature bound times the hypergeometric variance. -/
theorem coefficient_defect_bounds (n d k : ℕ) (hn : 0 < n) (hk : k ≤ n + d)
    (hdegree : 2 ≤ n + d) {M : ℝ≥0} {f f' : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc 0 1) f)
    (hd : ∀ x ∈ Icc 0 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hl : LipschitzOnWith M f' (Icc 0 1)) :
    let m := (n : ℝ) + d
    let A := elevate n d (fun i => f ((i : ℝ) / n)) k - f ((k : ℝ) / m)
    0 ≤ A ∧ A ≤ (M : ℝ) / 2 *
      ((1 / (n : ℝ) - 1 / m) * ((k : ℝ) * (m - k) / (m * (m - 1)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hmass, hmean, hvariance⟩ := elevation_moments hn hk hdegree
  have h := jensen_variance hf hd hl (s := elevationSupport n k)
    (w := elevationWeight n d k) (u := fun ij => (ij.1 : ℝ) / n)
    (fun ij _ => by
      unfold elevationWeight
      positivity)
    (fun ij hij => by
      unfold elevationSupport at hij
      have hi := (Finset.mem_filter.mp hij).2
      exact ⟨by positivity, (div_le_one hn_pos).2 (by exact_mod_cast hi)⟩)
    hmass hmean
  rw [hvariance, sum_elevationWeight n d k (fun i => f ((i : ℝ) / n))] at h
  exact h

/-- Every affine perturbation of the curvature-`M` quadratic attains the sharp
upper bound for each degree-elevated coefficient. -/
theorem quadratic_coefficient_defect (n d k : ℕ) (hn : 0 < n) (hk : k ≤ n + d)
    (hdegree : 2 ≤ n + d) (M : ℝ≥0) (a b : ℝ) :
    let m := (n : ℝ) + d
    let q := fun t : ℝ => (M : ℝ) / 2 * t ^ 2 + a * t + b
    elevate n d (fun i => q ((i : ℝ) / n)) k - q ((k : ℝ) / m) =
      (M : ℝ) / 2 * ((1 / (n : ℝ) - 1 / m) * ((k : ℝ) * (m - k) / (m * (m - 1)))) := by
  intro m q
  obtain ⟨hmass, hmean, hvariance⟩ := elevation_moments hn hk hdegree
  calc
    _ = (∑ ij ∈ elevationSupport n k, elevationWeight n d k ij * q ((ij.1 : ℝ) / n)) -
        q ((k : ℝ) / m) := by
      rw [sum_elevationWeight n d k (fun i => q ((i : ℝ) / n))]
    _ = (M : ℝ) / 2 * ∑ ij ∈ elevationSupport n k,
        elevationWeight n d k ij * ((ij.1 : ℝ) / n - (k : ℝ) / m) ^ 2 :=
      affine_quadratic_defect hmass hmean ((M : ℝ) / 2) a b
    _ = _ := congrArg (fun v => (M : ℝ) / 2 * v) hvariance

private lemma midpoint_product (m : ℕ) :
    m / 2 * (m - m / 2) = m * m / 4 := by
  let a := m / 2
  let b := m - a
  have hm : m = a + b := by dsimp [a, b]; omega
  have hb : b = a ∨ b = a + 1 := by dsimp [a, b]; omega
  change a * b = m * m / 4
  rw [hm]
  rcases hb with hb | hb
  · rw [hb]
    have hs : (a + a) * (a + a) = 4 * (a * a) := by ring
    omega
  · rw [hb]
    have hs : (a + (a + 1)) * (a + (a + 1)) = 4 * (a * (a + 1)) + 1 := by ring
    omega

private lemma index_product_le (m k : ℕ) (hk : k ≤ m) :
    (k : ℝ) * ((m : ℝ) - k) ≤ ((m * m / 4 : ℕ) : ℝ) := by
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hs : 4 * ((k : ℝ) * ((m : ℝ) - k)) ≤ (m : ℝ) * m := by
    nlinarith only [sq_nonneg ((m : ℝ) - 2 * k)]
  have hs' : 4 * (k * (m - k)) ≤ m * m := by
    exact_mod_cast (show (4 : ℝ) * ((k : ℝ) * ((m - k : ℕ) : ℝ)) ≤ (m : ℝ) * m by
      rwa [Nat.cast_sub hk])
  have hle : k * (m - k) ≤ m * m / 4 :=
    (Nat.le_div_iff_mul_le (by decide)).2 (by simpa only [Nat.mul_comm 4] using hs')
  rw [← Nat.cast_sub hk, ← Nat.cast_mul]
  exact_mod_cast hle

/-- Sharp constant for the correction c/n at degree n and c/(n+d) at degree n+d. -/
def sharpCorrectionConstant (m : ℕ) (M : ℝ≥0) : ℝ :=
  (M : ℝ) / 2 * (((m * m / 4 : ℕ) : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)))

private theorem sharp_coefficient_correction_iff (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (M : ℝ≥0) (c : ℝ) :
    let m := n + d
    (∀ (f f' : ℝ → ℝ), ConvexOn ℝ (Icc 0 1) f →
      (∀ x ∈ Icc 0 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) →
      LipschitzOnWith M f' (Icc 0 1) →
      ∀ k : ℕ, k ≤ m →
        elevate n d (fun i => f ((i : ℝ) / n)) k - f ((k : ℝ) / m) ≤
          c * (1 / (n : ℝ) - 1 / m)) ↔ sharpCorrectionConstant m M ≤ c := by
  let m := n + d
  change _ ↔ sharpCorrectionConstant m M ≤ c
  have hdegree : 2 ≤ n + d := by omega
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hdegree
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : (n : ℝ) < m := by exact_mod_cast (show n < m by dsimp [m]; omega)
  have hgap : 0 < 1 / (n : ℝ) - 1 / m :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hn' hnm)
  have hden : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) :=
    mul_nonneg (by positivity) (by linarith)
  constructor
  · intro hall
    let q : ℝ → ℝ := fun x => (M : ℝ) / 2 * x ^ 2
    have hq : ConvexOn ℝ (Icc 0 1) q := by
      have hs := (convexOn_pow (𝕜 := ℝ) 2).subset
        (fun x hx => (show x ∈ Icc (0 : ℝ) 1 from hx).1) (convex_Icc 0 1)
      simpa only [q, smul_eq_mul] using hs.smul (c := (M : ℝ) / 2) (by positivity)
    have hq' (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt q ((M : ℝ) * x) (Icc 0 1) x := by
      apply HasDerivAt.hasDerivWithinAt
      convert (hasDerivAt_pow 2 x).const_mul ((M : ℝ) / 2) using 1
      ring
    have hlip : LipschitzOnWith M (fun x : ℝ => (M : ℝ) * x) (Icc 0 1) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x _ y _
      simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg M.coe_nonneg, le_refl]
    have hk : m / 2 ≤ m := Nat.div_le_self _ _
    have h := hall q (fun x => (M : ℝ) * x) hq hq' hlip (m / 2) hk
    have he := quadratic_coefficient_defect n d (m / 2) hn hk hdegree M 0 0
    simp only [zero_mul, add_zero, ← Nat.cast_add] at he
    change elevate n d (fun i => q ((i : ℝ) / n)) (m / 2) -
      q (((m / 2 : ℕ) : ℝ) / m) = _ at he
    rw [he, ← Nat.cast_sub hk, ← Nat.cast_mul, midpoint_product m] at h
    apply (mul_le_mul_iff_of_pos_right hgap).mp
    calc
      sharpCorrectionConstant m M * (1 / (n : ℝ) - 1 / m) =
          (M : ℝ) / 2 * ((1 / (n : ℝ) - 1 / m) *
            (((m * m / 4 : ℕ) : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)))) := by
        unfold sharpCorrectionConstant
        ring
      _ ≤ _ := h
  · intro hc f f' hf hdf hl k hk
    have h := (coefficient_defect_bounds n d k hn hk hdegree hf hdf hl).2
    rw [← Nat.cast_add] at h
    refine h.trans ?_
    calc
      _ ≤ (M : ℝ) / 2 * ((1 / (n : ℝ) - 1 / m) *
          (((m * m / 4 : ℕ) : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (index_product_le m k hk) hden) hgap.le)
          (by positivity)
      _ = sharpCorrectionConstant m M * (1 / (n : ℝ) - 1 / m) := by
        unfold sharpCorrectionConstant
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hgap.le

private lemma corrected_increment_realization (n d : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    (B (n + d) f - C (c / (n + d : ℕ))) - (B n f - C (c / n)) =
      realization (n + d) (fun k =>
        c * (1 / (n : ℝ) - 1 / (n + d : ℕ)) -
          (elevate n d (fun i => f ((i : ℝ) / n)) k -
            f ((k.val : ℝ) / (n + d : ℕ)))) := by
  let gap : ℝ := c * (1 / (n : ℝ) - 1 / (n + d : ℕ))
  have hconst : realization (n + d) (fun _ => gap) = C gap := by
    rw [realization, ← Finset.mul_sum, ← Finset.sum_range, bernsteinPolynomial.sum, mul_one]
  have hsub : (B (n + d) f - C (c / (n + d : ℕ))) - (B n f - C (c / n)) =
      C gap - (B n f - B (n + d) f) := by
    simp only [gap, mul_sub, mul_one_div, map_sub]
    ring
  rw [hsub, ← hconst, coefficient_defect_realization]
  simp only [realization, Nat.cast_add, ← Finset.sum_sub_distrib, ← sub_mul, ← map_sub, gap]

/-- Exactly the constants at or above the threshold give coefficientwise nonnegativity
uniformly over convex functions with an `M`-Lipschitz derivative. -/
theorem sharp_correction_iff (n m : ℕ) (hn : 0 < n) (hnm : n < m)
    (M : ℝ≥0) (c : ℝ) :
    (∀ (f f' : ℝ → ℝ), ConvexOn ℝ (Icc 0 1) f →
      (∀ x ∈ Icc 0 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) →
      LipschitzOnWith M f' (Icc 0 1) →
      nonnegativeCoefficients m ((B m f - C (c / m)) - (B n f - C (c / n)))) ↔
        sharpCorrectionConstant m M ≤ c := by
  let d := m - n
  have hmd : n + d = m := Nat.add_sub_of_le hnm.le
  have hd : 0 < d := Nat.sub_pos_of_lt hnm
  have hthreshold := sharp_coefficient_correction_iff n d hn hd M c
  dsimp only at hthreshold
  rw [← hmd, ← hthreshold]
  constructor
  · intro h f f' hf hdf hl k hk
    let j : Fin (n + d + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    obtain ⟨a, ha, hpos⟩ := h f f' hf hdf hl
    have he := realization_unique (n + d) a _
      (ha.symm.trans (corrected_increment_realization n d f c))
    rw [he] at hpos
    exact sub_nonneg.mp (hpos j)
  · intro h f f' hf hdf hl
    refine ⟨_, corrected_increment_realization n d f c, fun j => ?_⟩
    exact sub_nonneg.mpr (h f f' hf hdf hl j (Nat.le_of_lt_succ j.isLt))

/-- The sharp constant at degree `2 * n` is at most `M / 6` for `n ≥ 2`. -/
theorem doubling_sharpCorrectionConstant_le (n : ℕ) (hn : 2 ≤ n) (M : ℝ≥0) :
    sharpCorrectionConstant (2 * n) M ≤ (M : ℝ) / 6 := by
  have hfloor : (2 * n) * (2 * n) / 4 = n * n := by
    rw [show (2 * n) * (2 * n) = (n * n) * 4 by ring, Nat.mul_div_cancel _ (by decide)]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have h2n : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hratio : (n : ℝ) / (4 * (2 * (n : ℝ) - 1)) ≤ 1 / 6 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) h2n)).2
    linarith
  calc
    sharpCorrectionConstant (2 * n) M = (M : ℝ) * ((n : ℝ) / (4 * (2 * (n : ℝ) - 1))) := by
      simp only [sharpCorrectionConstant, hfloor, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hn0, h2n.ne']
      norm_num
    _ ≤ (M : ℝ) * (1 / 6) := mul_le_mul_of_nonneg_left hratio M.coe_nonneg
    _ = _ := by ring

#print axioms sharp_correction_iff
#print axioms doubling_sharpCorrectionConstant_le
#print axioms uniform_bounds
#print axioms coefficient_defect_realization
#print axioms coefficient_defect_bounds
#print axioms quadratic_coefficient_defect

end D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
