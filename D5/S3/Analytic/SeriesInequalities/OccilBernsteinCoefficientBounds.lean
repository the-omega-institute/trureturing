/- GID: D5/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds
   generality: G
   mirror-B: D5/B/S3/Analytic/SeriesInequalities/OccilBernsteinCoefficientBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Sharp bounds on the Bernstein defect of a convex function with Lipschitz derivative. -/

import D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Bernstein

open Finset hiding Icc
open Polynomial Set
open scoped NNReal unitInterval

noncomputable section

namespace D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds

open OccilBernsteinCorrectionRefutation (B)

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

#print axioms uniform_bounds

end D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
