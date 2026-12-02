/- GID: D5/S3/Weil/ZeroData/CenteredLi/Sampling
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Sampling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer sampling of differentiable packets is controlled by their continuous energy. -/

import D5.S3.Weil.ZeroData.CenteredLi.Core
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

noncomputable section

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Set

namespace D5.S3.Weil.ZeroData.CenteredLi

theorem discrete_sampling (f f' : ℝ → ℂ) (hc : Continuous f)
    (hc' : Continuous f') (hd : ∀ x, HasDerivAt f (f' x) x) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖f n‖ ^ 2 ≤
      2 * ∫ t in 0..(N : ℝ), (‖f t‖ ^ 2 + ‖f' t‖ ^ 2) := by
  let g : ℝ → ℝ := fun x => ‖f x‖ ^ 2
  let B : ℝ → ℝ := fun x => ‖f x‖ ^ 2 + ‖f' x‖ ^ 2
  have hgc : Continuous g := hc.norm.pow 2
  have hBc : Continuous B := (hc.norm.pow 2).add (hc'.norm.pow 2)
  have hBpos (x : ℝ) : 0 ≤ B x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgd (x : ℝ) : HasDerivAt g (2 * inner ℝ (f x) (f' x)) x :=
    (hd x).norm_sq
  have hderiv (x : ℝ) : ‖deriv g x‖ ≤ B x := by
    rw [(hgd x).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hinner := abs_real_inner_le_norm (f x) (f' x)
    change |(f' x * (starRingEnd ℂ) (f x)).re| ≤ ‖f x‖ * ‖f' x‖ at hinner
    dsimp [B]
    nlinarith [sq_nonneg (‖f x‖ - ‖f' x‖)]
  have hunit (n : ℕ) : g n ≤ 2 * ∫ x in (n : ℝ)..(n : ℝ) + 1, B x := by
    have hpoint (x : ℝ) (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
        g n ≤ g x + ∫ t in (n : ℝ)..(n : ℝ) + 1, B t := by
      have hdisp := norm_sub_le_integral_of_norm_deriv_le_of_le hx.1
        hgc.continuousOn (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
        (Filter.Eventually.of_forall (fun t _ => hderiv t))
        (hBc.intervalIntegrable _ _)
      have hmono := intervalIntegral.integral_mono_interval (μ := volume)
        (le_refl (n : ℝ)) hx.1 hx.2
        (Filter.Eventually.of_forall (fun t => hBpos t)) (hBc.intervalIntegrable _ _)
      have habs : g n - g x ≤ ‖g x - g n‖ := by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact le_abs_self _
      linarith
    have hi := intervalIntegral.integral_mono_on
      (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
      (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => g n) volume n (n + 1))
      ((hgc.add continuous_const).intervalIntegrable _ _ :
        IntervalIntegrable (fun x => g x + ∫ t in (n : ℝ)..(n : ℝ) + 1, B t) volume n (n + 1))
      hpoint
    have hig := intervalIntegral.integral_mono_on (μ := volume)
      (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
      (hgc.intervalIntegrable _ _) (hBc.intervalIntegrable _ _)
      (fun x _ => by dsimp [g, B]; nlinarith [sq_nonneg ‖f' x‖])
    simp only [Pi.add_apply] at hi
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      (hgc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const] at hi
    simp only [add_sub_cancel_left, one_smul] at hi
    linarith
  have hs := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range N) => hunit n)
  rw [← Finset.mul_sum] at hs
  have hadd : (∑ n ∈ Finset.range N, ∫ t in (n : ℝ)..(n : ℝ) + 1, B t) =
      ∫ t in 0..(N : ℝ), B t := by
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
      intervalIntegral.sum_integral_adjacent_intervals
      (a := fun n : ℕ => (n : ℝ))
      (fun k (_ : k < N) => hBc.intervalIntegrable _ _)
  simpa only [hadd, g, B] using hs

end D5.S3.Weil.ZeroData.CenteredLi
