/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall
   mirror-E: none(waiver:hyperideal-length-space-localization)
   anchors: []
   utility: none
   digest: Positive Hessian neighborhoods yield gradient target balls and inverse stability. -/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set
open scoped RealInnerProductSpace
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPHessianTargetBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- A certified radial stiffness bound on a closed ball gives every target in the
strict interior of the corresponding range ball, by actual energy minimization. -/
theorem target_in_gradient_range (Φ : E → ℝ) (g : E → E) (x₀ η : E) (r m : ℝ)
    (hr : 0 < r) (hη : ‖η‖ < m * r)
    (hd : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt Φ (innerSL ℝ (g x)) x)
    (hrad : ∀ x ∈ Metric.closedBall x₀ r,
      m * ‖x - x₀‖ ^ 2 ≤ ⟪g x - g x₀, x - x₀⟫) :
    ∃ x ∈ Metric.ball x₀ r, g x = g x₀ + η := by
  let q : E → ℝ := fun x => Φ x - ⟪g x₀ + η, x⟫
  let D : E → E →L[ℝ] ℝ := fun x => innerSL ℝ (g x) - innerSL ℝ (g x₀ + η)
  have hq : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt q (D x) x := by
    intro x hx
    exact (hd x hx).sub (innerSL ℝ (g x₀ + η)).hasFDerivAt
  have hx₀ : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr.le
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn ⟨x₀,hx₀⟩
    (show ContinuousOn q (Metric.closedBall x₀ r) from
      fun a ha => (hq a ha).continuousAt.continuousWithinAt)
  have hi : x ∈ Metric.ball x₀ r := by
    by_contra hn
    have he : ‖x - x₀‖ = r := le_antisymm
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
      (by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hn)
    have hdir := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg (hq x hx).hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_closedBall x₀ r).segment_subset hx hx₀))
    have heq : D x (x₀ - x) = -⟪g x - g x₀, x - x₀⟫ + ⟪η, x - x₀⟫ := by
      conv_lhs => rw [show x₀ - x = -(x - x₀) by abel, map_neg]
      simp [D, inner_sub_left]
      ring
    have hc := real_inner_le_norm η (x - x₀)
    rw [he] at hc
    have hm := hrad x hx
    rw [he] at hm
    rw [heq] at hdir
    nlinarith [mul_lt_mul_of_pos_right hη hr]
  have hlocal : IsLocalMin q x := hmin.isLocalMin (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hi) Metric.ball_subset_closedBall)
  have hz := hlocal.hasFDerivAt_eq_zero (hq x hx)
  have ht : ⟪g x - (g x₀ + η), g x - (g x₀ + η)⟫ = 0 := by
    rw [inner_sub_left]
    exact congrArg (fun L : E →L[ℝ] ℝ => L (g x - (g x₀ + η))) hz
  exact ⟨x, hi, sub_eq_zero.mp (inner_self_eq_zero.mp ht)⟩

omit [ProperSpace E] in
/-- The same stiffness lower bound gives an inverse stability estimate for
any two points throughout its convex certified domain. -/
theorem inverse_gradient_lipschitz (g : E → E) (x y : E) (m : ℝ)
    (hm : 0 < m) (h : m * ‖x-y‖ ^ 2 ≤ ⟪g x - g y, x-y⟫) :
    ‖x-y‖ ≤ (1/m) * ‖g x - g y‖ := by
  by_cases e : x = y
  · subst y
    simp
  · have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    have hc := h.trans (real_inner_le_norm (g x - g y) (x-y))
    have hh : m * ‖x-y‖ ≤ ‖g x - g y‖ := by
      apply le_of_mul_le_mul_right _ hn
      nlinarith only [hc]
    rw [one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hh)

/-- Positive pivot Schur complementation: the decomposition has no sign ambiguity. -/
theorem positive_pivot_shift {d x b q : ℝ} (hd : 0 < d) (hq : 0 ≤ q - b ^ 2 / d) :
    0 ≤ d * x ^ 2 + 2 * x * b + q := by
  have e : d * x ^ 2 + 2 * x * b + q =
      d * (x + b / d)^2 + (q - b^2 / d) := by
    field_simp
    ring
  rw [e]
  exact add_nonneg (mul_nonneg hd.le (sq_nonneg _)) hq

/-- Exact margins for the wide common cosh box, length ball, and target cube. -/
theorem target_box_margins :
    (8/5 : ℚ)/3850 + 1/10^10 < 1/2400 ∧ (5 : ℚ)/4500 < (4394/1024)/3850 := by
  norm_num

#print axioms target_in_gradient_range
#print axioms inverse_gradient_lipschitz
#print axioms positive_pivot_shift
#print axioms target_box_margins
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPHessianTargetBall
