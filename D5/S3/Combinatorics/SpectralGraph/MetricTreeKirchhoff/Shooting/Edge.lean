/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Shooting/Edge
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Edge. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Set

namespace Pineda42339

/-- The explicit profile for Cauchy variables `(u, -u'/k)`. -/
def edgeProfile (k : ℝ) (z : State) (t : ℝ) : State :=
  rotate (k * t) z

@[simp] theorem edgeProfile_zero (k : ℝ) (z : State) : edgeProfile k z 0 = z := by
  apply Prod.ext <;> simp [edgeProfile, rotate]

theorem hasDerivAt_edge_value (k : ℝ) (z : State) (t : ℝ) :
    HasDerivAt (fun s => (edgeProfile k z s).1) (-k * (edgeProfile k z t).2) t := by
  have ht : HasDerivAt (fun s : ℝ => k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hc := ((Real.hasDerivAt_cos (k * t)).comp t ht).mul_const z.1
  have hs := ((Real.hasDerivAt_sin (k * t)).comp t ht).mul_const z.2
  convert hc.sub hs using 1
  · funext s
    simp only [Pi.sub_apply, Function.comp_apply, edgeProfile, rotate]
  · simp only [edgeProfile, rotate]
    ring

theorem hasDerivAt_edge_velocity (k : ℝ) (z : State) (t : ℝ) :
    HasDerivAt (fun s => (edgeProfile k z s).2) (k * (edgeProfile k z t).1) t := by
  have ht : HasDerivAt (fun s : ℝ => k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hs := ((Real.hasDerivAt_sin (k * t)).comp t ht).mul_const z.1
  have hc := ((Real.hasDerivAt_cos (k * t)).comp t ht).mul_const z.2
  convert hs.add hc using 1
  · funext s
    simp only [Pi.add_apply, Function.comp_apply, edgeProfile, rotate]
  · simp only [edgeProfile, rotate]
    ring

/-- Transfer is the unique solution on the closed interval with the supplied
initial data. Derivatives within the interval express the endpoint traces. -/
theorem cauchy_solution_eq_rotation {k L : ℝ} (hL : 0 < L) (u v : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 L, HasDerivWithinAt u (-k * v t) (Icc 0 L) t)
    (hv : ∀ t ∈ Icc 0 L, HasDerivWithinAt v (k * u t) (Icc 0 L) t) :
    ∀ t ∈ Icc 0 L, (u t, v t) = edgeProfile k (u 0, v 0) t := by
  let U := fun t => u t - (edgeProfile k (u 0, v 0) t).1
  let V := fun t => v t - (edgeProfile k (u 0, v 0) t).2
  let energy := fun t => U t ^ 2 + V t ^ 2
  have hU (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivWithinAt U (-k * V t) (Icc 0 L) t := by
    convert (hu t ht).sub (hasDerivAt_edge_value k (u 0, v 0) t).hasDerivWithinAt using 1
    dsimp [V]
    ring
  have hV (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivWithinAt V (k * U t) (Icc 0 L) t := by
    convert (hv t ht).sub (hasDerivAt_edge_velocity k (u 0, v 0) t).hasDerivWithinAt using 1
    dsimp [U]
    ring
  have hE (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivWithinAt energy 0 (Icc 0 L) t := by
    convert ((hU t ht).pow 2).add ((hV t ht).pow 2) using 1
    ring
  have hd : DifferentiableOn ℝ energy (Icc 0 L) :=
    fun t ht => (hE t ht).differentiableWithinAt
  have hz : energy 0 = 0 := by simp [energy, U, V]
  intro t ht
  have hc := constant_of_derivWithin_zero hd
    (fun s hs => (hE s (mem_Icc_of_Ico hs)).derivWithin (uniqueDiffOn_Icc hL s (mem_Icc_of_Ico hs))) t ht
  rw [hz] at hc
  have hU0 : U t = 0 := by
    change U t ^ 2 + V t ^ 2 = 0 at hc
    nlinarith [sq_nonneg (U t), sq_nonneg (V t)]
  have hV0 : V t = 0 := by
    change U t ^ 2 + V t ^ 2 = 0 at hc
    nlinarith [sq_nonneg (U t), sq_nonneg (V t)]
  exact Prod.ext (sub_eq_zero.mp hU0) (sub_eq_zero.mp hV0)

/-- Dividing by a nonzero frequency turns the second-order equation into the
first-order pair, so the closed-interval rotation also holds for its Cauchy data. -/
theorem second_order_cauchy_solution {k L : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (u du : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 L, HasDerivWithinAt u (du t) (Icc 0 L) t)
    (hdu : ∀ t ∈ Icc 0 L, HasDerivWithinAt du (-(k ^ 2) * u t) (Icc 0 L) t) :
    ∀ t ∈ Icc 0 L, (u t, -du t / k) =
      edgeProfile k (u 0, -du 0 / k) t := by
  apply cauchy_solution_eq_rotation hL u (fun t => -du t / k)
  · intro t ht
    convert hu t ht using 1
    field_simp
  · intro t ht
    convert ((hdu t ht).neg.div_const k) using 1
    field_simp

/-- Eliminates the unknown initial velocity of a Neumann pendant. -/
theorem pendant_neumann_iff {k l U V : ℝ} (hc : Real.cos (k * l) ≠ 0) :
    (edgeProfile k (U, V) l).2 = 0 ↔ V = -(Real.tan (k * l) * U) := by
  change Real.sin (k * l) * U + Real.cos (k * l) * V = 0 ↔ _
  rw [Real.tan_eq_sin_div_cos]
  constructor
  · intro h
    field_simp
    linarith
  · rintro rfl
    field_simp
    ring

theorem pendant_profile {k l U : ℝ} (hc : Real.cos (k * l) ≠ 0) (s : ℝ) :
    (edgeProfile k (U, -(Real.tan (k * l) * U)) s).1 =
      U * Real.cos (k * (l - s)) / Real.cos (k * l) := by
  simp only [edgeProfile, rotate, Real.tan_eq_sin_div_cos, mul_sub, Real.cos_sub]
  field_simp
  ring

theorem pendant_outward_derivative (k l U : ℝ) :
    HasDerivAt (fun s => (edgeProfile k (U, -(Real.tan (k * l) * U)) s).1)
      (k * Real.tan (k * l) * U) 0 := by
  have h := hasDerivAt_edge_value k (U, -(Real.tan (k * l) * U)) 0
  rw [edgeProfile_zero] at h
  convert h using 1
  ring

end Pineda42339
