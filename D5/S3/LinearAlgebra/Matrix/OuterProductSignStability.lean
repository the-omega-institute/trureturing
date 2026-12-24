/- GID: D5/S3/LinearAlgebra/Matrix/OuterProductSignStability
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/OuterProductSignStability
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Sharp sign-free stability for finite real quadratic observations. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The finite-dimensional inverse estimate for quadratic Pauli block
observations in the native auxiliary compensation problem. -/

namespace D5.S3.LinearAlgebra.Matrix.OuterProductSignStability

open scoped BigOperators

variable {ι : Type*}

/-- The fourth power of the nearest-sign distance is bounded by twice the
squared Frobenius discrepancy of the quadratic observations. -/
theorem sign_stability [Fintype ι] (x y : ι → ℝ) :
    (min (∑ i, (x i - y i)^2) (∑ i, (x i + y i)^2))^2 ≤
      2 * ∑ i, ∑ j, (x i * x j - y i * y j)^2 := by
  classical
  let a := ∑ i, x i ^ 2
  let b := ∑ i, y i ^ 2
  let c := ∑ i, x i * y i
  have hm : (∑ i, (x i - y i)^2) = a + b - 2*c := by
    calc
      _ = ∑ i, (x i ^ 2 + y i ^ 2 - 2*(x i*y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [a, b, c, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp : (∑ i, (x i + y i)^2) = a + b + 2*c := by
    calc
      _ = ∑ i, (x i ^ 2 + y i ^ 2 + 2*(x i*y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [a, b, c, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hD : (∑ i, ∑ j, (x i*x j - y i*y j)^2) = a^2 + b^2 - 2*c^2 := by
    calc
      _ = ∑ i, ∑ j,
          (x i^2*x j^2 + y i^2*y j^2 - 2*((x i*y i)*(x j*y j))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ i, ∑ j, x i^2*x j^2) + (∑ i, ∑ j, y i^2*y j^2) -
          2*(∑ i, ∑ j, (x i*y i)*(x j*y j)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by
        rw [← Fintype.sum_mul_sum (fun i => x i^2) (fun i => x i^2),
          ← Fintype.sum_mul_sum (fun i => y i^2) (fun i => y i^2),
          ← Fintype.sum_mul_sum (fun i => x i*y i) (fun i => x i*y i)]
        dsimp [a, b, c]
        ring
  have hm₀ : 0 ≤ a + b - 2*c := hm ▸ Finset.sum_nonneg (fun i _ => sq_nonneg (x i-y i))
  have hp₀ : 0 ≤ a + b + 2*c := hp ▸ Finset.sum_nonneg (fun i _ => sq_nonneg (x i+y i))
  rw [hm, hp, hD]
  by_cases hc : 0 ≤ c
  · rw [min_eq_left (by linarith)]
    have hprod := mul_nonneg hc hm₀
    nlinarith only [sq_nonneg (a-b), hprod]
  · rw [min_eq_right (by linarith)]
    have hprod := mul_nonneg (neg_nonneg.mpr (le_of_not_ge hc)) hp₀
    nlinarith only [sq_nonneg (a-b), hprod]

/-- An exact finite real outer product determines its vector up to a common sign,
including the zero vector. -/
theorem eq_or_eq_neg_of_outer_eq [Finite ι] (x y : ι → ℝ)
    (hxy : ∀ i j, x i * x j = y i * y j) : x = y ∨ x = -y := by
  classical
  let := Fintype.ofFinite ι
  have h := sign_stability x y
  have hD : (∑ i, ∑ j, (x i*x j - y i*y j)^2) = 0 := by
    simp [hxy]
  rw [hD, mul_zero] at h
  rcases le_total (∑ i, (x i-y i)^2) (∑ i, (x i+y i)^2) with hm | hp
  · rw [min_eq_left hm] at h
    have hz : (∑ i, (x i-y i)^2) = 0 := by nlinarith
    left
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (x j-y j))).mp hz i (Finset.mem_univ i)
    nlinarith
  · rw [min_eq_right hp] at h
    have hz : (∑ i, (x i+y i)^2) = 0 := by nlinarith
    right
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (x j+y j))).mp hz i (Finset.mem_univ i)
    change x i = -y i
    nlinarith

/-- Orthogonal unit vectors in two dimensions force any uniform constant in
`sign_stability` to be at least two. -/
theorem sharp_constant {K : ℝ}
    (hK : ∀ x y : Fin 2 → ℝ,
      (min (∑ i, (x i-y i)^2) (∑ i, (x i+y i)^2))^2 ≤
        K * ∑ i, ∑ j, (x i*x j - y i*y j)^2) : 2 ≤ K := by
  have h := hK ![1, 0] ![0, 1]
  norm_num [Fin.sum_univ_two] at h
  linarith

end D5.S3.LinearAlgebra.Matrix.OuterProductSignStability
