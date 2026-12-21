/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafArithmetic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove arithmetic inequalities for the leaf count estimates. -/

import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace MostafaLeaf

/-- The count bounds already force strictness at every order at least seventeen. -/
theorem strict_of_count_bounds {n L H P Z C D : ℕ}
    (hn : 17 ≤ n) (hL : 1 ≤ L) (hH : 1 ≤ H) (hHL : H ≤ L + 2)
    (hsum : n = L + H + P + Z)
    (hC : L * P + (L + Z) * H ≤ C)
    (hD : D ≤ P * H + H * (H - 1) / 2) :
    4 * D < (n - 6) * C := by
  have hD' : 4 * D ≤ 4 * (P * H) + 2 * (H * (H - 1)) := by omega
  have hC' := Nat.mul_le_mul_left (n - 6) hC
  have hbase : 11 ≤ n - 6 := by omega
  by_cases hcoef : 4 * H ≤ (n - 6) * L
  · have hLP := Nat.mul_le_mul_right P hcoef
    have hHub : 2 * (H - 1) < (n - 6) * (L + Z) := by
      have hm := Nat.mul_le_mul_right (L + Z) hbase
      omega
    have hHub' := Nat.mul_lt_mul_of_pos_right hHub (by omega : 0 < H)
    calc
      4 * D ≤ 4 * (P * H) + 2 * (H * (H - 1)) := hD'
      _ < (n - 6) * (L * P + (L + Z) * H) := by
        simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm P H,
          Nat.mul_comm H (H - 1)] using Nat.add_lt_add_of_le_of_lt hLP hHub'
      _ ≤ (n - 6) * C := hC'
  · have h11 := Nat.mul_le_mul_right L hbase
    have hL1 : L = 1 := by omega
    have hH3 : H = 3 := by
      rw [hL1, Nat.mul_one] at hcoef
      omega
    have hn17 : n = 17 := by
      rw [hL1, hH3, Nat.mul_one] at hcoef
      omega
    subst L
    subst H
    subst n
    norm_num [Nat.add_mul, Nat.mul_add] at hsum hC hD ⊢
    omega

/-- The order-eighteen arithmetic reduction using the stated count bounds. -/
theorem strict_of_count_bounds_at_least_eighteen {n L H P Z C D : ℕ}
    (hn : 18 ≤ n) (hL : 1 ≤ L) (hH : 1 ≤ H) (hHL : H ≤ L + 2)
    (hsum : n = L + H + P + Z)
    (hC : L * P + (L + Z) * H ≤ C)
    (hD : D ≤ P * H + H * (H - 1) / 2) :
    4 * D < (n - 6) * C :=
  strict_of_count_bounds (by omega) hL hH hHL hsum hC hD

/-- The supplied numerical premises alone do not force strictness at order sixteen. -/
theorem order_sixteen_count_counterexample :
    let (n, L, H, P, Z, C, D) := (16, 1, 3, 12, 0, 15, 39)
    1 ≤ L ∧ 1 ≤ H ∧ H ≤ L + 2 ∧ n = L + H + P + Z ∧
      L * P + (L + Z) * H ≤ C ∧ D ≤ P * H + H * (H - 1) / 2 ∧
      (n - 6) * C < 4 * D := by decide

end MostafaLeaf
