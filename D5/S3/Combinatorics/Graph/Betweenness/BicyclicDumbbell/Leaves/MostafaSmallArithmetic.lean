/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaSmallArithmetic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Analyze the residual small-order leaf count range. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaLeafArithmetic
import Mathlib.Tactic.IntervalCases

namespace MostafaLeaf

/-- Remaining tuples after using the unequal-degree hub bound.
The omitted count P is determined by n = L + H + P + Z. -/
def Residual (n L H K Z : ℕ) : Prop :=
  (L = 1 ∧ H = 2 ∧ K = 1 ∧
    ((n = 10 ∧ Z ≤ 2) ∨ (n = 11 ∧ Z ≤ 1) ∨
      ((n = 12 ∨ n = 13) ∧ Z = 0))) ∨
  (L = 1 ∧ H = 3 ∧ K = 0 ∧
    ((10 ≤ n ∧ n ≤ 12 ∧ Z ≤ 1) ∨ (13 ≤ n ∧ n ≤ 15 ∧ Z = 0))) ∨
  (n = 10 ∧ L = 2 ∧ H = 3 ∧ K = 1 ∧ Z = 0) ∨
  (n = 10 ∧ L = 2 ∧ H = 4 ∧ K = 0 ∧ Z = 0)

set_option maxHeartbeats 8000000 in
theorem residual_of_count_failure {n L H K P Z C D : ℕ}
    (hn : 10 ≤ n) (hn' : n ≤ 16)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hHK : H + K ≤ L + 2) (hK : K ≤ H)
    (hKzero : K = 0 → H = L + 2)
    (hsum : n = L + H + P + Z)
    (hC : L * P + (L + Z) * H ≤ C)
    (hD : D ≤ P * H + H * (H - 1) / 2)
    (hD' : D ≤ P * H + K * (H - 1))
    (hbad : (n - 6) * C ≤ 4 * D) : Residual n L H K Z := by
  have hc := Nat.mul_le_mul_left (n - 6) hC
  have hd := Nat.mul_le_mul_left 4 hD
  have hd' := Nat.mul_le_mul_left 4 hD'
  have hb := hc.trans (hbad.trans hd)
  have hb' := hc.trans (hbad.trans hd')
  clear hc hd hd' hC hD hD' hbad C D
  unfold Residual
  have hlmax : L ≤ 15 := by omega
  have hhmax : H ≤ 9 := by omega
  interval_cases n <;> interval_cases L <;> interval_cases H <;>
    norm_num [Nat.mul_add, Nat.add_mul] at * <;> omega

theorem strict_at_sixteen_of_count_bounds {L H K P Z C D : ℕ}
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hHK : H + K ≤ L + 2) (hK : K ≤ H)
    (hKzero : K = 0 → H = L + 2)
    (hsum : 16 = L + H + P + Z)
    (hC : L * P + (L + Z) * H ≤ C)
    (hD : D ≤ P * H + H * (H - 1) / 2)
    (hD' : D ≤ P * H + K * (H - 1)) : 4 * D < 10 * C := by
  by_contra! h
  have hr := residual_of_count_failure (n := 16) (by decide) (by decide) hL hH hHK hK
    hKzero hsum hC hD hD' h
  simp [Residual] at hr

end MostafaLeaf
