/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Sum]
   utility: none
   digest: Compensate the zero-depth resolvent for a finite family of shrinking gaps. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
import Mathlib.Data.Nat.Choose.Sum

/-! The Taylor compensation has a positive expression in inverse powers. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation

private def polynomial (n order : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range order, (-1 : ℝ)^j * ((n + j - 1).choose j : ℝ) * s^j

private def positiveTail (n r : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, ((n + r - 1 - j).choose r : ℝ) * v^(j + 1)

private theorem tail_recursion (n r : ℕ) {s v : ℝ} (hsv : s * v = 1 - v) :
    s * positiveTail n (r + 1) v + positiveTail n r v = ((n + r).choose (r + 1) : ℝ) := by
  let a : ℕ → ℝ := fun j => ((n + r - j).choose (r + 1) : ℝ)
  let f : ℕ → ℝ := fun j => a j * v^j
  calc
    _ = ∑ j ∈ Finset.range n, (f j - f (j + 1)) := by
      simp only [positiveTail, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn := Finset.mem_range.mp hj
      have hp : a j = ((n + r - 1 - j).choose r : ℝ) + a (j + 1) := by
        dsimp [a]
        have h₁ : n + r - j = (n + r - 1 - j) + 1 := by omega
        have h₂ : n + r - (j + 1) = n + r - 1 - j := by omega
        rw [h₂]
        nth_rw 1 [h₁]
        rw [Nat.choose_succ_succ', Nat.cast_add]
      have hindex : n + (r + 1) - 1 - j = n + r - j := by omega
      rw [hindex]
      change s * (a j * v^(j + 1)) + ((n + r - 1 - j).choose r : ℝ) * v^(j+1) = _
      rw [show ((n + r - 1 - j).choose r : ℝ) = a j - a (j + 1) by linarith]
      dsimp [f]
      rw [show s * (a j * v^(j + 1)) = s * v * (a j * v^j) by rw [pow_succ]; ring, hsv]
      rw [pow_succ]
      ring
    _ = f 0 - f n := Finset.sum_range_sub' f n
    _ = _ := by
      simp [f, a, Nat.add_sub_cancel_left, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]

private theorem tail_base (n : ℕ) (s v : ℝ) (hsv : s * v = 1 - v) :
    v^n - polynomial n 1 s = (-1 : ℝ) * s * positiveTail n 0 v := by
  have h := geom_sum_mul v n
  have hT : positiveTail n 0 v = (∑ j ∈ Finset.range n, v^j) * v := by
    simp only [positiveTail, Nat.choose_zero_right, Nat.cast_one, one_mul, Finset.sum_mul, pow_succ]
  rw [hT]
  simp [polynomial]
  rw [← h, show v - 1 = -(s * v) by linarith]
  ring

private theorem signed_tail_identity (n r : ℕ) {s v : ℝ} (hsv : s * v = 1 - v) :
    v^n - polynomial n (r + 1) s = (-1 : ℝ)^(r + 1) * s^(r + 1) * positiveTail n r v := by
  induction r with
  | zero =>
    simpa using tail_base n s v hsv
  | succ r ih =>
    have hP :
        polynomial n (r + 1 + 1) s = polynomial n (r + 1) s +
          (-1 : ℝ)^(r + 1) * ((n + r).choose (r + 1) : ℝ) * s^(r + 1) := by
      unfold polynomial
      rw [Finset.sum_range_succ, show n + (r + 1) - 1 = n + r by omega]
    rw [hP, ← sub_sub, ih, ← tail_recursion n r hsv, pow_succ (-1 : ℝ), pow_succ s]
    ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation
