/- GID: D5/S3/Analytic/PetojevicTamura/Sieve/SelbergRemainder
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg Remainder. -/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset

namespace PetojevicTamura

/-- Expanding the square transfers the uniform lcm-count error to the squared
`ℓ¹` norm of the divisor weights. For weights bounded by their index and
supported in `[1,z]`, the error is at most `z^4`. -/
public theorem divisor_square_sum_le {z : ℕ} (A D : Finset ℕ) (w : ℕ → ℝ) (Y : ℝ)
    (hD : D ⊆ Icc 1 z) (hw : ∀ d ∈ D, |w d| ≤ d)
    (hcount : ∀ d ∈ D, ∀ e ∈ D,
      |(#{a ∈ A | d.lcm e ∣ a} : ℝ) - Y / (d.lcm e : ℝ)| ≤ 1) :
    (∑ a ∈ A, (∑ d ∈ D, if d ∣ a then w d else 0) ^ 2) ≤
      Y * (∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ)) + (z : ℝ) ^ 4 := by
  classical
  have hexpand :
      (∑ a ∈ A, (∑ d ∈ D, if d ∣ a then w d else 0) ^ 2) =
        ∑ d ∈ D, ∑ e ∈ D, w d * w e * (#{a ∈ A | d.lcm e ∣ a} : ℝ) := by
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm (s := A)]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [sum_comm (s := A)]
    refine sum_congr rfl fun e _ ↦ ?_
    calc
      _ = ∑ a ∈ A, if d.lcm e ∣ a then w d * w e else 0 := by
        apply sum_congr rfl
        intro a _
        simp only [Nat.lcm_dvd_iff]
        split_ifs <;> simp_all
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have habs :
      (∑ d ∈ D, |w d|) ≤ (z : ℝ) ^ 2 := by
    have hcard : D.card ≤ z := (card_le_card hD).trans_eq (by simp)
    calc
      _ ≤ ∑ _d ∈ D, (z : ℝ) :=
        sum_le_sum fun d hd ↦ (hw d hd).trans (by exact_mod_cast (mem_Icc.mp (hD hd)).2)
      _ = (D.card : ℝ) * z := by simp
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have herr :
      (∑ d ∈ D, ∑ e ∈ D, w d * w e *
        ((#{a ∈ A | d.lcm e ∣ a} : ℝ) - Y / (d.lcm e : ℝ))) ≤ (z : ℝ) ^ 4 := by
    calc
      _ ≤ ∑ d ∈ D, ∑ e ∈ D, |w d| * |w e| := by
        refine sum_le_sum fun d hd ↦ sum_le_sum fun e he ↦ (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        simpa using mul_le_mul_of_nonneg_left (hcount d hd e he)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (∑ d ∈ D, |w d|) ^ 2 := by simp_rw [sq, sum_mul, mul_sum]
      _ ≤ _ := by
        rw [show (z : ℝ) ^ 4 = ((z : ℝ) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) habs 2
  rw [hexpand]
  calc
    _ = Y * (∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ)) +
        ∑ d ∈ D, ∑ e ∈ D, w d * w e *
          ((#{a ∈ A | d.lcm e ∣ a} : ℝ) - Y / (d.lcm e : ℝ)) := by
      simp_rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun d _ ↦ sum_congr rfl fun e _ ↦ by ring
    _ ≤ _ := add_le_add_right herr _

end PetojevicTamura
