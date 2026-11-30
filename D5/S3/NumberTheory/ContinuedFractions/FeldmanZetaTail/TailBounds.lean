/- GID: D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds
   generality: G
   mirror-B: D5/B/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Strict rational bounds on the half-tail of the reciprocal-cube series. -/

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Rational bounds for Feldman's zeta tail

The continued-fraction question in David Victor Feldman, arXiv:2607.04077v1,
§6.3(1), uses the square root of half the tail of the reciprocal-cube series.
The bounds follow by comparing the successive differences of the tail and of
the two rational functions, all of which converge to zero.
-/

namespace D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail

open Filter
open scoped Topology

/-- Half the reciprocal-cube series remaining after the first `N` terms. -/
noncomputable def halfTail (N : ℕ) : ℝ :=
  (∑' j : ℕ, 1 / (((N + j + 1 : ℕ) : ℝ) ^ 3)) / 2

/-- The lower rational bound in the variable `t = 2N + 1`. -/
noncomputable def lower (t : ℝ) : ℝ :=
  1 / t ^ 2 - 1 / t ^ 4 + 7 / (3 * t ^ 6) - 31 / (3 * t ^ 8)

/-- The upper rational bound in the variable `t = 2N + 1`. -/
noncomputable def upper (t : ℝ) : ℝ :=
  lower t + 381 / (5 * t ^ 10)

private theorem step_bounds {t : ℝ} (ht : 0 < t) :
    lower t - lower (t + 2) < 4 / (t + 1) ^ 3 ∧
      4 / (t + 1) ^ 3 < upper t - upper (t + 2) := by
  have ht₁ : 0 < t + 1 := by positivity
  have ht₂ : 0 < t + 2 := by positivity
  let w := t * (t + 2)
  have hw : 0 < w := mul_pos ht ht₂
  -- The two gaps have positive coefficients in the product of the adjacent arguments.
  have hl : 4 / (t + 1) ^ 3 - (lower t - lower (t + 2)) =
      4 * (1143 * w ^ 4 + 5244 * w ^ 3 + 9064 * w ^ 2 + 6944 * w + 1984) /
        (3 * t ^ 8 * (t + 2) ^ 8 * (t + 1) ^ 3) := by
    unfold lower w
    field_simp
    ring
  have hu : upper t - upper (t + 2) - 4 / (t + 1) ^ 3 =
      4 * (76650 * w ^ 5 + 527323 * w ^ 4 + 1410032 * w ^ 3 + 1837168 * w ^ 2 +
        1170432 * w + 292608) / (15 * t ^ 10 * (t + 2) ^ 10 * (t + 1) ^ 3) := by
    unfold upper lower w
    field_simp
    ring
  constructor
  · apply sub_pos.mp
    rw [hl]
    positivity
  · apply sub_pos.mp
    rw [hu]
    positivity

private theorem halfTail_step (N : ℕ) :
    halfTail N - halfTail (N + 1) = 4 / ((2 : ℝ) * N + 1 + 1) ^ 3 := by
  let f (j : ℕ) : ℝ := 1 / (j : ℝ) ^ 3
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3 : ℕ))
  have hs' : Summable (fun j : ℕ ↦ f (j + (N + 1))) :=
    (summable_nat_add_iff (f := f) (N + 1)).mpr hf
  have hs : Summable (fun j : ℕ ↦ f (N + j + 1)) := by
    exact hs'.congr fun j ↦ congrArg f (show j + (N + 1) = N + j + 1 by omega)
  have heq : (∑' j, f (N + j + 1)) = f (N + 1) + (∑' j, f (N + 1 + j + 1)) := by
    calc
      _ = f (N + 1) + (∑' j, f (N + (j + 1) + 1)) := hs.tsum_eq_zero_add
      _ = _ := congrArg (f (N + 1) + ·) (tsum_congr fun j ↦ congrArg f (by omega))
  change (∑' j, f (N + j + 1)) / 2 - (∑' j, f (N + 1 + j + 1)) / 2 = _
  rw [heq]
  simp only [f, Nat.cast_add, Nat.cast_one]
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  have htwo : 0 < (2 : ℝ) * N + 1 + 1 := by positivity
  field_simp
  ring

private theorem tendsto_halfTail : Tendsto halfTail atTop (𝓝 0) := by
  have h := (tendsto_sum_nat_add (fun j : ℕ ↦ 1 / (((j + 1 : ℕ) : ℝ) ^ 3))).div_const 2
  change Tendsto (fun n : ℕ ↦ (∑' j : ℕ, 1 / (((n + j + 1 : ℕ) : ℝ) ^ 3)) / 2)
    atTop (𝓝 0)
  simpa only [Nat.add_comm, zero_div] using h

private theorem tendsto_lower_upper :
    Tendsto (fun n : ℕ ↦ lower (2 * (n : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ upper (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hi : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht
  have hterm (c : ℝ) (k : ℕ) :
      Tendsto (fun n : ℕ ↦ c / (2 * (n : ℝ) + 1) ^ (k + 1)) atTop (𝓝 0) := by
    simpa only [inv_pow, div_eq_mul_inv, zero_pow (Nat.succ_ne_zero k), mul_zero] using
      (tendsto_const_nhds (x := c)).mul (hi.pow (k + 1))
  have hl : Tendsto (fun n : ℕ ↦ lower (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [lower, div_mul_eq_div_div, sub_zero, add_zero] using
      (((hterm 1 1).sub (hterm 1 3)).add (hterm (7 / 3) 5)).sub (hterm (31 / 3) 7)
  exact ⟨hl, by
    simpa only [upper, div_mul_eq_div_div, add_zero] using hl.add (hterm (381 / 5) 9)⟩

private theorem lt_zero_of_steps {f : ℕ → ℝ} {N : ℕ} (hf : Tendsto f atTop (𝓝 0))
    (hstep : ∀ n, N ≤ n → f n < f (n + 1)) : f N < 0 := by
  have hmono : StrictMono (fun k : ℕ ↦ f (k + N)) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      simpa only [Nat.add_right_comm k 1 N] using hstep (k + N) (Nat.le_add_left N k)
  have hlim := hf.comp (tendsto_add_atTop_nat N)
  have hfirst : f N < f (1 + N) := by
    simpa only [zero_add] using hmono (show (0 : ℕ) < 1 by decide)
  exact hfirst.trans_le (hmono.monotone.ge_of_tendsto hlim 1)

/-- The half-tail lies strictly between the rational bounds for each positive index. -/
theorem halfTail_bounds (N : ℕ) (hN : 1 ≤ N) :
    lower (2 * (N : ℝ) + 1) < halfTail N ∧
      halfTail N < upper (2 * (N : ℝ) + 1) := by
  have hsteps (n : ℕ) (hn : N ≤ n) :
      lower (2 * (n : ℝ) + 1) - lower (2 * ((n + 1 : ℕ) : ℝ) + 1) <
          halfTail n - halfTail (n + 1) ∧
        halfTail n - halfTail (n + 1) <
          upper (2 * (n : ℝ) + 1) - upper (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
    rw [halfTail_step, Nat.cast_add, Nat.cast_one]
    rw [show 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 1 + 2 by ring]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
    exact step_bounds (by linarith)
  obtain ⟨hl, hu⟩ := tendsto_lower_upper
  constructor
  · apply sub_neg.mp
    refine lt_zero_of_steps (f := fun n ↦ lower (2 * (n : ℝ) + 1) - halfTail n) ?_ ?_
    · simpa only [sub_self] using hl.sub tendsto_halfTail
    · intro n hn
      linarith [(hsteps n hn).1]
  · apply sub_neg.mp
    refine lt_zero_of_steps (f := fun n ↦ halfTail n - upper (2 * (n : ℝ) + 1)) ?_ ?_
    · simpa only [sub_self] using tendsto_halfTail.sub hu
    · intro n hn
      linarith [(hsteps n hn).2]

end D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail
