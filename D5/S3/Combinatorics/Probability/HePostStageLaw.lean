/- GID: D5/S3/Combinatorics/Probability/HePostStageLaw
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/HePostStageLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact stage transitions and visit weights for the He–Post greedy binary queue. -/

import D5.S3.Combinatorics.Probability.HePostGreedyQueue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weights use the fair finite input law of He and Post, arXiv:2512.12077v1. -/

namespace D5.S3.Combinatorics.Probability.HePostGreedyQueue

noncomputable section

/-- The fair probability of ending at a queue after a fixed number of bits. -/
def q (n : ℕ) (queue : List Bool) : ℝ :=
  Nat.card (Ending n queue) / (2 : ℝ) ^ n

/-- The probability of ending at a queue during the first excursion. -/
def r (j : ℕ) (queue : List Bool) : ℝ :=
  Nat.card (ExcursionEnding (2 * j + queue.length) queue) / (2 : ℝ) ^ (2 * j + queue.length)

/-- The probability of an empty queue at time `2*t`. -/
def u (t : ℕ) : ℝ := q (2 * t) []

/-- The last-empty renewal in fair probabilities, at fixed endpoint length. -/
theorem q_renewal (t : ℕ) (queue : List Bool) :
    q (2 * t + queue.length) queue = ∑ j : Fin (t + 1), u (t - j.val) * r j.val queue := by
  unfold q u r
  simp only [q, card_ending_renewal, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  simp only [Nat.cast_mul]
  have hexp : 2 * t + queue.length = 2 * (t - j.val) + (2 * j.val + queue.length) := by omega
  rw [hexp, pow_add (2 : ℝ), mul_inv]
  ring

/-- Exit to length `k` from length `l+1`, in fair input probability. -/
def exitMass (l k : ℕ) : ℝ :=
  ((l + k).choose k : ℝ) / 2 ^ (l + k + 1)

/-- The fair probability of the finite words completing a stage at length `k`. -/
theorem exitMass_eq_count (bit : Bool) (l k : ℕ) :
    exitMass l k =
      (Nat.card {input : List.Vector Bool (l + k + 1) // StageExit bit l k input.val} : ℝ) /
        2 ^ (l + k + 1) := by
  rw [card_stage_exit, exitMass]

/-- The probability of a stage visit requiring `d` matches and `b` mismatches. -/
def visitMass (d b : ℕ) : ℝ :=
  ((d + b).choose b : ℝ) / 2 ^ (d + b)

/-- The stage visit probability for fair words, including visits at entry. -/
theorem visitMass_eq_count (bit : Bool) (a d b : ℕ) (ha : 0 < a) :
    visitMass d b =
      (Nat.card {input : List.Vector Bool (d + b) //
        StageOpen bit (a + d) input.val ∧
          run (twoRuns bit (a + d) 0) input.val = twoRuns bit a b} : ℝ) / 2 ^ (d + b) := by
  rw [card_stage_visit bit a d b ha, visitMass]

/-- Distribution of the positive stage lengths, indexed by length minus one. -/
def lengthMass (h l : ℕ) : ℝ :=
  (h : ℝ) ^ l / ((h : ℝ) + 1) ^ (l + 2)

private def stageRatio (h : ℕ) : ℝ := (h : ℝ) / (2 * ((h : ℝ) + 1))

private theorem norm_stageRatio_lt_one (h : ℕ) : ‖stageRatio h‖ < 1 := by
  rw [stageRatio, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) h]

private theorem one_sub_stageRatio (h : ℕ) :
    1 - stageRatio h = ((h : ℝ) + 2) / (2 * ((h : ℝ) + 1)) := by
  unfold stageRatio
  field_simp
  ring

private theorem geometric_factor (h n : ℕ) :
    (1 / (2 : ℝ) ^ n) * (1 / (1 - stageRatio h) ^ n) =
      ((h : ℝ) + 1) ^ n / ((h : ℝ) + 2) ^ n := by
  have he : 2 * (1 - stageRatio h) = ((h : ℝ) + 2) / ((h : ℝ) + 1) := by
    rw [one_sub_stageRatio]
    field_simp
  rw [one_div_mul_one_div, ← mul_pow, he, div_pow, one_div_div]

/-- The stage transition carries the positive-length mass at index `h` to
the positive-length mass at index `h+1`. Length-zero exits terminate the excursion. -/
theorem hasSum_lengthMass_mul_exitMass (h k : ℕ) :
    HasSum (fun l => lengthMass h l * exitMass l (k + 1)) (lengthMass (h + 1) k) := by
  let c : ℝ := (1 / ((h : ℝ) + 1) ^ 2) * (1 / (2 : ℝ) ^ (k + 2))
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one (k + 1)
    (norm_stageRatio_lt_one h)).mul_left c
  convert hs using 1
  · funext l
    unfold lengthMass exitMass stageRatio c
    rw [show l + (k + 1) + 1 = l + (k + 2) by omega, pow_add (2 : ℝ),
      pow_add ((h : ℝ) + 1), div_pow, mul_pow]
    field_simp
  · unfold lengthMass c
    rw [mul_assoc, geometric_factor]
    push_cast
    rw [show (h : ℝ) + 1 + 1 = (h : ℝ) + 2 by ring, pow_add ((h : ℝ) + 1)]
    have hp : ((h : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp

/-- The contribution of a stage index after accounting for the fair initial
color. All exponents are natural. -/
def stageContribution (h a b : ℕ) : ℝ :=
  (h : ℝ) ^ (a - 1) * ((h : ℝ) + 1) ^ b /
    (((h : ℝ) + 1) ^ a * ((h : ℝ) + 2) ^ (b + 1))

/-- Summing the visit weights over possible positive starting lengths gives
one term of the He–Post series. The factor one half accounts for the head color. -/
theorem hasSum_lengthMass_mul_visitMass (h a b : ℕ) (ha : 0 < a) :
    HasSum (fun d => (1 / 2 : ℝ) * lengthMass h (a - 1 + d) * visitMass d b)
      (stageContribution h a b) := by
  let c : ℝ := ((h : ℝ) ^ (a - 1) / ((h : ℝ) + 1) ^ (a + 1)) * (1 / (2 : ℝ) ^ (b + 1))
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one b
    (norm_stageRatio_lt_one h)).mul_left c
  convert hs using 1
  · funext d
    unfold lengthMass visitMass stageRatio c
    rw [show a - 1 + d + 2 = d + (a + 1) by omega, pow_add (h : ℝ),
      pow_add ((h : ℝ) + 1), div_pow, mul_pow, pow_add (2 : ℝ), pow_succ (2 : ℝ)]
    field_simp
  · unfold stageContribution c
    rw [mul_assoc, geometric_factor, pow_succ ((h : ℝ) + 1) a,
      pow_succ ((h : ℝ) + 1) b]
    have hp : ((h : ℝ) + 1) ≠ 0 := by positivity
    field_simp

end

end D5.S3.Combinatorics.Probability.HePostGreedyQueue
