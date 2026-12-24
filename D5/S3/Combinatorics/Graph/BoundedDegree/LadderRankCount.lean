/- GID: D5/S3/Combinatorics/Graph/BoundedDegree/LadderRankCount
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/BoundedDegree/LadderRankCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Basic]
   utility: none
   digest: A binomial rank formula with the parity constraint for singleton ends. -/

import D5.S3.Combinatorics.Graph.BoundedDegree.LadderJammed
import Mathlib.Data.Nat.Choose.Basic

/-! # Binomial rank counts with optional singleton ends -/

set_option autoImplicit false

open scoped BigOperators

namespace Parking.Ladder

private def suffix (m : ℕ) (right : Option Bool) (row : Bool) (k : ℕ) : ℕ :=
  ∑ b : Choice, transfer (columns m none right) (some row) b k

private theorem transfer_conflict (rows : List (Finset Bool)) (row : Bool) (k : ℕ) :
    transfer rows (some row) (some row) k = 0 := by
  cases rows <;> simp [transfer, Step]

-- The first chosen row is opposite the previous row, with zero or one empty columns between.
private theorem suffix_two (m : ℕ) (right : Option Bool) (row : Bool) (k : ℕ) :
    suffix (m + 2) right row (k + 1) =
      suffix (m + 1) right (!row) k + suffix m right (!row) k := by
  cases row <;>
    simp [suffix, columns, List.replicate_succ, transfer, Step, Bool.forall_bool]
  all_goals simp only [transfer_conflict, zero_add, add_zero]
  all_goals ac_rfl

private theorem suffix_zero (m : ℕ) (right : Option Bool) (row : Bool) :
    suffix (m + 1) right row 0 = 0 := by
  cases row <;> cases m <;> cases right <;>
    simp [suffix, columns, List.replicate_succ, transfer, Step, Bool.forall_bool]

private def placements (length slots rank : ℕ) : ℕ :=
  if rank ≤ length then slots.choose (length - rank) else 0

private theorem placements_shift (n s k : ℕ) :
    placements (n + 1) s (k + 1) = placements n s k := by
  simp [placements]

private theorem placements_pascal (n s k : ℕ) :
    placements (n + 2) (s + 1) (k + 1) =
      placements (n + 1) s k + placements n s k := by
  unfold placements
  by_cases hk : k ≤ n
  · simp only [ite_eq_left (show k + 1 ≤ n + 2 by omega),
      ite_eq_left (show k ≤ n + 1 by omega), ite_eq_left hk]
    rw [show n + 2 - (k + 1) = (n - k) + 1 by omega, Nat.choose_succ_succ,
      show n + 1 - k = (n - k) + 1 by omega, Nat.add_comm]
  · by_cases h : k = n + 1
    · subst k
      simp
    · have h' : n + 1 < k := by omega
      simp [Nat.not_le_of_gt h', Nat.not_le_of_gt (show n < k by omega),
        Nat.not_le_of_gt (show n + 2 < k + 1 by omega)]

private def turn (row : Bool) (k : ℕ) : Bool :=
  if k % 2 = 0 then row else !row

private theorem turn_succ (row : Bool) (k : ℕ) : turn row (k + 1) = turn (!row) k := by
  unfold turn
  by_cases h : k % 2 = 0
  · simp [h, show (k + 1) % 2 ≠ 0 by omega]
  · simp [h, show (k + 1) % 2 = 0 by omega]

private def agrees (right : Option Bool) (row : Bool) : Prop :=
  ∀ q ∈ right, q = row

private instance (right : Option Bool) (row : Bool) : Decidable (agrees right row) := by
  cases right <;> simp only [agrees, Option.mem_def, reduceCtorEq, IsEmpty.forall_iff,
    Option.some.injEq, forall_eq'] <;> infer_instance

private theorem suffix_formula (m : ℕ) (right : Option Bool) (row : Bool) (k : ℕ) :
    suffix m right row k =
      if agrees right (turn row k) then
        placements (m + right.toList.length) (k + right.toList.length) k
      else 0 := by
  induction m using Nat.twoStepInduction generalizing row k with
  | zero =>
    cases right with
    | none =>
      cases k <;> simp [suffix, columns, transfer, agrees, placements]
    | some q =>
      cases q <;> cases row <;> rcases k with _ | _ | k <;>
        simp [suffix, columns, transfer, agrees, placements, Step, turn]
  | one =>
    cases right with
    | none =>
      cases row <;> rcases k with _ | _ | k <;>
        simp [suffix, columns, transfer, agrees, placements, Step, Bool.forall_bool]
    | some q =>
      cases q <;> cases row <;> rcases k with _ | _ | _ | k <;>
        simp [suffix, columns, transfer, agrees, placements, Step, turn,
          Bool.forall_bool]
  | more m ih₀ ih₁ =>
    cases k with
    | zero =>
      rw [suffix_zero]
      split
      · symm
        apply Nat.choose_eq_zero_of_lt
        simp
      · rfl
    | succ k =>
      rw [suffix_two, ih₀, ih₁, turn_succ]
      by_cases h : agrees right (turn (!row) k)
      · simp only [ite_eq_left h]
        simpa only [Nat.add_right_comm] using
          (placements_pascal (m + right.toList.length) (k + right.toList.length) k).symm
      · simp [h]

private def histogram (rows : List (Finset Bool)) (k : ℕ) : ℕ :=
  ∑ b : Choice, transfer rows none b k

private theorem full_left (m : ℕ) (right : Option Bool) (k : ℕ) :
    histogram (columns (m + 1) none right) (k + 1) =
      suffix m right true k + suffix m right false k := by
  simp [histogram, suffix, columns, List.replicate_succ,
    transfer, Step, Bool.forall_bool]
  simp only [transfer_conflict, zero_add, add_zero]

-- The starting row is forced whether the left singleton is occupied or dominated.
private theorem singleton_left (m : ℕ) (left : Bool) (right : Option Bool) (k : ℕ) :
    histogram (columns (m + 1) (some left) right) (k + 1) =
      suffix (m + 1) right left k + suffix m right left k := by
  cases left <;>
    simp [histogram, suffix, columns, List.replicate_succ,
      transfer, Step, Bool.forall_bool]
  all_goals simp only [transfer_conflict, zero_add, add_zero]
  all_goals ac_rfl

private def orientations (left right : Option Bool) (steps : ℕ) : ℕ :=
  match left, right with
  | none, none => 2
  | some l, some r => if r = turn l steps then 1 else 0
  | _, _ => 1

/-- The binomial rank count, with the orientation factor imposed by the ends. -/
def rankFormula (m : ℕ) (left right : Option Bool) (k : ℕ) : ℕ :=
  let e := left.toList.length + right.toList.length
  match k with
  | 0 => if m + e = 0 then 1 else 0
  | j + 1 => orientations left right j * placements (m + e) (j + e) (j + 1)

private theorem zero_rank (m : ℕ) (left right : Option Bool) :
    histogram (columns m left right) 0 = rankFormula m left right 0 := by
  cases left <;> cases m <;> cases right <;>
    simp [histogram, rankFormula, columns, List.replicate_succ, transfer, Step,
      Bool.forall_bool]

/-- Both singleton rows constrain the parity of a positive rank. The formula
also covers the empty strip and singleton ends with no full columns. -/
theorem jammedRankCount_columns (m : ℕ) (left right : Option Bool) (k : ℕ) :
    jammedRankCount (columns m left right) k = rankFormula m left right k := by
  rw [jammedRankCount_eq_transfer]
  change histogram (columns m left right) k = _
  cases k with
  | zero => exact zero_rank m left right
  | succ k =>
    cases m with
    | zero =>
      cases left <;> cases right <;>
        rcases k with _ | _ | k <;>
        simp [histogram, rankFormula, columns, transfer, Step, orientations, turn, placements,
          Option.some.injEq]
      all_goals
        rename_i l r
        cases l <;> cases r <;> decide
    | succ m =>
      cases left with
      | none =>
        rw [full_left, suffix_formula, suffix_formula]
        cases right with
        | none =>
          simp [rankFormula, orientations, agrees, two_mul, placements_shift]
        | some r =>
          cases r <;> by_cases h : k % 2 = 0 <;>
            simp [rankFormula, orientations, agrees, Option.mem_def, turn, h, placements_shift]
      | some row =>
        rw [singleton_left, suffix_formula, suffix_formula]
        cases right with
        | none =>
          simp [rankFormula, orientations, agrees]
          exact (placements_pascal m k k).symm
        | some r =>
          by_cases h : r = turn row k
          · simp [rankFormula, orientations, agrees, Option.mem_def, h]
            exact (placements_pascal (m + 1) (k + 1) k).symm
          · simp [rankFormula, orientations, agrees, Option.mem_def, h]

end Parking.Ladder
