/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/MatchingPartition
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Give a compatibility-weighted lower bound for the centered count. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalLower

open D5.S3.Combinatorics.CrosswordRookCounts
open scoped BigOperators Nat

set_option autoImplicit false

open private card_unmatched_le card_unmatched_add card_matching_le card_acrossChoice_diagonal from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalChoices

open private card_downChoice_diagonal card_matchingPlacements_diagonal rookCount_eq_sum_matchingPlacements_diagonal centralLeft_le centralRight_room centralLeft_le_right diagonalBase_pos rookCount_centered_zero from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalLower

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

variable {n k : ℕ}

/-- The cost of restoring the omitted indices is at most one pool size per index. -/
private theorem restore_choices {a b k j : ℕ} (hj : j ≤ k) (hab : a ≤ b) :
    a.descFactorial k ≤ a.descFactorial j * b ^ (k - j) := by
  rw [← Nat.descFactorial_mul_descFactorial hj, Nat.mul_comm ((a - j).descFactorial (k - j))]
  exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left (by omega) _))

private theorem restore_side_choices {a b k t p q : ℕ} (hab : a ≤ b)
    (hp : p ≤ k) (hq : q ≤ k) (ht : t ≤ 2 * k) (he : p + q = 2 * k - t) :
    a.descFactorial k * b.descFactorial k ≤
      (a.descFactorial p * b.descFactorial q) * b ^ t := by
  calc
    _ ≤ (a.descFactorial p * b ^ (k - p)) * (b.descFactorial q * b ^ (k - q)) :=
      Nat.mul_le_mul (restore_choices hp hab) (restore_choices hq le_rfl)
    _ = _ := by
      rw [show t = (k - p) + (k - q) by omega, pow_add]
      ac_rfl

private theorem factorial_growth (m t : ℕ) : m ! * (m + 1) ^ t ≤ (m + t)! := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← Nat.mul_assoc, show m + (t + 1) = (m + t) + 1 by omega,
      Nat.factorial_succ, Nat.mul_comm (m + t + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- Each special intersection removes one choice on each side of the factorization
and increases the residual factorial by one step. -/
private theorem centered_matching_fiber_cleared (h : 3 * k ≤ n)
    (E : SpecialMatchings (centeredDiagonal n k)) :
    diagonalBase n k * (n - 3 * k + 1) ^ E.val.card ≤
      Fintype.card (MatchingPlacements E) * ((centralRight n k)^2) ^ E.val.card := by
  unfold centeredDiagonal at E ⊢
  let a := centralLeft n k
  let b := centralRight n k
  let t := E.val.card
  let p := a.descFactorial k * b.descFactorial k
  have hl := centralLeft_le h
  have hr := centralRight_room h
  have hab : a ≤ b := centralLeft_le_right (by omega)
  have hb : a + k ≤ n := by omega
  have ht : t ≤ 2 * k := card_matching_le (E := E) hb
  have hA : p ≤ Fintype.card (AcrossChoices E) * b^t := by
    rw [card_acrossChoice_diagonal hl hr]
    exact restore_side_choices hab (card_unmatched_le hb false) (card_unmatched_le hb true)
      ht (card_unmatched_add hb)
  have hD : p ≤ Fintype.card (DownChoices E) * b^t := by
    rw [card_downChoice_diagonal hl hr]
    apply restore_side_choices hab (card_unmatched_le hb false) (card_unmatched_le hb true) ht
    simpa [flipMatching] using (card_unmatched_add (E := flipMatching E) hb)
  rw [card_matchingPlacements_diagonal hl hr]
  change p^2 * (n - 3 * k)! * (n - 3 * k + 1)^t ≤
    Fintype.card (AcrossChoices E) * Fintype.card (DownChoices E) *
      (n - 3 * k + t)! * (b^2)^t
  calc
    _ = (p * p) * ((n - 3 * k)! * (n - 3 * k + 1)^t) := by ring
    _ ≤ ((Fintype.card (AcrossChoices E) * b^t) *
        (Fintype.card (DownChoices E) * b^t)) * (n - 3 * k + t)! :=
      Nat.mul_le_mul (Nat.mul_le_mul hA hD) (factorial_growth _ _)
    _ = _ := by rw [pow_two b, mul_pow]; ring

/-- Activity assigned to each possible special-intersection rook. -/
def diagonalActivity (n k : ℕ) : ℚ := (n - 3 * k + 1 : ℕ) / ((centralRight n k : ℚ)^2)

private theorem centered_matching_fiber_lower (h : 3 * k ≤ n)
    (E : SpecialMatchings (centeredDiagonal n k)) :
    diagonalActivity n k ^ E.val.card ≤
      (Fintype.card (MatchingPlacements E) : ℚ) / diagonalBase n k := by
  have hbase : (0 : ℚ) < diagonalBase n k := by exact_mod_cast diagonalBase_pos h
  have hpower : (0 : ℚ) < ((centralRight n k : ℚ)^2) ^ E.val.card := by
    by_cases hR : 0 < centralRight n k
    · exact pow_pos (pow_pos (by exact_mod_cast hR) _) _
    · have hk : k = 0 := by
        have hL := centralLeft_le h
        have hLR := centralLeft_le_right (n := n) (k := k) (by omega)
        omega
      have hb := centralRight_room h
      have ht := card_matching_le (E := E) (show centralLeft n k + k ≤ n by omega)
      rw [show E.val.card = 0 by omega, pow_zero]
      exact zero_lt_one
  have hcleared := centered_matching_fiber_cleared h E
  apply (le_div_iff₀ hbase).mpr
  rw [diagonalActivity, div_pow, div_mul_eq_mul_div, div_le_iff₀ hpower, mul_comm _ (diagonalBase n k : ℚ)]
  exact_mod_cast hcleared

/-- The normalized count dominates the whole weighted special-matching partition sum. -/
private theorem centered_matching_partition_le (h : 3 * k ≤ n) :
    (∑ E : SpecialMatchings (centeredDiagonal n k), diagonalActivity n k ^ E.val.card) ≤
      (rookCount (centeredDiagonal n k) : ℚ) / diagonalBase n k := by
  classical
  change _ ≤ (rookCount (diagonal n (centralLeft n k) k) : ℚ) / diagonalBase n k
  rw [rookCount_eq_sum_matchingPlacements_diagonal (centralLeft_le h) (centralRight_room h),
    Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun E _ => centered_matching_fiber_lower h E

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
