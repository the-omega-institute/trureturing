/- GID: D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence
   generality: I
   mirror-B: D5/B/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Barker's recurrence for strictly increasing binary rows and Gram rows. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Lex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The increasing binary Gram-row recurrence (OEIS A181270) -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence

open scoped BigOperators

private abbrev Column := Bool × Bool
private abbrev Triple := Bool × Bool × Bool

private def rowsIncreasing {n : Nat} (m : Fin n → Column) : Prop :=
  List.Lex (· < ·) (List.ofFn fun i => (m i).1) (List.ofFn fun i => (m i).2)

private instance {n : Nat} (m : Fin n → Column) : Decidable (rowsIncreasing m) :=
  inferInstanceAs (Decidable (List.Lex (· < ·) _ _))

/-- The binary dot product, using conjunction for multiplication and XOR for addition in F₂. -/
private def dot {n : Nat} (x y : Fin n → Bool) : Bool :=
  (List.ofFn fun i => x i && y i).foldr Bool.xor false

/-- The independent entries of the symmetric binary Gram matrix in order (p, q, r). -/
private def gram {n : Nat} (m : Fin n → Column) : Triple :=
  let x := fun i => (m i).1
  let y := fun i => (m i).2
  (dot x x, dot x y, dot y y)

private def gramIncreasing (t : Triple) : Prop :=
  List.Lex (· < ·) [t.1, t.2.1] [t.2.1, t.2.2]

private instance (t : Triple) : Decidable (gramIncreasing t) :=
  inferInstanceAs (Decidable (List.Lex (· < ·) _ _))

/-- The number of binary 2-by-n matrices with strictly increasing input and Gram rows. -/
def a181270 (n : Nat) : Nat :=
  (Finset.univ.filter fun m : Fin n → Bool × Bool =>
    rowsIncreasing m ∧ gramIncreasing (gram m)).card

private def addTriple (s t : Triple) : Triple :=
  (s.1 ^^ t.1, s.2.1 ^^ t.2.1, s.2.2 ^^ t.2.2)

private def columnGram (b : Column) : Triple :=
  (b.1, b.1 && b.2, b.2)

private theorem gram_cons {n : Nat} (b : Column) (m : Fin n → Column) :
    gram (Fin.cons b m) = addTriple (columnGram b) (gram m) := by
  simp [gram, dot, addTriple, columnGram, List.ofFn_succ]

private theorem rowsIncreasing_cons {n : Nat} (b : Column) (m : Fin n → Column) :
    rowsIncreasing (Fin.cons b m) ↔ b.1 < b.2 ∨ (b.1 = b.2 ∧ rowsIncreasing m) := by
  rcases b with ⟨x, y⟩
  cases x <;> cases y
  · simp [rowsIncreasing, List.ofFn_succ, List.lex_cons_iff]
  · simp only [rowsIncreasing, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    exact iff_of_true (List.Lex.rel (by decide)) (Or.inl (by decide))
  · constructor
    · intro h
      simp only [rowsIncreasing, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] at h
      cases h with
      | rel h => exact (by decide : ¬ (true < false)) h |>.elim
    · simp
  · simp [rowsIncreasing, List.ofFn_succ, List.lex_cons_iff]

private def sign (b : Bool) : Int := if b then -1 else 1

private def character (mask t : Triple) : Int :=
  sign (mask.1 && t.1) * sign (mask.2.1 && t.2.1) * sign (mask.2.2 && t.2.2)

private theorem character_add (mask s t : Triple) :
    character mask (addTriple s t) = character mask s * character mask t := by
  revert mask s t
  decide +kernel

/-- The sum of a character on the increasing Gram triples 001, 010 and 011. -/
private def coefficient (mask : Triple) : Int :=
  if mask.2 = (false, false) then 3 else -1

private theorem indicator_expansion (t : Triple) :
    (8 : Int) * (if gramIncreasing t then 1 else 0) =
      ∑ mask : Triple, coefficient mask * character mask t := by
  revert t
  decide +kernel

private def weight {n : Nat} (mask : Triple) (m : Fin n → Column) : Int :=
  character mask (gram m)

private def unrestricted (mask : Triple) (n : Nat) : Int :=
  ∑ m : Fin n → Column, weight mask m

private def increasing (mask : Triple) (n : Nat) : Int :=
  ∑ m : Fin n → Column, if rowsIncreasing m then weight mask m else 0

private theorem sum_columns {n : Nat} (f : (Fin (n + 1) → Column) → Int) :
    ∑ m, f m = ∑ b : Column, ∑ m : Fin n → Column, f (Fin.cons b m) := by
  calc
    ∑ m, f m = ∑ p : Column × (Fin n → Column), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ => Column)).symm _ _ fun m => by simp
    _ = _ := Fintype.sum_prod_type' (fun b m => f (Fin.cons b m))

private def prefixWeight (mask : Triple) : Int :=
  1 + sign (mask.1 ^^ mask.2.1 ^^ mask.2.2)

private def differenceWeight (mask : Triple) : Int := sign mask.2.2

private def suffixWeight (mask : Triple) : Int :=
  prefixWeight mask + sign mask.1 + sign mask.2.2

private theorem unrestricted_succ (mask : Triple) (n : Nat) :
    unrestricted mask (n + 1) = suffixWeight mask * unrestricted mask n := by
  simp only [unrestricted, sum_columns, weight, gram_cons, character_add, ← Finset.mul_sum,
    ← Finset.sum_mul]
  congr 1
  revert mask
  decide +kernel

private theorem increasing_succ (mask : Triple) (n : Nat) :
    increasing mask (n + 1) =
      differenceWeight mask * unrestricted mask n + prefixWeight mask * increasing mask n := by
  have not_lt : ¬ (true < false) := by decide
  have factor (a : Int) :
      (∑ m : Fin n → Column, if rowsIncreasing m then a * weight mask m else 0) =
        a * ∑ m : Fin n → Column, if rowsIncreasing m then weight mask m else 0 := by
    rw [Finset.mul_sum]
    simp only [mul_ite, mul_zero]
  have cons_weight (b : Column) (m : Fin n → Column) :
      weight mask (Fin.cons b m) = character mask (columnGram b) * weight mask m := by
    simp only [weight, gram_cons, character_add]
  -- The head columns 11 and 00 retain the order test, and 01 removes it.
  have h : character mask (columnGram (true, true)) +
      character mask (columnGram (false, false)) = prefixWeight mask := by
    rcases mask with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide +kernel
  have hd : character mask (columnGram (false, true)) = differenceWeight mask := by
    rcases mask with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide +kernel
  rw [← h, ← hd]
  simp only [increasing, unrestricted, sum_columns, Fintype.sum_prod_type, Fintype.sum_bool,
    rowsIncreasing_cons, not_lt, Bool.false_lt_true, lt_irrefl, Bool.true_eq_false,
    true_and, false_and, true_or, false_or, ite_true, ite_false, Finset.sum_const_zero, add_zero,
    cons_weight, factor, ← Finset.mul_sum]
  ring

/-- The geometric convolution at width n, with no first difference at width zero. -/
private def convolution (u w : Int) : Nat → Int
  | 0 => 0
  | n + 1 => w ^ n + u * convolution u w n

private theorem unrestricted_eq (mask : Triple) (n : Nat) :
    unrestricted mask n = suffixWeight mask ^ n := by
  induction n with
  | zero => simp [unrestricted, weight, gram, dot, character, sign]
  | succ n ih => rw [unrestricted_succ, ih, pow_succ']

private theorem increasing_eq (mask : Triple) (n : Nat) :
    increasing mask n =
      differenceWeight mask * convolution (prefixWeight mask) (suffixWeight mask) n := by
  induction n with
  | zero => simp [increasing, rowsIncreasing, convolution]
  | succ n ih => rw [increasing_succ, unrestricted_eq, ih, convolution]; ring

private theorem weighted_count (n : Nat) :
    8 * (a181270 n : Int) = ∑ mask : Triple, coefficient mask * increasing mask n := by
  rw [a181270, ← Finset.sum_boole, Finset.mul_sum]
  simp only [increasing, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : rowsIncreasing m
  · simpa [hm, weight] using indicator_expansion (gram m)
  · simp [hm]

private theorem aggregate (n : Nat) :
    8 * (a181270 n : Int) =
      4 * convolution 0 0 n + 3 * convolution 2 4 n + convolution 0 (-2) n := by
  rw [weighted_count]
  simp only [increasing_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  have h : convolution 2 0 n = convolution 0 2 n := by
    cases n with
    | zero => rfl
    | succ n =>
      induction n with
      | zero => norm_num [convolution]
      | succ n ih =>
        rw [convolution, ih, convolution, convolution, pow_succ]
        simp
        ring
  simp [coefficient, differenceWeight, prefixWeight, suffixWeight, sign, h] <;> ring

private theorem convolution_two_four (n : Nat) :
    2 * convolution 2 4 n = (4 : Int) ^ n - 2 ^ n := by
  induction n with
  | zero => norm_num [convolution]
  | succ n ih =>
    rw [convolution, pow_succ, pow_succ]
    linear_combination 2 * ih

private theorem count_closed (n : Nat) (hn : 2 ≤ n) :
    16 * (a181270 n : Int) = 3 * 4 ^ n - 3 * 2 ^ n - (-2 : Int) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h := aggregate (k + 2)
  have hg := convolution_two_four (k + 2)
  have h₀ : convolution 0 0 (k + 2) = 0 := by simp [convolution, pow_succ]
  have hneg : convolution 0 (-2) (k + 2) = (-2) ^ (k + 1) := by simp [convolution]
  rw [h₀, hneg] at h
  simp only [pow_succ] at h hg ⊢
  linear_combination 2 * h + 3 * hg

/-- Barker's recurrence for A181270, with the negative term moved to the left. -/
theorem result (n : Nat) (hn : 5 ≤ n) :
    a181270 n + 16 * a181270 (n - 3) = 4 * a181270 (n - 1) + 4 * a181270 (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h₂ := count_closed (k + 2) (by omega)
  have h₃ := count_closed (k + 3) (by omega)
  have h₄ := count_closed (k + 4) (by omega)
  have h₅ := count_closed (k + 5) (by omega)
  rw [show k + 5 - 3 = k + 2 by omega, show k + 5 - 1 = k + 4 by omega,
    show k + 5 - 2 = k + 3 by omega]
  suffices (a181270 (k + 5) : Int) + 16 * a181270 (k + 2) =
      4 * a181270 (k + 4) + 4 * a181270 (k + 3) by exact_mod_cast this
  simp only [pow_add] at h₂ h₃ h₄ h₅
  apply (mul_right_inj' (by decide : (16 : Int) ≠ 0)).mp
  linear_combination h₅ + 16 * h₂ - 4 * h₄ - 4 * h₃

/-- At width four the left side exceeds the right side by eight. -/
theorem width_four_residual :
    let count := a181270
    count 4 + 16 * count 1 = 4 * count 3 + 4 * count 2 + 8 := by
  dsimp only
  have h₁ := aggregate 1
  have h₂ := count_closed 2 (by decide)
  have h₃ := count_closed 3 (by decide)
  have h₄ := count_closed 4 (by decide)
  norm_num [convolution] at h₁ h₂ h₃ h₄
  omega

end D5.S1.Words.Patterns.BarkerBinaryGramIncreasingRecurrence
