/- GID: D5/S1/Recurrence/Periodic/GudaySahinConjectureOne
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/GudaySahinConjectureOne
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.claim; result=D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.result; claim=D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.claim
   digest: A parity obstruction refutes the signed periodic recurrence formula. -/

/-
result
proof_shape: content
escape_witness: Fixed real data from integer rows with odd terms exactly at indices 1 modulo 4.
admission_basis: open-problem-resolution (#43339)
Direct frozen dependencies: none.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Güday–Sahin Conjecture 1

Emre Güday and Murat Sahin, *Linear Recurrence Relations Satisfied by the General
Conditional Sequences*, INTEGERS 26 (2026), A5.
Equation (1) is on p. 2, the zero-lag convention is in Example 4 on p. 11,
and Conjecture 1 is on p. 16.
https://math.colgate.edu/~integers/aa5/aa5.pdf
-/

namespace GudaySahinConjectureOne

private abbrev LagVector (r m : ℕ) := Fin r → Fin (m + 1)

private def rowIndex {r : ℕ} (hr : 0 < r) (n : ℕ) : Fin r :=
  ⟨n % r, Nat.mod_lt n hr⟩

/-- Row indices start at zero, so `lags 0` is the paper's first component. -/
private def admissible (r m : ℕ) (hr : 0 < r) (degree : ℕ) :
    Finset (LagVector r m) :=
  Finset.univ.filter fun lags =>
    (∑ i, (lags i).val) = degree ∧
      ∀ i : Fin r, i.val ≠ 0 → (lags i).val % r ≠ ((lags ⟨0, hr⟩).val + i.val) % r

private def lagProduct {R : Type*} [CommMonoid R] {r m : ℕ}
    (a : Fin r → Fin (m + 1) → R) (lags : LagVector r m) : R :=
  ∏ i, a i (lags i)

private def sign {R : Type*} [Ring R] (negative : Bool) : R :=
  if negative then -1 else 1

/-- Each vector has a unique total lag, so one Boolean per vector allows independent
choices of either sign in every coefficient, including degree zero. -/
private def coefficient {R : Type*} [CommRing R] {r m : ℕ} (hr : 0 < r)
    (a : Fin r → Fin (m + 1) → R) (negative : LagVector r m → Bool) (degree : ℕ) : R :=
  ∑ lags ∈ admissible r m hr degree, sign (negative lags) * lagProduct a lags

private def sourceRecurrence {R : Type*} [Semiring R] {r m : ℕ} (hr : 0 < r)
    (a : Fin r → Fin (m + 1) → R) (q : ℕ → R) : Prop :=
  ∀ n : ℕ, m ≤ n → q n = ∑ j : Fin m, a (rowIndex hr n) j.succ * q (n - j.succ.val)

private def signedRecurrenceAt {R : Type*} [CommRing R] {r m : ℕ} (hr : 0 < r)
    (a : Fin r → Fin (m + 1) → R) (q : ℕ → R)
    (negative : LagVector r m → Bool) (n : ℕ) : Prop :=
  q n = ∑ j : Fin m, coefficient hr a negative (j.succ.val * r) * q (n - j.succ.val * r)

/-- Conjecture 1 over the reals, with the signed recurrence required for every index at least `m * r`. -/
def claim : Prop :=
  ∀ (r m : ℕ) (hr : 0 < r), r < m →
    ∀ (a : Fin r → Fin (m + 1) → ℝ) (q : ℕ → ℝ),
      (∀ i, a i 0 = 1) → sourceRecurrence hr a q →
      ∃ negative : LagVector r m → Bool,
        ∀ n : ℕ, m * r ≤ n → signedRecurrenceAt hr a q negative n

/-- The same signed formula with an arbitrary starting index. -/
private def eventualClaim : Prop :=
  ∀ (r m : ℕ) (hr : 0 < r), r < m →
    ∀ (a : Fin r → Fin (m + 1) → ℝ) (q : ℕ → ℝ),
      (∀ i, a i 0 = 1) → sourceRecurrence hr a q →
      ∃ (negative : LagVector r m → Bool) (start : ℕ),
        ∀ n : ℕ, start ≤ n → signedRecurrenceAt hr a q negative n

private theorem map_lagProduct {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {r m : ℕ} (a : Fin r → Fin (m + 1) → R) (lags : LagVector r m) :
    f (lagProduct a lags) = lagProduct (fun i j => f (a i j)) lags := by
  simp [lagProduct, map_prod]

private theorem map_sign {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (b : Bool) :
    f (sign b) = sign b := by
  cases b <;> simp [sign]

private theorem map_coefficient {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {r m : ℕ} (hr : 0 < r) (a : Fin r → Fin (m + 1) → R)
    (negative : LagVector r m → Bool) (degree : ℕ) :
    f (coefficient hr a negative degree) =
      coefficient hr (fun i j => f (a i j)) negative degree := by
  simp [coefficient, map_sum, map_mul, map_sign, map_lagProduct]

private theorem sourceRecurrence_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {r m : ℕ} {hr : 0 < r} {a : Fin r → Fin (m + 1) → R} {q : ℕ → R}
    (h : sourceRecurrence hr a q) :
    sourceRecurrence hr (fun i j => f (a i j)) (fun n => f (q n)) := by
  intro n hn
  simpa [map_sum, map_mul] using congrArg f (h n hn)

private theorem signedRecurrenceAt_of_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) {r m : ℕ} {hr : 0 < r}
    {a : Fin r → Fin (m + 1) → R} {q : ℕ → R} {negative : LagVector r m → Bool} {n : ℕ}
    (h : signedRecurrenceAt hr (fun i j => f (a i j)) (fun n => f (q n)) negative n) :
    signedRecurrenceAt hr a q negative n := by
  unfold signedRecurrenceAt at *
  apply hf
  simpa [map_sum, map_mul, map_coefficient] using h

private def witnessEntry (row lag : ℕ) : ℤ :=
  if lag = 0 then 1
  else if row = 1 ∧ lag = 3 then 3
  else if row = 1 ∧ lag = 4 then 5
  else if row = 3 ∧ lag = 1 then 7
  else 2

private def witnessRow (i : Fin 4) (j : Fin 6) : ℤ := witnessEntry i.val j.val

private theorem rowIndex_val {r n : ℕ} (hr : 0 < r) : (rowIndex hr n).val = n % r := rfl

private def sequence (n : ℕ) : ℤ :=
  if h : 5 ≤ n then
    witnessRow (rowIndex (by decide : 0 < 4) n) 1 * sequence (n - 1) +
    witnessRow (rowIndex (by decide : 0 < 4) n) 2 * sequence (n - 2) +
    witnessRow (rowIndex (by decide : 0 < 4) n) 3 * sequence (n - 3) +
    witnessRow (rowIndex (by decide : 0 < 4) n) 4 * sequence (n - 4) +
    witnessRow (rowIndex (by decide : 0 < 4) n) 5 * sequence (n - 5)
  else if n = 1 then 1 else 2
termination_by n
decreasing_by all_goals omega

private theorem source_sequence :
    sourceRecurrence (by decide : 0 < 4) witnessRow sequence := by
  intro n hn
  conv_lhs => rw [sequence, dite_eq_left hn]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change _ = witnessRow _ 1 * sequence (n - 1) + (witnessRow _ 2 * sequence (n - 2) +
    (witnessRow _ 3 * sequence (n - 3) + (witnessRow _ 4 * sequence (n - 4) +
    witnessRow _ 5 * sequence (n - 5))))
  simp only [add_assoc]

private abbrev modTwo : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

private theorem sequence_parity (n : ℕ) :
    modTwo (sequence n) = if n % 4 = 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 5 ≤ n
    · have h1 := ih (n - 1) (by omega)
      have h2 := ih (n - 2) (by omega)
      have h3 := ih (n - 3) (by omega)
      have h4 := ih (n - 4) (by omega)
      have h5 := ih (n - 5) (by omega)
      rw [sequence, dite_eq_left hn]
      simp only [map_add, map_mul, h1, h2, h3, h4, h5]
      have shift (k : ℕ) (hk : k ≤ 5) : (n - k) % 4 = (n % 4 + 8 - k) % 4 := by
        omega
      simp only [shift 1 (by decide), shift 2 (by decide), shift 3 (by decide),
        shift 4 (by decide), shift 5 (by decide), witnessRow, rowIndex_val]
      have residues : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases residues with h | h | h | h
      all_goals
        simp only [h]
        decide
    · rw [sequence, dite_eq_right hn]
      have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases small with rfl | rfl | rfl | rfl | rfl <;> decide

private def oddProducts (degree : ℕ) : Finset (LagVector 4 5) :=
  (admissible 4 5 (by decide) degree).filter fun lags => modTwo (lagProduct witnessRow lags) = 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem odd_product_counts :
    ∀ j : Fin 5, (oddProducts (j.succ.val * 4)).card = if j = 0 then 2 else 0 := by
  decide +kernel

private theorem sign_mod_two (b : Bool) : modTwo (sign b) = 1 := by
  cases b <;> decide

private theorem lagProduct_mod_two (lags : LagVector 4 5) :
    modTwo (lagProduct witnessRow lags) =
      if modTwo (lagProduct witnessRow lags) = 1 then 1 else 0 := by
  generalize modTwo (lagProduct witnessRow lags) = x
  fin_cases x
  · change (0 : ZMod 2) = if (0 : ZMod 2) = 1 then 1 else 0
    decide
  · change (1 : ZMod 2) = if (1 : ZMod 2) = 1 then 1 else 0
    decide

private theorem coefficient_mod_two (negative : LagVector 4 5 → Bool) (degree : ℕ) :
    modTwo (coefficient (by decide : 0 < 4) witnessRow negative degree) =
      ((oddProducts degree).card : ZMod 2) := by
  simp only [coefficient, map_sum, map_mul, sign_mod_two, one_mul]
  rw [oddProducts, Finset.natCast_card_filter]
  exact Finset.sum_congr rfl (fun lags _ => lagProduct_mod_two lags)

private theorem coefficient_even (negative : LagVector 4 5 → Bool) (j : Fin 5) :
    modTwo (coefficient (by decide : 0 < 4) witnessRow negative (j.succ.val * 4)) = 0 := by
  rw [coefficient_mod_two, odd_product_counts]
  split <;> decide

private theorem witness_failure (negative : LagVector 4 5 → Bool) (n : ℕ)
    (hn : n % 4 = 1) :
    ¬ signedRecurrenceAt (by decide : 0 < 4) witnessRow sequence negative n := by
  intro h
  unfold signedRecurrenceAt at h
  have hmod := congrArg modTwo h
  rw [sequence_parity, ite_eq_left hn] at hmod
  simp only [map_sum, map_mul, coefficient_even, zero_mul, Finset.sum_const_zero] at hmod
  exact one_ne_zero hmod

/-- The displayed signed coefficients fail at arbitrarily large indices for fixed data. -/
private theorem eventual_result : ¬ eventualClaim := by
  intro h
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  have hzero : ∀ i, f (witnessRow i 0) = 1 := by
    intro i
    simp [witnessRow, witnessEntry]
  obtain ⟨negative, start, hrec⟩ :=
    h 4 5 (by decide) (by decide) (fun i j => f (witnessRow i j))
      (fun n => f (sequence n)) hzero (sourceRecurrence_map f source_sequence)
  let n := 4 * (start + 5) + 1
  have hn : n % 4 = 1 := by dsimp [n]; omega
  have hstart : start ≤ n := by dsimp [n]; omega
  exact witness_failure negative n hn (signedRecurrenceAt_of_map f hf (hrec n hstart))

/-- The exact negation of the printed conjecture over the reals. -/
theorem result : ¬ claim := by
  intro h
  apply eventual_result
  intro r m hr hmr a q hzero hsource
  obtain ⟨negative, hrec⟩ := h r m hr hmr a q hzero hsource
  exact ⟨negative, m * r, hrec⟩

end GudaySahinConjectureOne
