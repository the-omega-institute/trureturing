/- GID: D5/S3/Geometry/FrankTiles/ContactGraph
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/ContactGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The folded integer contact graph, edge-count identities, and surviving word counts. -/

import D5.S3.Geometry.FrankTiles.DigitWords
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Log

/-! The folded integer contact graph, edge-count identities, and surviving word counts. -/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace FrankContact

open FrankAbsorption

def size (k : ℕ) : ℕ := (modulus k / 2).toNat
abbrev State (k : ℕ) := Fin (size k)

def height {k : ℕ} (i : State k) : ℕ := i.val + 1

def displacement {k : ℕ} (i : State k) : ℤ := (height i : ℤ)

private theorem size_cast (k : ℕ) : (size k : ℤ) = modulus k / 2 := by
  apply Int.toNat_of_nonneg
  unfold modulus
  omega

private theorem height_pos {k : ℕ} (i : State k) : 0 < height i :=
  Nat.succ_pos _

private theorem zero_ne_height {k : ℕ} (i : State k) : 0 ≠ height i :=
  (height_pos i).ne

private theorem displacement_pos {k : ℕ} (i : State k) : 0 < displacement i := by
  unfold displacement
  exact_mod_cast height_pos i

private theorem height_injective {k : ℕ} : Function.Injective (@height k) := by
  intro i j h
  apply Fin.ext
  unfold height at h
  omega

private theorem displacement_bounds {k : ℕ} (i : State k) :
    -(modulus k / 2) ≤ displacement i ∧ displacement i ≤ modulus k / 2 := by
  have hi := i.isLt
  have hz := size_cast k
  unfold displacement height
  omega

private theorem step_natAbs_le {k : ℕ} (i : State k) (d : Digit) :
    (step k (displacement i) d).natAbs ≤ size k := by
  have h := step_stays_in_range k d (displacement_bounds i).1 (displacement_bounds i).2
  rw [← size_cast k] at h
  omega

private def indicator (a b : ℕ) : ℕ := if a = b then 1 else 0

/-- Row is the current absolute displacement. Column is the next absolute displacement. -/
def transition (k : ℕ) : Matrix (State k) (State k) ℕ :=
  fun i j => ∑ d : Digit, indicator (step k (displacement i) d).natAbs (height j)

private def endpointCount (k n : ℕ) (s : ℤ) (j : State k) : ℕ :=
  ∑ w : Word n, indicator (run k s w).1.natAbs (height j)

private def digitPerm (k : ℕ) (s : ℤ) : Digit ≃ Digit where
  toFun := outputDigit k s
  invFun := outputDigit k (-s)
  left_inv d := (step_neg_swap k s d).1
  right_inv e := by simpa using (step_neg_swap k (-s) e).1

private theorem cons_sum {n : ℕ} (f : Word (n + 1) → ℕ) :
    (∑ w, f w) = ∑ d : Digit, ∑ v : Word n, f (Fin.cons d v) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Digit)
  exact (e.sum_comp f).symm.trans (Fintype.sum_prod_type _)

private theorem endpoint_succ (k n : ℕ) (s : ℤ) (j : State k) :
    endpointCount k (n + 1) s j = ∑ d : Digit, endpointCount k n (step k s d) j := by
  unfold endpointCount
  rw [cons_sum]
  simp [run]

private theorem endpoint_neg (k n : ℕ) (s : ℤ) (j : State k) :
    endpointCount k n (-s) j = endpointCount k n s j := by
  induction n generalizing s with
  | zero => simp [endpointCount, run]
  | succ n ih =>
    rw [endpoint_succ, endpoint_succ]
    let e := digitPerm k s
    rw [← e.sum_comp (fun d => endpointCount k n (step k (-s) d) j)]
    apply Finset.sum_congr rfl
    intro d _
    change endpointCount k n (step k (-s) (outputDigit k s d)) j = _
    rw [(step_neg_swap k s d).2, ih]

private theorem endpoint_zero (k n : ℕ) (j : State k) : endpointCount k n 0 j = 0 := by
  simp [endpointCount, indicator, zero_ne_height]

private theorem endpoint_fold {k : ℕ} (n : ℕ) (s : ℤ) (j : State k)
    (hs : s.natAbs ≤ size k) :
    endpointCount k n s j =
      ∑ u : State k, indicator s.natAbs (height u) * endpointCount k n (displacement u) j := by
  by_cases hzero : s = 0
  · subst s
    simpa [indicator, zero_ne_height] using endpoint_zero k n j
  · let u : State k := ⟨s.natAbs - 1, by omega⟩
    have hu : height u = s.natAbs := by
      change s.natAbs - 1 + 1 = s.natAbs
      omega
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
    · simp only [indicator, hu, ite_true, one_mul]
      have hsign : s = displacement u ∨ s = -displacement u := by
        unfold displacement
        rw [hu]
        omega
      rcases hsign with hsign | hsign
      · rw [hsign]
      · rw [hsign, endpoint_neg]
    · intro v _ hv
      have hne : s.natAbs ≠ height v := fun h => hv (height_injective (h.symm.trans hu.symm))
      simp [indicator, hne]

private theorem powers_count (k n : ℕ) (i j : State k) :
    (transition k ^ n) i j = endpointCount k n (displacement i) j := by
  induction n generalizing i with
  | zero =>
    have heq : height i = height j ↔ i = j := height_injective.eq_iff
    simp [endpointCount, run, indicator, displacement, Matrix.one_apply, heq]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, endpoint_succ]
    simp_rw [ih]
    unfold transition
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ =>
      (endpoint_fold n _ j (step_natAbs_le i d)).symm

/-- Each entry of a power counts input words with the specified final absolute displacement. -/
theorem powers_count_endpoint (k n : ℕ) (i j : State k) :
    (transition k ^ n) i j =
      (Finset.univ.filter fun w : Word n =>
        (run k (displacement i) w).1.natAbs = height j).card := by
  rw [powers_count]
  exact (Finset.card_filter _ _).symm

private theorem run_natAbs_le {k n : ℕ} (s : ℤ) (w : Word n)
    (hs : s.natAbs ≤ size k) : (run k s w).1.natAbs ≤ size k := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    change (run k (step k s (w 0)) (Fin.tail w)).1.natAbs ≤ size k
    apply ih
    have hz := size_cast k
    have hb := step_stays_in_range k (w 0) (s := s) (by omega) (by omega)
    omega

private theorem sum_endpoint_indicators {k : ℕ} (s : ℤ) (h : s.natAbs ≤ size k) :
    (∑ j : State k, indicator s.natAbs (height j)) = if s ≠ 0 then 1 else 0 := by
  by_cases hzero : s = 0
  · subst s
    simp [indicator, zero_ne_height]
  · let j : State k := ⟨s.natAbs - 1, by omega⟩
    have hj : height j = s.natAbs := by
      change s.natAbs - 1 + 1 = s.natAbs
      omega
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [indicator, hj, hzero]
    · intro u _ hu
      have hne : s.natAbs ≠ height u := fun heq =>
        hu (height_injective (heq.symm.trans hj.symm))
      simp [indicator, hne]

/-- Sum the final nonzero states to count all surviving words. -/
theorem power_row_sum_surviving (k n : ℕ) (i : State k) :
    (∑ j, (transition k ^ n) i j) =
      (Finset.univ.filter fun w : Word n => (run k (displacement i) w).1 ≠ 0).card := by
  simp_rw [powers_count, endpointCount]
  rw [Finset.sum_comm, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro w _
  exact sum_endpoint_indicators _ (run_natAbs_le _ w (by
    change ((height i : ℤ).natAbs) ≤ size k
    rw [Int.natAbs_natCast]
    exact Nat.succ_le_of_lt i.isLt))

theorem transition_row_sum_le_three (k : ℕ) (i : State k) :
    (∑ j, transition k i j) ≤ 3 := by
  unfold transition
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Digit, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro d _
      rw [sum_endpoint_indicators _ (step_natAbs_le i d)]
      split_ifs <;> omega
    _ = 3 := by simp

theorem power_row_sum_lower (k n : ℕ) (hn : 0 < n) (hM : (3 : ℤ) ^ n ≤ modulus k)
    (i : State k) : 2 * 3 ^ (n - 1) ≤ ∑ j, (transition k ^ n) i j := by
  rw [power_row_sum_surviving]
  apply survivingInputs_card_ge k n _ hn hM
  exact (displacement_pos i).ne'

/-- The pair-count contact matrix from the paper's entry equation in §3.1.
Rows are the displacement before an edge of the forward overlap graph. -/
def contact (k : ℕ) : Matrix (State k) (State k) ℕ :=
  fun j i => (Finset.univ.filter fun p : Digit × Digit =>
    digitValue k p.2 - digitValue k p.1 - 3 * displacement j = displacement i ∨
    digitValue k p.2 - digitValue k p.1 - 3 * displacement j = -displacement i).card

/-- A signed forward overlap edge. Here `d` labels the digit of `x - s`,
and `e` labels the digit of `x`. -/
def forwardDisplacement (k : ℕ) (s : ℤ) (d e : Digit) : ℤ :=
  3 * s + digitValue k d - digitValue k e

/-- The paper's equation counts the signed forward edges folded at the target. -/
theorem contact_apply_forward (k : ℕ) (j i : State k) :
    contact k j i = (Finset.univ.filter fun p : Digit × Digit =>
      (forwardDisplacement k (displacement j) p.1 p.2).natAbs = height i).card := by
  unfold contact
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold forwardDisplacement displacement
  omega

private theorem step_pair_iff (k : ℕ) (s t : ℤ) (d e : Digit) :
    outputDigit k s d = e ∧ step k s d = t ↔
      digitValue k e - digitValue k d = s - 3 * t := by
  constructor
  · rintro ⟨hout, hstep⟩
    have h := step_spec k s d
    rw [hout, hstep] at h
    omega
  · intro h
    have hout : outputDigit k s d = e := (outputDigit_eq_iff k s d e).mpr (by omega)
    have hstep := step_spec k s d
    rw [hout] at hstep
    exact ⟨hout, by omega⟩

private theorem sum_step_pairs (k : ℕ) (s t : ℤ) :
    (∑ d : Digit, if step k s d = t then 1 else 0 : ℕ) =
      ∑ d : Digit, ∑ e : Digit, if digitValue k e - digitValue k d = s - 3 * t then 1 else 0 := by
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_eq_single_of_mem (outputDigit k s d) (Finset.mem_univ _)]
  · simp [← step_pair_iff]
  · intro e _ he
    simp [← step_pair_iff, Ne.symm he]

/-- The chain reverses the forward overlap edges. The sign of one branch is handled by
swapping the ordered digits. Both signs retain their full multiplicities. -/
theorem transition_eq_contact_transpose (k : ℕ) : transition k = (contact k).transpose := by
  ext i j
  change (∑ d : Digit, indicator (step k (displacement i) d).natAbs (height j)) =
    (Finset.univ.filter fun p : Digit × Digit =>
      digitValue k p.2 - digitValue k p.1 - 3 * displacement j = displacement i ∨
      digitValue k p.2 - digitValue k p.1 - 3 * displacement j = -displacement i).card
  have splitStep (d : Digit) :
      indicator (step k (displacement i) d).natAbs (height j) =
        (if step k (displacement i) d = displacement j then 1 else 0) +
        (if step k (displacement i) d = -displacement j then 1 else 0) := by
    have hpos := displacement_pos j
    unfold indicator displacement at *
    split_ifs <;> omega
  simp_rw [splitStep]
  rw [Finset.sum_add_distrib, sum_step_pairs, sum_step_pairs, Finset.card_filter,
    Fintype.sum_prod_type]
  have splitPair (d e : Digit) :
      (if digitValue k e - digitValue k d - 3 * displacement j = displacement i ∨
        digitValue k e - digitValue k d - 3 * displacement j = -displacement i
        then 1 else 0 : ℕ) =
        (if digitValue k d - digitValue k e = displacement i - 3 * displacement j then 1 else 0) +
        (if digitValue k e - digitValue k d = displacement i - 3 * -displacement j then 1 else
          0) := by
    have hpos := displacement_pos i
    split_ifs <;> omega
  simp_rw [splitPair, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun d e : Digit =>
    (if digitValue k d - digitValue k e = displacement i - 3 * displacement j then 1 else 0 : ℕ))]

/-- With the paper's forward-edge convention the survival counts are column sums. -/
theorem contact_power_column_sum_surviving (k n : ℕ) (i : State k) :
    (∑ j, (contact k ^ n) j i) =
      (Finset.univ.filter fun w : Word n => (run k (displacement i) w).1 ≠ 0).card := by
  simpa only [transition_eq_contact_transpose, ← Matrix.transpose_pow, Matrix.transpose_apply]
    using power_row_sum_surviving k n i

theorem size_pos {k : ℕ} (hk : 0 < k) : 0 < size k := by
  have h := size_cast k
  unfold modulus at h
  omega

/-- The preregistered positive block length. -/
def blockLength (k : ℕ) : ℕ := Nat.log 3 (3 * k + 1)

theorem blockLength_pos {k : ℕ} (hk : 0 < k) : 0 < blockLength k :=
  Nat.log_pos (by decide) (by omega)

theorem blockLength_admissible (k : ℕ) : (3 : ℤ) ^ blockLength k ≤ modulus k := by
  have h := Nat.pow_log_le_self 3 (x := 3 * k + 1) (by omega)
  unfold blockLength modulus
  exact_mod_cast h

end FrankContact
