/- GID: D5/S1/Recurrence/DingDualIndicator/ResidueModel
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/ResidueModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reachable rational residue blocks have dimension r^2 + 4r + 2. -/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Consecutive pairs for Ding's dual indicator recurrence lift to rational residue blocks.
Both binary steps act linearly on the lifted pairs. The actual pairs span the state space.
-/

open scoped BigOperators DirectSum

namespace D5.S1.Recurrence.DingDualIndicator

noncomputable section

/-! ## Dual indicator recurrence and residue blocks -/

def modulus (r : ℕ) : ℕ := 2 ^ r

/-- The odd term from the pair at the half-index. -/
private def oddValue (r x y : ℕ) : ℕ :=
  if x % modulus r = 0 then x + y else 2 * x

/-- Ding's dual indicator sequence at modulus `2 ^ r`. -/
def b (r n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else if n % 2 = 0 then b r (n / 2)
  else oddValue r (b r (n / 2)) (b r (n / 2 + 1))
termination_by n
decreasing_by all_goals omega

@[simp] private theorem b_zero (r : ℕ) : b r 0 = 0 := by rw [b, ite_eq_left (by decide)]
@[simp] private theorem b_one (r : ℕ) : b r 1 = 1 := by rw [b, ite_eq_left (by decide)]

theorem b_even (r n : ℕ) : b r (2 * n) = b r n := by
  by_cases h : n = 0
  · subst n
    rfl
  rw [b]
  have hn : ¬ 2 * n ≤ 1 := by omega
  have he : 2 * n % 2 = 0 := by omega
  have hh : 2 * n / 2 = n := by omega
  rw [ite_eq_right hn, ite_eq_left he, hh]

private theorem b_odd (r n : ℕ) : b r (2 * n + 1) = oddValue r (b r n) (b r (n + 1)) := by
  by_cases h : n = 0
  · subst n
    simp [oddValue]
  rw [b]
  have hn : ¬ 2 * n + 1 ≤ 1 := by omega
  have he : ¬ (2 * n + 1) % 2 = 0 := by omega
  have hh : (2 * n + 1) / 2 = n := by omega
  rw [ite_eq_right hn, ite_eq_right he, hh]

theorem b_odd_dvd (r n : ℕ) :
    b r (2 * n + 1) =
      if modulus r ∣ b r n then b r n + b r (n + 1) else 2 * b r n := by
  rw [b_odd]
  simp [oddValue, Nat.dvd_iff_mod_eq_zero]

def state (r n : ℕ) : ℕ × ℕ := (b r n, b r (n + 1))

private def left (r : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.1, oddValue r s.1 s.2)
def right (r : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (oddValue r s.1 s.2, s.2)

@[simp] private theorem state_zero (r : ℕ) : state r 0 = (0, 1) := by simp [state]

private theorem state_even (r n : ℕ) : state r (2 * n) = left r (state r n) := by
  simp [state, left, b_even, b_odd]

private theorem state_odd (r n : ℕ) : state r (2 * n + 1) = right r (state r n) := by
  have h : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  simp only [state, right, b_odd, h, b_even]

private def powResidue (r j : ℕ) : ℕ := 2 ^ j % modulus r

private theorem powResidue_of_lt {r j : ℕ} (h : j < r) : powResidue r j = 2 ^ j :=
  Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

@[simp] private theorem powResidue_self (r : ℕ) : powResidue r r = 0 := by
  simp [powResidue, modulus]

private theorem powResidue_ne_zero {r j : ℕ} (h : j < r) : powResidue r j ≠ 0 := by
  rw [powResidue_of_lt h]
  exact Nat.ne_of_gt (Nat.pow_pos (by decide))

private theorem powResidue_inj {r i j : ℕ} (hi : i ≤ r) (hj : j ≤ r)
    (h : powResidue r i = powResidue r j) : i = j := by
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · rw [powResidue_of_lt hi, powResidue_of_lt hj] at h
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hlt : 2^i < 2^j)) h)
      · exact heq
      · exact False.elim ((Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) hgt : 2^j < 2^i)) h)
    · exact False.elim (powResidue_ne_zero hi (h.trans (powResidue_self _)))
  · rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact False.elim (powResidue_ne_zero hj (h.symm.trans (powResidue_self _)))
    · rfl

private theorem double_mod_of_powResidue {r i x : ℕ} (h : x % modulus r = powResidue r i) :
    2 * x % modulus r = powResidue r (i + 1) := by
  rw [powResidue, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_mod 2 x, h]
  exact (Nat.mul_mod 2 (2 ^ i) (modulus r)).symm

private theorem oddValue_mod_zero {r x y : ℕ} (h : x % modulus r = 0) :
    oddValue r x y % modulus r = y % modulus r := by
  rw [oddValue, ite_eq_left h, Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]

private theorem oddValue_mod_pow {r i x y : ℕ} (hi : i < r)
    (h : x % modulus r = powResidue r i) :
    oddValue r x y % modulus r = powResidue r (i + 1) := by
  rw [oddValue, ite_eq_right (h ▸ powResidue_ne_zero hi)]
  exact double_mod_of_powResidue h

/-- Each block has its own residue pair. The final C index represents the second residue zero. -/
inductive Block (r : ℕ) where
  | C (j : Fin (r + 1))
  | A (i j : Fin r) (hji : j ≤ i)
  | B (i : Fin r)

namespace Block

def residue {r : ℕ} : Block r → ℕ × ℕ
  | .C j => (0, powResidue r j)
  | .A i j _ => (powResidue r i, powResidue r j)
  | .B i => (powResidue r i, powResidue r (i.val + 1))

/-- A and C use the full coordinate plane. B additionally requires the exact relation y = 2x. -/
def contains {r : ℕ} (k : Block r) (s : ℕ × ℕ) : Prop :=
  (s.1 % modulus r, s.2 % modulus r) = k.residue ∧
    match k with
    | .B _ => s.2 = 2 * s.1
    | _ => True

private theorem residue_injective {r : ℕ} : Function.Injective (@residue r) := by
  intro k l h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  cases k with
  | C j =>
    cases l with
    | C k =>
      have hj : j.val ≤ r := by omega
      have hk : k.val ≤ r := by omega
      exact congrArg Block.C (Fin.ext (powResidue_inj hj hk hy))
    | A i k _ => exact False.elim (powResidue_ne_zero i.isLt hx.symm)
    | B i => exact False.elim (powResidue_ne_zero i.isLt hx.symm)
  | A i j hji =>
    cases l with
    | C k => exact False.elim (powResidue_ne_zero i.isLt hx)
    | A i' j' _ =>
      have hi : i = i' := Fin.ext (powResidue_inj (by omega) (by omega) hx)
      have hj : j = j' := Fin.ext (powResidue_inj (by omega) (by omega) hy)
      subst i'
      subst j'
      rfl
    | B i' =>
      have hi : i = i' := Fin.ext (powResidue_inj (by omega) (by omega) hx)
      have hj : j.val = i'.val + 1 := powResidue_inj (by omega) (by omega) hy
      have hji' : j.val ≤ i.val := hji
      omega
  | B i =>
    cases l with
    | C j => exact False.elim (powResidue_ne_zero i.isLt hx)
    | A i' j' hj'i' =>
      have hi : i = i' := Fin.ext (powResidue_inj (by omega) (by omega) hx)
      have hj : i.val + 1 = j'.val := powResidue_inj (by omega) (by omega) hy
      have hji' : j'.val ≤ i'.val := hj'i'
      omega
    | B i' =>
      exact congrArg Block.B (Fin.ext (powResidue_inj (by omega) (by omega) hx))

private theorem eq_of_contains {r : ℕ} {k l : Block r} {s : ℕ × ℕ}
    (hk : k.contains s) (hl : l.contains s) : k = l :=
  residue_injective (hk.1.symm.trans hl.1)

/-- Destination of a left bit. -/
def nextLeft {r : ℕ} : Block r → Block r
  | .C j => .C j
  | .A i _ _ => .B i
  | .B i => .B i

/-- Destination of a right bit, including the wrap at exponent r. -/
def nextRight {r : ℕ} : Block r → Block r
  | .C j =>
    if hj : j.val < r then
      .A ⟨j.val, hj⟩ ⟨j.val, hj⟩ (Nat.le_refl _)
    else .C j
  | .A i j hji =>
    if hi : i.val + 1 < r then
      .A ⟨i.val + 1, hi⟩ j (by
        have h : j.val ≤ i.val := hji
        change j.val ≤ i.val + 1
        omega)
    else .C ⟨j.val, by omega⟩
  | .B i =>
    if hi : i.val + 1 < r then
      .A ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩ (Nat.le_refl _)
    else .C ⟨r, by omega⟩

private theorem contains_left {r : ℕ} {k : Block r} {s : ℕ × ℕ} (h : k.contains s) :
    k.nextLeft.contains (left r s) := by
  have hx := congrArg Prod.fst h.1
  have hy := congrArg Prod.snd h.1
  cases k with
  | C j =>
    change s.1 % modulus r = 0 at hx
    change s.2 % modulus r = powResidue r j at hy
    exact ⟨Prod.ext hx ((oddValue_mod_zero hx).trans hy), trivial⟩
  | A i j hji =>
    change s.1 % modulus r = powResidue r i at hx
    refine ⟨Prod.ext hx (oddValue_mod_pow i.isLt hx), ?_⟩
    exact ite_eq_right (hx ▸ powResidue_ne_zero i.isLt)
  | B i =>
    change s.1 % modulus r = powResidue r i at hx
    refine ⟨Prod.ext hx (oddValue_mod_pow i.isLt hx), ?_⟩
    exact ite_eq_right (hx ▸ powResidue_ne_zero i.isLt)

private theorem contains_right {r : ℕ} {k : Block r} {s : ℕ × ℕ} (h : k.contains s) :
    k.nextRight.contains (right r s) := by
  have hx := congrArg Prod.fst h.1
  have hy := congrArg Prod.snd h.1
  cases k with
  | C j =>
    change s.1 % modulus r = 0 at hx
    change s.2 % modulus r = powResidue r j at hy
    have hz := (oddValue_mod_zero hx).trans hy
    by_cases hj : j.val < r
    · rw [nextRight, dite_eq_left hj]
      exact ⟨Prod.ext hz hy, trivial⟩
    · rw [nextRight, dite_eq_right hj]
      have he : j.val = r := by omega
      exact ⟨Prod.ext (hz.trans (show _ = 0 by rw [he, powResidue_self])) hy, trivial⟩
  | A i j hji =>
    change s.1 % modulus r = powResidue r i at hx
    change s.2 % modulus r = powResidue r j at hy
    have hz := oddValue_mod_pow i.isLt hx (y := s.2)
    by_cases hi : i.val + 1 < r
    · rw [nextRight, dite_eq_left hi]
      exact ⟨Prod.ext hz hy, trivial⟩
    · rw [nextRight, dite_eq_right hi]
      have he : i.val + 1 = r := by omega
      exact ⟨Prod.ext (hz.trans (show _ = 0 by rw [he, powResidue_self])) hy, trivial⟩
  | B i =>
    change s.1 % modulus r = powResidue r i at hx
    change s.2 % modulus r = powResidue r (i.val + 1) at hy
    have hz := oddValue_mod_pow i.isLt hx (y := s.2)
    by_cases hi : i.val + 1 < r
    · rw [nextRight, dite_eq_left hi]
      exact ⟨Prod.ext hz hy, trivial⟩
    · rw [nextRight, dite_eq_right hi]
      have he : i.val + 1 = r := by omega
      have hzero : powResidue r (i.val + 1) = 0 := by rw [he, powResidue_self]
      exact ⟨Prod.ext (hz.trans hzero) (hy.trans (hzero.trans (powResidue_self r).symm)), trivial⟩

end Block

/-- Every index belongs to exactly one of the displayed residue blocks. -/
private theorem state_unique_block {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ k : Block r, k.contains (state r n) ∧ ∀ l, l.contains (state r n) → l = k := by
  suffices hex : ∃ k : Block r, k.contains (state r n) by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, hk, fun l hl => Block.eq_of_contains hl hk⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨.C ⟨0, by omega⟩, ?_⟩
      rw [state_zero]
      have hp : 1 < modulus r := by
        exact Nat.pow_lt_pow_right (show 1 < 2 by decide) (show 0 < r by omega)
      change (0 % modulus r, 1 % modulus r) = (0, powResidue r 0) ∧ True
      simp [Nat.mod_eq_of_lt hp, powResidue_of_lt (show 0 < r by omega)]
    · obtain ⟨k, hk⟩ := ih (n / 2) (by omega)
      by_cases he : n % 2 = 0
      · have h : 2 * (n / 2) = n := by omega
        exact ⟨k.nextLeft, by rw [← h, state_even]; exact Block.contains_left hk⟩
      · have h : 2 * (n / 2) + 1 = n := by omega
        exact ⟨k.nextRight, by rw [← h, state_odd]; exact Block.contains_right hk⟩

/-! ## Reachable pair representatives -/

/-- Index obtained by appending `k` right bits. -/
private def rightIndex (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => 2 * rightIndex n k + 1

/-- Indices obtained from 1 by repeatedly appending the two bits 01. -/
private def diagonalIndex : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 * (2 * diagonalIndex i) + 1

private theorem diagonal_state {r i : ℕ} (hi : i ≤ r) :
    state r (diagonalIndex i) = (2 ^ i, 2 ^ i) := by
  induction i with
  | zero =>
    simpa [diagonalIndex, right, oddValue] using state_odd r 0
  | succ i ih =>
    have hmod : 2 ^ i % modulus r ≠ 0 := powResidue_ne_zero (by omega)
    simp only [diagonalIndex, state_odd, state_even, ih (by omega), right, left, oddValue,
      ite_eq_right hmod, Nat.pow_succ, Nat.mul_comm 2 (2 ^ i)]

private theorem scaled_pow_mod {r j x : ℕ} (h : x % modulus r = powResidue r j) (k : ℕ) :
    (2 ^ k * x) % modulus r = powResidue r (j + k) := by
  rw [powResidue, Nat.pow_add, Nat.mul_comm (2 ^ j) (2 ^ k)]
  calc
    _ = (2 ^ k % modulus r * (x % modulus r)) % modulus r := Nat.mul_mod ..
    _ = _ := by rw [h]; exact (Nat.mul_mod ..).symm

private theorem state_right_run {r n x y j : ℕ} (hs : state r n = (x, y))
    (hmod : x % modulus r = powResidue r j) (k : ℕ) (hk : j + k ≤ r) :
    state r (rightIndex n k) = (2 ^ k * x, y) := by
  induction k with
  | zero => simpa [rightIndex] using hs
  | succ k ih =>
    have hz : (2 ^ k * x) % modulus r ≠ 0 := by
      rw [scaled_pow_mod hmod]
      exact powResidue_ne_zero (by omega)
    rw [rightIndex, state_odd, ih (by omega)]
    simp only [right, oddValue, hz, ite_false, Nat.pow_succ, Prod.mk.injEq, and_true]
    rw [Nat.mul_comm 2 (2 ^ k * x), Nat.mul_assoc, Nat.mul_comm x 2, ← Nat.mul_assoc]

private def cIndex (r j : ℕ) : ℕ := rightIndex (diagonalIndex j) (r - j)

private def cIndex₂ (r j : ℕ) : ℕ := 2 * cIndex r j

private theorem cIndex_state {r j : ℕ} (hj : j ≤ r) :
    state r (cIndex r j) = (modulus r, 2 ^ j) := by
  unfold cIndex
  rw [state_right_run (diagonal_state hj) rfl (r - j) (by omega)]
  rw [← Nat.pow_add, show r - j + j = r by omega]
  rfl

private theorem cIndex₂_state {r j : ℕ} (hj : j ≤ r) :
    state r (cIndex₂ r j) = (modulus r, modulus r + 2 ^ j) := by
  simp [cIndex₂, state_even, cIndex_state hj, left, oddValue]

private theorem cIndex_contains {r : ℕ} (j : Fin (r + 1)) :
    (Block.C j).contains (state r (cIndex r j)) := by
  rw [cIndex_state (by omega)]
  exact ⟨Prod.ext (Nat.mod_self _) rfl, trivial⟩

private theorem cIndex₂_contains {r : ℕ} (j : Fin (r + 1)) :
    (Block.C j).contains (state r (cIndex₂ r j)) := by
  rw [cIndex₂, state_even]
  exact Block.contains_left (cIndex_contains j)

private def aIndex (r i j : ℕ) : ℕ := rightIndex (2 * cIndex r j + 1) (i - j)

private def aIndex₂ (r i j : ℕ) : ℕ := rightIndex (2 * cIndex₂ r j + 1) (i - j)

private theorem from_c_right_run {r n x y j : ℕ} (hs : state r n = (x, y))
    (hx : x % modulus r = 0) (hy : y % modulus r = powResidue r j)
    (k : ℕ) (hk : j + k ≤ r) :
    state r (rightIndex (2 * n + 1) k) = (2 ^ k * (x + y), y) := by
  apply state_right_run (j := j) _ _ k hk
  · simp [state_odd, hs, right, oddValue, hx]
  · rw [Nat.add_mod, hx, Nat.zero_add, Nat.mod_mod, hy]

private theorem aIndex_state {r i j : ℕ} (hji : j ≤ i) (hi : i < r) :
    state r (aIndex r i j) = (2 ^ (i - j) * (modulus r + 2 ^ j), 2 ^ j) := by
  exact from_c_right_run (cIndex_state (by omega)) (Nat.mod_self _) rfl _ (by omega)

private theorem aIndex₂_state {r i j : ℕ} (hji : j ≤ i) (hi : i < r) :
    state r (aIndex₂ r i j) =
      (2 ^ (i - j) * (modulus r + (modulus r + 2 ^ j)), modulus r + 2 ^ j) := by
  refine from_c_right_run (j := j) (cIndex₂_state (by omega)) (Nat.mod_self _) ?_ _ (by omega)
  exact Nat.add_mod_left _ _

private theorem from_c_contains_A {r n x y : ℕ} {i j : Fin r} (hji : j ≤ i)
    (hs : state r n = (x, y)) (hx : x % modulus r = 0)
    (hy : y % modulus r = powResidue r j) :
    (Block.A i j hji).contains (state r (rightIndex (2 * n + 1) (i.val - j.val))) := by
  have hle : j.val ≤ i.val := hji
  rw [from_c_right_run hs hx hy _ (by omega)]
  have hsum : (x + y) % modulus r = powResidue r j := by
    rw [Nat.add_mod, hx, Nat.zero_add, Nat.mod_mod, hy]
  have hfirst := scaled_pow_mod hsum (i.val - j.val)
  rw [show j.val + (i.val - j.val) = i.val by omega] at hfirst
  exact ⟨Prod.ext hfirst hy, trivial⟩

private theorem aIndex_contains {r : ℕ} (i j : Fin r) (hji : j ≤ i) :
    (Block.A i j hji).contains (state r (aIndex r i j)) :=
  from_c_contains_A hji (cIndex_state (by omega)) (Nat.mod_self _) rfl

private theorem aIndex₂_contains {r : ℕ} (i j : Fin r) (hji : j ≤ i) :
    (Block.A i j hji).contains (state r (aIndex₂ r i j)) :=
  from_c_contains_A hji (cIndex₂_state (by omega)) (Nat.mod_self _) (Nat.add_mod_left _ _)

private def bIndex (i : ℕ) : ℕ := 2 * diagonalIndex i

private theorem bIndex_state {r i : ℕ} (hi : i < r) :
    state r (bIndex i) = (2 ^ i, 2 * 2 ^ i) := by
  have hmod : 2 ^ i % modulus r ≠ 0 := powResidue_ne_zero hi
  simp [bIndex, state_even, diagonal_state (Nat.le_of_lt hi), left, oddValue, hmod]

private theorem bIndex_contains {r : ℕ} (i : Fin r) :
    (Block.B i).contains (state r (bIndex i)) := by
  rw [bIndex_state i.isLt]
  exact ⟨Prod.ext rfl (double_mod_of_powResidue rfl), rfl⟩

/-! ## Rational spans of the residue blocks -/

private def rationalPair (s : ℕ × ℕ) : ℚ × ℚ := (s.1, s.2)

private def rationalState (r n : ℕ) : ℚ × ℚ := rationalPair (state r n)

private def blockStates {r : ℕ} (k : Block r) : Set (ℚ × ℚ) :=
  {v | ∃ n, k.contains (state r n) ∧ v = rationalState r n}

private theorem rationalState_mem {r n : ℕ} {k : Block r} (h : k.contains (state r n)) :
    rationalState r n ∈ blockStates k := ⟨n, h, rfl⟩

/-- The line with coordinates `(x, 2*x)` in a B block. -/
private def slopeTwo : Submodule ℚ (ℚ × ℚ) where
  carrier := {v | v.2 = 2 * v.1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a.2 = 2 * a.1 at ha
    change b.2 = 2 * b.1 at hb
    change a.2 + b.2 = 2 * (a.1 + b.1)
    rw [ha, hb, mul_add]
  smul_mem' := by
    intro a b hb
    change b.2 = 2 * b.1 at hb
    change a * b.2 = 2 * (a * b.1)
    rw [hb, mul_left_comm]

@[simp] theorem mem_slopeTwo (v : ℚ × ℚ) : v ∈ slopeTwo ↔ v.2 = 2 * v.1 := Iff.rfl

/-- The rational coordinate space of a single block. -/
def Block.space {r : ℕ} : Block r → Submodule ℚ (ℚ × ℚ)
  | .C _ | .A _ _ _ => ⊤
  | .B _ => slopeTwo

private theorem Block.rationalPair_mem_space {r : ℕ} {k : Block r} {s : ℕ × ℕ}
    (h : k.contains s) : rationalPair s ∈ k.space := by
  cases k with
  | C _ | A _ _ _ => exact Submodule.mem_top
  | B i =>
    have he : s.2 = 2 * s.1 := h.2
    change (s.2 : ℚ) = 2 * (s.1 : ℚ)
    exact_mod_cast he

private theorem span_eq_top_of_det_ne_zero {S : Set (ℚ × ℚ)} {p q : ℚ × ℚ}
    (hp : p ∈ S) (hq : q ∈ S) (hdet : p.1 * q.2 - p.2 * q.1 ≠ 0) :
    Submodule.span ℚ S = ⊤ := by
  apply top_unique
  intro z _
  let d := p.1 * q.2 - p.2 * q.1
  let a := (z.1 * q.2 - z.2 * q.1) / d
  let b := (p.1 * z.2 - p.2 * z.1) / d
  have h : a • p + b • q = z := by
    apply Prod.ext
    · change a * p.1 + b * q.1 = z.1
      calc
        _ = ((z.1 * q.2 - z.2 * q.1) * p.1 + (p.1 * z.2 - p.2 * z.1) * q.1) / d := by
          dsimp only [a, b]
          ring
        _ = (z.1 * d) / d := by congr 1; dsimp only [d]; ring
        _ = z.1 := mul_div_cancel_right₀ _ hdet
    · change a * p.2 + b * q.2 = z.2
      calc
        _ = ((z.1 * q.2 - z.2 * q.1) * p.2 + (p.1 * z.2 - p.2 * z.1) * q.2) / d := by
          dsimp only [a, b]
          ring
        _ = (z.2 * d) / d := by congr 1; dsimp only [d]; ring
        _ = z.2 := mul_div_cancel_right₀ _ hdet
  rw [← h]
  exact (Submodule.span ℚ S).add_mem
    ((Submodule.span ℚ S).smul_mem a (Submodule.subset_span hp))
    ((Submodule.span ℚ S).smul_mem b (Submodule.subset_span hq))

private theorem c_states_det {r : ℕ} (j : Fin (r + 1)) :
    let p := rationalState r (cIndex r j)
    let q := rationalState r (cIndex₂ r j)
    p.1 * q.2 - p.2 * q.1 = (modulus r : ℚ) ^ 2 := by
  dsimp [rationalState]
  rw [cIndex_state (by omega), cIndex₂_state (by omega)]
  simp [rationalPair, Nat.cast_add]
  ring

private theorem a_states_det {r : ℕ} (i j : Fin r) (hji : j ≤ i) :
    let p := rationalState r (aIndex r i j)
    let q := rationalState r (aIndex₂ r i j)
    p.1 * q.2 - p.2 * q.1 = 2 ^ (i.val - j.val) * (modulus r : ℚ) ^ 2 := by
  dsimp [rationalState]
  rw [aIndex_state hji i.isLt, aIndex₂_state hji i.isLt]
  simp [rationalPair, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem span_C {r : ℕ} (j : Fin (r + 1)) :
    Submodule.span ℚ (blockStates (Block.C j)) = ⊤ := by
  refine span_eq_top_of_det_ne_zero (rationalState_mem (cIndex_contains j))
    (rationalState_mem (cIndex₂_contains j)) ?_
  rw [c_states_det j]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide))))

private theorem span_A {r : ℕ} (i j : Fin r) (hji : j ≤ i) :
    Submodule.span ℚ (blockStates (Block.A i j hji)) = ⊤ := by
  refine span_eq_top_of_det_ne_zero (rationalState_mem (aIndex_contains i j hji))
    (rationalState_mem (aIndex₂_contains i j hji)) ?_
  rw [a_states_det i j hji]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))))

private theorem span_B {r : ℕ} (i : Fin r) :
    Submodule.span ℚ (blockStates (Block.B i)) = slopeTwo := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨n, h, rfl⟩
    exact Block.rationalPair_mem_space h
  · intro v hv
    have hv' := (mem_slopeTwo v).mp hv
    have hpow : ((2 ^ i.val : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    let a := v.1 / ((2 ^ i.val : ℕ) : ℚ)
    have hm : a * ((2 ^ i.val : ℕ) : ℚ) = v.1 := div_mul_cancel₀ _ hpow
    have heq : a • rationalState r (bIndex i) = v := by
      unfold rationalState
      rw [bIndex_state i.isLt]
      apply Prod.ext
      · exact hm
      · change a * ((2 * 2 ^ i.val : ℕ) : ℚ) = v.2
        rw [Nat.cast_mul, mul_left_comm, hm, hv']
        norm_num
    rw [← heq]
    exact (Submodule.span ℚ (blockStates (Block.B i))).smul_mem a
      (Submodule.subset_span (rationalState_mem (bIndex_contains i)))

private theorem span_eq_space {r : ℕ} (k : Block r) :
    Submodule.span ℚ (blockStates k) = k.space := by
  cases k with
  | C j => exact span_C j
  | A i j hji => exact span_A i j hji
  | B i => exact span_B i

/-! ## Linear dynamics on the lifted pairs -/

namespace Block

/-- The linear odd-term map on the rational coordinates of a specified block. -/
def oddLinear {r : ℕ} : Block r → (ℚ × ℚ →ₗ[ℚ] ℚ)
  | .C _ => LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
  | .A _ _ _ | .B _ => (2 : ℚ) • LinearMap.fst ℚ ℚ ℚ

private def leftLinear {r : ℕ} (k : Block r) : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  (LinearMap.fst ℚ ℚ ℚ).prod k.oddLinear

def rightLinear {r : ℕ} (k : Block r) : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  k.oddLinear.prod (LinearMap.snd ℚ ℚ ℚ)

private theorem oddLinear_apply_pair {r : ℕ} {k : Block r} {s : ℕ × ℕ} (h : k.contains s) :
    k.oddLinear (rationalPair s) = (oddValue r s.1 s.2 : ℚ) := by
  have hx := congrArg Prod.fst h.1
  cases k with
  | C j =>
    change s.1 % modulus r = 0 at hx
    change (s.1 : ℚ) + (s.2 : ℚ) = _
    rw [oddValue, ite_eq_left hx, Nat.cast_add]
  | A i j hji =>
    change s.1 % modulus r = powResidue r i at hx
    change 2 * (s.1 : ℚ) = _
    rw [oddValue, ite_eq_right (hx ▸ powResidue_ne_zero i.isLt), Nat.cast_mul, Nat.cast_ofNat]
  | B i =>
    change s.1 % modulus r = powResidue r i at hx
    change 2 * (s.1 : ℚ) = _
    rw [oddValue, ite_eq_right (hx ▸ powResidue_ne_zero i.isLt), Nat.cast_mul, Nat.cast_ofNat]

private theorem leftLinear_apply_pair {r : ℕ} {k : Block r} {s : ℕ × ℕ} (h : k.contains s) :
    k.leftLinear (rationalPair s) = rationalPair (left r s) :=
  Prod.ext rfl (oddLinear_apply_pair h)

private theorem rightLinear_apply_pair {r : ℕ} {k : Block r} {s : ℕ × ℕ} (h : k.contains s) :
    k.rightLinear (rationalPair s) = rationalPair (right r s) :=
  Prod.ext (oddLinear_apply_pair h) rfl

private theorem leftLinear_mem_space {r : ℕ} (k : Block r) (v : ℚ × ℚ) :
    k.leftLinear v ∈ k.nextLeft.space := by
  cases k with
  | C j => exact Submodule.mem_top
  | A i j hji => rfl
  | B i => rfl

private theorem rightLinear_mem_space {r : ℕ} (k : Block r) (v : ℚ × ℚ) :
    k.rightLinear v ∈ k.nextRight.space := by
  cases k <;> simp only [nextRight] <;> split <;> exact Submodule.mem_top

private def leftMap {r : ℕ} (k : Block r) : k.space →ₗ[ℚ] k.nextLeft.space :=
  (k.leftLinear.comp k.space.subtype).codRestrict _ (fun v => k.leftLinear_mem_space v)

private def rightMap {r : ℕ} (k : Block r) : k.space →ₗ[ℚ] k.nextRight.space :=
  (k.rightLinear.comp k.space.subtype).codRestrict _ (fun v => k.rightLinear_mem_space v)

end Block

deriving instance DecidableEq for Block

/-- The direct sum of the rational coordinate spaces indexed by the residue blocks. -/
abbrev StateSpace (r : ℕ) := ⨁ k : Block r, k.space

def injectBlock {r : ℕ} (k : Block r) : k.space →ₗ[ℚ] StateSpace r :=
  DirectSum.lof ℚ (Block r) (fun k => ↥k.space) k

def stepLeft (r : ℕ) : StateSpace r →ₗ[ℚ] StateSpace r :=
  DirectSum.toModule ℚ (Block r) (StateSpace r)
    (fun k => (injectBlock k.nextLeft).comp k.leftMap)

def stepRight (r : ℕ) : StateSpace r →ₗ[ℚ] StateSpace r :=
  DirectSum.toModule ℚ (Block r) (StateSpace r)
    (fun k => (injectBlock k.nextRight).comp k.rightMap)

def readState (r : ℕ) : StateSpace r →ₗ[ℚ] ℚ :=
  DirectSum.toModule ℚ (Block r) ℚ
    (fun k => (LinearMap.fst ℚ ℚ ℚ).comp k.space.subtype)

@[simp] theorem stepLeft_injectBlock {r : ℕ} (k : Block r) (v : k.space) :
    stepLeft r (injectBlock k v) = injectBlock k.nextLeft (k.leftMap v) :=
  by simp [stepLeft, injectBlock]

@[simp] theorem stepRight_injectBlock {r : ℕ} (k : Block r) (v : k.space) :
    stepRight r (injectBlock k v) = injectBlock k.nextRight (k.rightMap v) :=
  by simp [stepRight, injectBlock]

@[simp] theorem readState_injectBlock {r : ℕ} (k : Block r) (v : k.space) :
    readState r (injectBlock k v) = (v : ℚ × ℚ).1 :=
  by simp [readState, injectBlock]

private def stateBlock {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : Block r :=
  (state_unique_block hr n).choose

private theorem stateBlock_contains {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (stateBlock hr n).contains (state r n) :=
  (state_unique_block hr n).choose_spec.1

def liftedState {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : StateSpace r :=
  injectBlock (stateBlock hr n) ⟨rationalState r n,
    Block.rationalPair_mem_space (stateBlock_contains hr n)⟩

private theorem liftedState_of_contains {r n : ℕ} {k : Block r} (hr : 1 ≤ r)
    (h : k.contains (state r n)) :
    liftedState hr n = injectBlock k ⟨rationalState r n, Block.rationalPair_mem_space h⟩ := by
  have he := Block.eq_of_contains h (stateBlock_contains hr n)
  subst k
  rfl

theorem stepLeft_liftedState {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    stepLeft r (liftedState hr n) = liftedState hr (2 * n) := by
  let k := stateBlock hr n
  have h := stateBlock_contains hr n
  have hl : k.nextLeft.contains (state r (2 * n)) := by
    rw [state_even]
    exact Block.contains_left h
  rw [liftedState_of_contains hr h, stepLeft_injectBlock, liftedState_of_contains hr hl]
  congr 1
  apply Subtype.ext
  change k.leftLinear (rationalPair (state r n)) = rationalPair (state r (2 * n))
  rw [Block.leftLinear_apply_pair h, state_even]

theorem stepRight_liftedState {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    stepRight r (liftedState hr n) = liftedState hr (2 * n + 1) := by
  let k := stateBlock hr n
  have h := stateBlock_contains hr n
  have hl : k.nextRight.contains (state r (2 * n + 1)) := by
    rw [state_odd]
    exact Block.contains_right h
  rw [liftedState_of_contains hr h, stepRight_injectBlock, liftedState_of_contains hr hl]
  congr 1
  apply Subtype.ext
  change k.rightLinear (rationalPair (state r n)) = rationalPair (state r (2 * n + 1))
  rw [Block.rightLinear_apply_pair h, state_odd]

theorem readState_liftedState {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    readState r (liftedState hr n) = (b r n : ℚ) := by
  rw [liftedState, readState_injectBlock]
  rfl

/-- Actual consecutive pairs, each in its own block, span the entire state space. -/
theorem span_liftedState {r : ℕ} (hr : 1 ≤ r) :
    Submodule.span ℚ (Set.range (liftedState hr)) = ⊤ := by
  let S := Submodule.span ℚ (Set.range (liftedState hr))
  have hblock (k : Block r) (u : k.space) : injectBlock k u ∈ S := by
    let T : Set k.space := k.space.subtype ⁻¹' blockStates k
    have himage : k.space.subtype '' T = blockStates k := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨rationalState r n, Block.rationalPair_mem_space hn⟩, rationalState_mem hn, rfl⟩
    have hspan : Submodule.span ℚ T = ⊤ := by
      apply Submodule.map_injective_of_injective k.space.injective_subtype
      rw [Submodule.map_span, himage, span_eq_space, Submodule.map_subtype_top]
    have hle : Submodule.span ℚ T ≤ S.comap (injectBlock k) := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨n, hn, he⟩ : v.val ∈ blockStates k := hv
      have heq : v = ⟨rationalState r n, Block.rationalPair_mem_space hn⟩ := Subtype.ext he
      change injectBlock k v ∈ S
      rw [heq, ← liftedState_of_contains hr hn]
      exact Submodule.subset_span ⟨n, rfl⟩
    exact hle (by rw [hspan]; exact Submodule.mem_top)
  apply top_unique
  intro v hv
  clear hv
  change v ∈ S
  induction v using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | of k u => exact hblock k u
  | add x y hx hy => exact S.add_mem hx hy

/-! ## Dimension of the lifted state space -/

/-- The finite index sets for the C blocks, triangular A blocks, and B blocks. -/
private def Block.indexEquiv (r : ℕ) :
    Block r ≃ Fin (r + 1) ⊕ ((Σ i : Fin r, Fin (i.val + 1)) ⊕ Fin r) where
  toFun k := match k with
    | .C j => .inl j
    | .A i j hji => .inr (.inl ⟨i, ⟨j.val, Nat.lt_succ_of_le hji⟩⟩)
    | .B i => .inr (.inr i)
  invFun k := match k with
    | .inl j => .C j
    | .inr (.inl ⟨i, j⟩) => .A i ⟨j.val, by omega⟩ (Nat.le_of_lt_succ j.isLt)
    | .inr (.inr i) => .B i
  left_inv k := by cases k <;> rfl
  right_inv k := by
    rcases k with j | ⟨⟨i, j⟩ | i⟩ <;> rfl

instance (r : ℕ) : Fintype (Block r) := Fintype.ofEquiv _ (Block.indexEquiv r).symm

private def slopeTwoEquiv : slopeTwo ≃ₗ[ℚ] ℚ where
  toFun v := (v : ℚ × ℚ).1
  invFun x := ⟨(x, 2 * x), rfl⟩
  left_inv v := Subtype.ext (Prod.ext rfl ((mem_slopeTwo v).mp v.property).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_plane : Module.finrank ℚ (⊤ : Submodule ℚ (ℚ × ℚ)) = 2 := by
  simp [finrank_top, Module.finrank_prod]

private theorem sum_twice_succ (r : ℕ) : (∑ i : Fin r, 2 * (i.val + 1)) = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

/-- Dimension of the reachable linear representation before taking the observable quotient. -/
theorem finrank_stateSpace (r : ℕ) :
    Module.finrank ℚ (StateSpace r) = r ^ 2 + 4 * r + 2 := by
  rw [Module.finrank_directSum]
  rw [← (Block.indexEquiv r).symm.sum_comp (fun k => Module.finrank ℚ k.space)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  change (∑ _ : Fin (r + 1), Module.finrank ℚ (⊤ : Submodule ℚ (ℚ × ℚ))) +
      ((∑ i : Fin r, ∑ _ : Fin (i.val + 1),
          Module.finrank ℚ (⊤ : Submodule ℚ (ℚ × ℚ))) +
        ∑ _ : Fin r, Module.finrank ℚ slopeTwo) = _
  simp only [finrank_plane, slopeTwoEquiv.finrank_eq, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [Nat.mul_comm _ 2]
  change 2 * (r + 1) + ((∑ i : Fin r, 2 * (i.val + 1)) + r) = _
  rw [sum_twice_succ]
  ring

end

end D5.S1.Recurrence.DingDualIndicator
