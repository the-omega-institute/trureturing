/- GID: D5/S1/Recurrence/DingDualIndicator/AFourDigitModel
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/AFourDigitModel
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: The published modulus-four indicator recurrence has a twelve-coordinate digit model. -/

import D5.S1.Recurrence.DingDualIndicator.MahlerOrder

/-! The two digits act on the consecutive values in Ding’s modulus-four recurrence. -/

open scoped BigOperators Matrix
open Matrix

namespace D5.S1.Recurrence.DingDualIndicator.AFour

/-- The original modulus-four indicator sequence, Ding (10.1). -/
def aFour : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 =>
    let u := aFour ((n+2)/2)
    if (n+2) % 2 = 0 then u
    else u + aFour ((n+2)/2 + if u % 4 = 0 then 0 else 1)
termination_by n => n
decreasing_by
  all_goals first | omega | (split <;> omega)

private theorem aFour_even (n : ℕ) : aFour (2*n) = aFour n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n+2 by omega, aFour.eq_3]
    rw [ite_eq_left (by omega), show (2*n+2)/2 = n+1 by omega]

private theorem aFour_odd (n : ℕ) (hn : 0 < n) :
    aFour (2*n+1) =
      if aFour n % 4 = 0 then aFour n + aFour n else aFour n + aFour (n+1) := by
  rw [show 2*n+1 = (2*n-1)+2 by omega, aFour.eq_3]
  rw [ite_eq_right (by omega), show (2*n-1+2)/2 = n by omega]
  split <;> simp [*]

/-- Even digit matrix in the block order Z, (1,0), (1,1), (1,2), (1,3), (2,1), F. -/
def evenDigit : Matrix (Fin 12) (Fin 12) ℕ :=
  !![1,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,0,0,0,1,0,0,0,0;
    0,0,0,0,0,0,0,1,1,0,0,0;
    0,1,0,0,0,0,0,0,0,0,0,0;
    0,1,1,0,0,0,0,0,0,0,0,0;
    0,0,0,1,0,0,0,0,0,0,0,0;
    0,0,0,1,1,0,0,0,0,0,0,0;
    0,0,0,0,0,1,0,0,0,0,0,0;
    0,0,0,0,0,1,1,0,0,0,0,0;
    0,0,0,0,0,0,0,0,0,1,0,0;
    0,0,0,0,0,0,0,0,0,1,1,0;
    0,0,0,0,0,0,0,0,0,0,0,1]

/-- Odd digit matrix in the same block order. -/
def oddDigit : Matrix (Fin 12) (Fin 12) ℕ :=
  !![0,0,0,0,0,0,0,0,0,0,0,0;
    0,1,1,0,0,0,0,0,0,0,0,0;
    0,0,1,0,0,0,0,0,0,0,0,0;
    1,0,0,0,0,0,0,0,0,0,0,0;
    1,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,0,1,1,0,0,0,0,0;
    0,0,0,0,0,0,1,0,0,0,0,0;
    0,0,0,0,0,0,0,0,0,1,1,0;
    0,0,0,0,0,0,0,0,0,0,1,0;
    0,0,0,1,1,0,0,0,0,0,0,0;
    0,0,0,0,1,0,0,0,0,0,0,0;
    0,0,0,0,0,0,0,1,1,0,0,2]

private def initial : Fin 12 → ℕ := ![1,0,0,0,0,0,0,0,0,0,0,0]

/-- The six positive-index blocks, classified by residues up to multiplication by a unit. -/
private def pairBlock (r s : ℕ) : Fin 6 :=
  if r = 0 then 5 else if r = 2 then 4 else if s = 0 then 0
  else if s = 2 then 2 else if r = s then 1 else 3

private def place (k : Fin 6) (u v : ℕ) : Fin 12 → ℕ :=
  ![0, if k = 0 then u else 0, if k = 0 then v else 0,
       if k = 1 then u else 0, if k = 1 then v else 0,
       if k = 2 then u else 0, if k = 2 then v else 0,
       if k = 3 then u else 0, if k = 3 then v else 0,
       if k = 4 then u else 0, if k = 4 then v else 0,
       if k = 5 then u else 0]

private def pairState (u v : ℕ) : Fin 12 → ℕ := place (pairBlock (u % 4) (v % 4)) u v

private def admissible (u v : ℕ) : Prop := u % 4 = 0 ∨ u % 2 = 1 ∨ v % 2 = 1

private theorem admissible_children (u v : ℕ) (h : admissible u v) :
    let w := if u % 4 = 0 then u+u else u+v
    admissible u w ∧ admissible w v := by
  simp only [admissible] at *
  split <;> omega

private theorem admissible_pair (n : ℕ) (hn : n ≠ 0) :
    admissible (aFour n) (aFour (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      exact Or.inr (Or.inl (by rw [aFour.eq_2]))
    have hhalf := admissible_children _ _ (ih (n/2) (by omega) (by omega))
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with he | ho
    · generalize n/2 = m at he hhalf
      rw [he, aFour_even, aFour_odd _ (by omega)]
      exact hhalf.1
    · generalize n/2 = m at ho hhalf
      rw [ho, aFour_odd _ (by omega), show 2*m+1+1 = 2*(m+1) by omega, aFour_even]
      exact hhalf.2

set_option maxHeartbeats 4000000 in
private theorem pair_routes (r s : Fin 4) :
    (r ≠ 2 ∨ s = 1 ∨ s = 3) →
    ∀ u v : ℕ,
      (let w := if r = 0 then u+u else u+v
       place (pairBlock r (if r = 0 then 0 else (r.val+s.val)%4)) u w =
          evenDigit *ᵥ place (pairBlock r s) u v ∧
       place (pairBlock (if r = 0 then 0 else (r.val+s.val)%4) s) w v =
          oddDigit *ᵥ place (pairBlock r s) u v) := by
  fin_cases r <;> fin_cases s <;> norm_num
  all_goals
    intro u v
    constructor <;>
      (funext i; fin_cases i <;>
        norm_num [pairBlock, place, mulVec, dotProduct, Fin.sum_univ_succ, evenDigit,
          oddDigit, two_mul, add_assoc])

private theorem pair_digits (u v : ℕ) (h : admissible u v) :
    let w := if u % 4 = 0 then u+u else u+v
    pairState u w = evenDigit *ᵥ pairState u v ∧
    pairState w v = oddDigit *ᵥ pairState u v := by
  let r : Fin 4 := ⟨u % 4, Nat.mod_lt _ (by decide)⟩
  let s : Fin 4 := ⟨v % 4, Nat.mod_lt _ (by decide)⟩
  have hrs : r ≠ 2 ∨ s = 1 ∨ s = 3 := by
    simp only [admissible] at h
    by_cases hr : r = 2
    · have hru := congrArg Fin.val hr
      change u % 4 = 2 at hru
      rcases (show v % 4 = 1 ∨ v % 4 = 3 by omega) with hv | hv
      · exact Or.inr (Or.inl (Fin.ext hv))
      · exact Or.inr (Or.inr (Fin.ext hv))
    · exact Or.inl hr
  have hr : r = 0 ↔ u % 4 = 0 := Fin.ext_iff
  have hw : (if u % 4 = 0 then u+u else u+v) % 4 =
      if u % 4 = 0 then 0 else (u%4 + v%4)%4 := by
    split <;> omega
  simpa only [pairState, hr, hw, r, s] using pair_routes r s hrs u v

/-- Source-derived digit coordinates, with the leading-zero state at index zero. -/
def digitVector (n : ℕ) : Fin 12 → ℕ :=
  if n = 0 then initial else pairState (aFour n) (aFour (n+1))

theorem digitVector_even (n : ℕ) : digitVector (2*n) = evenDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    decide +kernel
  · rw [digitVector, ite_eq_right (by omega), aFour_even, aFour_odd _ (by omega),
      digitVector, ite_eq_right hn]
    exact (pair_digits _ _ (admissible_pair _ hn)).1

theorem digitVector_odd (n : ℕ) : digitVector (2*n+1) = oddDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    have ha : aFour 2 = 1 := (aFour_even 1).trans aFour.eq_2
    simp only [Nat.mul_zero, Nat.zero_add, digitVector, one_ne_zero, ite_false, ite_true,
      aFour.eq_2, ha]
    decide +kernel
  · rw [digitVector, ite_eq_right (by omega), show 2*n+1+1 = 2*(n+1) by omega,
      aFour_even, aFour_odd _ (by omega), digitVector, ite_eq_right hn]
    exact (pair_digits _ _ (admissible_pair _ hn)).2

/-- The row that reads the original sequence from the digit coordinates. -/
def fullOutput {R : Type*} [CommRing R] : Fin 12 → R := ![0,1,0,1,0,1,0,1,0,1,0,1]

theorem digitVector_read (n : ℕ) :
    (aFour n : ℚ) = fullOutput ⬝ᵥ (fun i => (digitVector n i : ℚ)) := by
  by_cases h : n = 0
  · subst n
    norm_num [aFour.eq_1, digitVector, initial, fullOutput, dotProduct, Fin.sum_univ_succ]
  · rw [digitVector, ite_eq_right h, pairState]
    generalize pairBlock (aFour n % 4) (aFour (n+1) % 4) = k
    fin_cases k <;> simp [place, fullOutput, dotProduct, Fin.sum_univ_succ]

end D5.S1.Recurrence.DingDualIndicator.AFour
