/- GID: D5/S1/Recurrence/DingDualIndicator/ASixDigitModel
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/ASixDigitModel
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: Ding’s modulus-six indicator recurrence has a 24-coordinate digit model and three adjacent shift relations. -/

import D5.S1.Recurrence.DingDualIndicator.MahlerOrder

/-! The digit model of the original recurrence in Ding, arXiv:2612.17056v2, (10.1). -/

open scoped BigOperators Matrix
open Matrix

namespace D5.S1.Recurrence.DingDualIndicator.ASix

/-- The original modulus-six indicator sequence, Ding (10.1). -/
def aSix : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 =>
    let u := aSix ((n+2)/2)
    if (n+2) % 2 = 0 then u
    else u + aSix ((n+2)/2 + if u % 6 = 0 then 0 else 1)
termination_by n => n
decreasing_by
  all_goals first | omega | (split <;> omega)

private theorem aSix_even (n : ℕ) : aSix (2*n) = aSix n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n+2 by omega, aSix.eq_3]
    rw [ite_eq_left (by omega), show (2*n+2)/2 = n+1 by omega]

private theorem aSix_odd (n : ℕ) (hn : 0 < n) :
    aSix (2*n+1) =
      if aSix n % 6 = 0 then aSix n + aSix n else aSix n + aSix (n+1) := by
  rw [show 2*n+1 = (2*n-1)+2 by omega, aSix.eq_3]
  rw [ite_eq_right (by omega), show (2*n-1+2)/2 = n by omega]
  split <;> simp [*]

/-- Even digit in the order seed, eleven active residue blocks, frozen. -/
def evenDigit : Matrix (Fin 24) (Fin 24) ℕ :=
  of fun i j => (![
    (if j = 0 then 1 else 0),
    (if j = 11 then 1 else 0),
    (if j = 11 ∨ j = 12 then 1 else 0),
    (if j = 1 then 1 else 0),
    (if j = 1 ∨ j = 2 then 1 else 0),
    (if j = 3 then 1 else 0),
    (if j = 3 ∨ j = 4 then 1 else 0),
    (if j = 5 then 1 else 0),
    (if j = 5 ∨ j = 6 then 1 else 0),
    (if j = 7 then 1 else 0),
    (if j = 7 ∨ j = 8 then 1 else 0),
    (if j = 9 then 1 else 0),
    (if j = 9 ∨ j = 10 then 1 else 0),
    (if j = 17 then 1 else 0),
    (if j = 17 ∨ j = 18 then 1 else 0),
    (if j = 13 then 1 else 0),
    (if j = 13 ∨ j = 14 then 1 else 0),
    (if j = 15 then 1 else 0),
    (if j = 15 ∨ j = 16 then 1 else 0),
    (if j = 21 then 1 else 0),
    (if j = 21 ∨ j = 22 then 1 else 0),
    (if j = 19 then 1 else 0),
    (if j = 19 ∨ j = 20 then 1 else 0),
    (if j = 23 then 1 else 0)] : Fin 24 → ℕ) i

/-- Odd digit in the same order. -/
def oddDigit : Matrix (Fin 24) (Fin 24) ℕ :=
  of fun i j => (![
    0,
    (if j = 1 ∨ j = 2 then 1 else 0),
    (if j = 2 then 1 else 0),
    (if j = 0 then 1 else 0),
    (if j = 0 then 1 else 0),
    (if j = 9 ∨ j = 10 then 1 else 0),
    (if j = 10 then 1 else 0),
    (if j = 15 ∨ j = 16 then 1 else 0),
    (if j = 16 then 1 else 0),
    (if j = 21 ∨ j = 22 then 1 else 0),
    (if j = 22 then 1 else 0),
    (if j = 17 ∨ j = 18 then 1 else 0),
    (if j = 18 then 1 else 0),
    (if j = 3 ∨ j = 4 then 1 else 0),
    (if j = 4 then 1 else 0),
    (if j = 7 ∨ j = 8 then 1 else 0),
    (if j = 8 then 1 else 0),
    (if j = 19 ∨ j = 20 then 1 else 0),
    (if j = 20 then 1 else 0),
    (if j = 13 ∨ j = 14 then 1 else 0),
    (if j = 14 then 1 else 0),
    (if j = 5 ∨ j = 6 then 1 else 0),
    (if j = 6 then 1 else 0),
    (if j = 11 ∨ j = 12 then 1 else 0) + (if j = 23 then 2 else 0)] : Fin 24 → ℕ) i

private def initial : Fin 24 → ℕ := fun i => if i = 0 then 1 else 0

/-- First coordinate of the block for residues up to simultaneous negation.
An active pair is primitive modulo both two and three. Slot 23 retains only the
first value when the first residue is zero. -/
private def firstSlot (r s : Fin 6) : Fin 24 :=
  (![![23, 23, 23, 23, 23, 23], ![1, 3, 5, 7, 9, 11], ![23, 13, 23, 15, 23, 17], ![23, 19, 21, 23, 21, 19], ![23, 17, 23, 15, 23, 13], ![1, 11, 9, 7, 5, 3]] : Fin 6 → Fin 6 → Fin 24) r s

private def placement (r s : Fin 6) : Matrix (Fin 24) (Fin 2) ℕ :=
  of fun i j =>
    if j = 0 then (if i = firstSlot r s then 1 else 0)
    else (if (firstSlot r s).val + 1 = i.val then 1 else 0)

private def pair (u v : ℕ) : Fin 2 → ℕ := ![u, v]

private def residue (u : ℕ) : Fin 6 := ⟨u % 6, Nat.mod_lt _ (by decide)⟩

private def pairState (u v : ℕ) : Fin 24 → ℕ :=
  placement (residue u) (residue v) *ᵥ pair u v

private def admissible (u v : ℕ) : Prop :=
  u % 6 = 0 ∨ (u % 2 ≠ 0 ∨ v % 2 ≠ 0) ∧ (u % 3 ≠ 0 ∨ v % 3 ≠ 0)

private theorem admissible_children (u v : ℕ) (h : admissible u v) :
    let w := if u % 6 = 0 then u+u else u+v
    admissible u w ∧ admissible w v := by
  unfold admissible at *
  split <;> omega

private theorem admissible_pair (n : ℕ) (hn : n ≠ 0) :
    admissible (aSix n) (aSix (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      simp [admissible, aSix.eq_2]
    have hhalf := admissible_children _ _ (ih (n/2) (by omega) (by omega))
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with he | ho
    · generalize n/2 = m at he hhalf
      rw [he, aSix_even, aSix_odd _ (by omega)]
      exact hhalf.1
    · generalize n/2 = m at ho hhalf
      rw [ho, aSix_odd _ (by omega), show 2*m+1+1 = 2*(m+1) by omega, aSix_even]
      exact hhalf.2

private def leftShear (r : Fin 6) : Matrix (Fin 2) (Fin 2) ℕ :=
  if r = 0 then !![1,0; 2,0] else !![1,0; 1,1]

private def rightShear (r : Fin 6) : Matrix (Fin 2) (Fin 2) ℕ :=
  if r = 0 then !![2,0; 0,1] else !![1,1; 0,1]

private def childResidue (r s : Fin 6) : Fin 6 :=
  if r = 0 then 0 else r+s

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pair_digits (u v : ℕ) (h : admissible u v) :
    let w := if u % 6 = 0 then u+u else u+v
    pairState u w = evenDigit *ᵥ pairState u v ∧
    pairState w v = oddDigit *ᵥ pairState u v := by
  have routes : ∀ r s : Fin 6, admissible r.val s.val →
      ∀ i : Fin 24, ∀ j : Fin 2,
        (placement r (childResidue r s) * leftShear r) i j =
            (evenDigit * placement r s) i j ∧
        (placement (childResidue r s) s * rightShear r) i j =
            (oddDigit * placement r s) i j := by
    unfold admissible
    decide +kernel
  let r := residue u
  let s := residue v
  let w := if u % 6 = 0 then u+u else u+v
  have hr : r = 0 ↔ u % 6 = 0 := Fin.ext_iff
  have hw : residue w = childResidue r s := by
    apply Fin.ext
    change w % 6 = (childResidue r s).val
    by_cases hz : u % 6 = 0
    · simp [childResidue, hr.mpr hz, w, hz]
      omega
    · simp [childResidue, mt hr.mp hz, w, hz, r, s, residue, Fin.val_add, Nat.add_mod]
  have hrs : admissible r.val s.val := by
    change admissible (u % 6) (v % 6)
    unfold admissible at *
    omega
  have hl : leftShear r *ᵥ pair u v = pair u w := by
    funext i
    fin_cases i <;> by_cases hz : u % 6 = 0 <;>
      simp [leftShear, hr, hz, pair, w, mulVec, dotProduct, Fin.sum_univ_two, two_mul]
  have ho : rightShear r *ᵥ pair u v = pair w v := by
    funext i
    fin_cases i <;> by_cases hz : u % 6 = 0 <;>
      simp [rightShear, hr, hz, pair, w, mulVec, dotProduct, Fin.sum_univ_two, two_mul]
  change pairState u w = _ ∧ pairState w v = _
  constructor
  · change placement r (residue w) *ᵥ pair u w = _
    rw [hw, ← hl, mulVec_mulVec, Matrix.ext fun i j => (routes r s hrs i j).1,
      ← mulVec_mulVec]
    rfl
  · change placement (residue w) s *ᵥ pair w v = _
    rw [hw, ← ho, mulVec_mulVec, Matrix.ext fun i j => (routes r s hrs i j).2,
      ← mulVec_mulVec]
    rfl

/-- Source-derived coordinates, with the leading-zero state at index zero. -/
def digitVector (n : ℕ) : Fin 24 → ℕ :=
  if n = 0 then initial else pairState (aSix n) (aSix (n+1))

theorem digitVector_even (n : ℕ) : digitVector (2*n) = evenDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    decide +kernel
  · rw [digitVector, ite_eq_right (by omega), aSix_even, aSix_odd _ (by omega),
      digitVector, ite_eq_right hn]
    exact (pair_digits _ _ (admissible_pair _ hn)).1

theorem digitVector_odd (n : ℕ) : digitVector (2*n+1) = oddDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    have ha : aSix 2 = 1 := (aSix_even 1).trans aSix.eq_2
    simp only [Nat.mul_zero, Nat.zero_add, digitVector, one_ne_zero, ite_false, ite_true,
      aSix.eq_2, ha]
    decide +kernel
  · rw [digitVector, ite_eq_right (by omega), show 2*n+1+1 = 2*(n+1) by omega,
      aSix_even, aSix_odd _ (by omega), digitVector, ite_eq_right hn]
    exact (pair_digits _ _ (admissible_pair _ hn)).2

/-- The readout selects the first value from each active or frozen block. -/
def fullOutput (i : Fin 24) : ℕ := i.val % 2

theorem digitVector_read (n : ℕ) : aSix n = fullOutput ⬝ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    decide +kernel
  · rw [digitVector, ite_eq_right hn, pairState, dotProduct_mulVec]
    have read_placement : ∀ r s : Fin 6, ∀ j : Fin 2,
        (fullOutput ᵥ* placement r s) j = (if j = 0 then 1 else 0) := by
      decide +kernel
    have h : (fullOutput ᵥ* placement (residue (aSix n)) (residue (aSix (n+1)))) =
        fun j => if j = 0 then 1 else 0 := funext (read_placement _ _)
    rw [h]
    simp [pair, dotProduct, Fin.sum_univ_two]

/-- Select the first coordinate with gcd two, or with gcd three split by the
parity of the second value. -/
def leftSelector : Matrix (Fin 3) (Fin 24) ℕ :=
  of fun i j => (![if j = 13 ∨ j = 15 ∨ j = 17 then 1 else 0,
    if j = 21 then 1 else 0, if j = 19 then 1 else 0] : Fin 3 → ℕ) i

/-- Select the second coordinate with gcd two, or with gcd three split by the
complementary parity of the first value. -/
def rightSelector : Matrix (Fin 3) (Fin 24) ℕ :=
  of fun i j => (![if j = 6 ∨ j = 10 ∨ j = 22 then 1 else 0,
    if j = 8 then 1 else 0, if j = 16 then 1 else 0] : Fin 3 → ℕ) i

/-- The even digit exchanges the two parity classes of the gcd-three relation. -/
def exchange : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The two digit matrices combined as a polynomial transition. -/
def transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 24) (Fin 24) R :=
  (evenDigit.map (Nat.castRingHom R)) + x • (oddDigit.map (Nat.castRingHom R))

/-- The selector pencil, with the predecessor weighted by the series variable. -/
def selectors {R : Type*} [CommRing R] (x : R) : Matrix (Fin 3) (Fin 24) R :=
  leftSelector.map (Nat.castRingHom R) - x • rightSelector.map (Nat.castRingHom R)

private theorem selector_laws {R : Type*} [CommRing R] (x : R) :
    (∀ n, leftSelector *ᵥ digitVector n =
      if n = 0 then 0 else rightSelector *ᵥ digitVector (n-1)) ∧
    selectors x * transition x = (selectors (x^2)).submatrix exchange id := by
  have digits :
      leftSelector * evenDigit = leftSelector.submatrix exchange id ∧
      rightSelector * oddDigit = rightSelector.submatrix exchange id ∧
      leftSelector * oddDigit = rightSelector * evenDigit := by
    decide +kernel
  constructor
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hz : n = 0
      · subst n
        decide +kernel
      rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with he | ho
      · have hm : n/2 ≠ 0 := by omega
        have hsm := ih (n/2) (by omega)
        rw [ite_eq_right hm] at hsm
        generalize n/2 = m at he hm hsm
        rw [he, ite_eq_right (by omega), show 2*m-1 = 2*(m-1)+1 by omega,
          digitVector_even, digitVector_odd, mulVec_mulVec, mulVec_mulVec,
          digits.1, digits.2.1]
        exact funext fun i => congrFun hsm (exchange i)
      · generalize n/2 = m at ho
        rw [ho, ite_eq_right (by omega), show 2*m+1-1 = 2*m by omega,
          digitVector_odd, digitVector_even, mulVec_mulVec, mulVec_mulVec, digits.2.2]
  · have h₀ := congrArg (fun M : Matrix (Fin 3) (Fin 24) ℕ => M.map (Nat.castRingHom R))
      digits.1
    have h₁ := congrArg (fun M : Matrix (Fin 3) (Fin 24) ℕ => M.map (Nat.castRingHom R))
      digits.2.1
    have h₂ := congrArg (fun M : Matrix (Fin 3) (Fin 24) ℕ => M.map (Nat.castRingHom R))
      digits.2.2
    simp only [Matrix.map_mul] at h₀ h₁ h₂
    unfold selectors transition
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, h₀, h₁, h₂, smul_smul, ← pow_two]
    have h : ∀ a b c : Matrix (Fin 3) (Fin 24) R, a + b - (b + c) = a - c := by
      intros
      abel
    rw [h]
    rfl

/-- At each index the left selector equals the right selector at the preceding
index, with zero history at the seed. -/
theorem selector_adjacent (n : ℕ) :
    leftSelector *ᵥ digitVector n =
      if n = 0 then 0 else rightSelector *ᵥ digitVector (n-1) :=
  (selector_laws (0 : ℤ)).1 n

/-- The selector pencil transports through the digit pencil by exchanging the
two parity classes. -/
theorem selector_transport {R : Type*} [CommRing R] (x : R) :
    selectors x * transition x = (selectors (x^2)).submatrix exchange id :=
  (selector_laws x).2

end D5.S1.Recurrence.DingDualIndicator.ASix
