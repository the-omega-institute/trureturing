/- GID: D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/AFiveDigitModel
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: The original modulus-five indicator recurrence has a twelve-coordinate digit system. -/

import D5.S1.Recurrence.DingDualIndicator.MahlerOrder

/-! Ding, arXiv:2612.17056v2, Equation (10.1) and Theorem 7 at modulus five. -/

open scoped BigOperators Matrix
open Matrix

namespace D5.S1.Recurrence.DingDualIndicator.AFive

/-- The original recurrence with its two published seeds. -/
def aFive : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 =>
    let u := aFive ((n+2)/2)
    if (n+2) % 2 = 0 then u
    else u + aFive ((n+2)/2 + if u % 5 = 0 then 0 else 1)
termination_by n => n
decreasing_by all_goals first | omega | (split <;> omega)

private theorem aFive_even (n : ℕ) : aFive (2*n) = aFive n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n+2 by omega, aFive.eq_3]
    rw [ite_eq_left (by omega), show (2*n+2)/2 = n+1 by omega]

private theorem aFive_odd (n : ℕ) (hn : 0 < n) :
    aFive (2*n+1) =
      if aFive n % 5 = 0 then aFive n + aFive n else aFive n + aFive (n+1) := by
  rw [show 2*n+1 = (2*n-1)+2 by omega, aFive.eq_3]
  rw [ite_eq_right (by omega), show (2*n-1+2)/2 = n by omega]
  split <;> simp [*]

/-! The coordinate order is the zero-index seed, then two entries for each
ratio 0 through 4, followed by the divisible coordinate. -/

def evenDigit : Matrix (Fin 12) (Fin 12) ℕ :=
  !![1,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,1,0,0;
     0,0,0,0,0,0,0,0,0,1,1,0;
     0,1,0,0,0,0,0,0,0,0,0,0;
     0,1,1,0,0,0,0,0,0,0,0,0;
     0,0,0,1,0,0,0,0,0,0,0,0;
     0,0,0,1,1,0,0,0,0,0,0,0;
     0,0,0,0,0,1,0,0,0,0,0,0;
     0,0,0,0,0,1,1,0,0,0,0,0;
     0,0,0,0,0,0,0,1,0,0,0,0;
     0,0,0,0,0,0,0,1,1,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,1]

def oddDigit : Matrix (Fin 12) (Fin 12) ℕ :=
  !![0,0,0,0,0,0,0,0,0,0,0,0;
     0,1,1,0,0,0,0,0,0,0,0,0;
     0,0,1,0,0,0,0,0,0,0,0,0;
     1,0,0,0,0,0,0,0,0,0,0,0;
     1,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,1,1,0,0,0;
     0,0,0,0,0,0,0,0,1,0,0,0;
     0,0,0,1,1,0,0,0,0,0,0,0;
     0,0,0,0,1,0,0,0,0,0,0,0;
     0,0,0,0,0,1,1,0,0,0,0,0;
     0,0,0,0,0,0,1,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,1,1,2]

private def initial : Fin 12 → ℕ := ![1,0,0,0,0,0,0,0,0,0,0,0]

private def inverseResidue : Fin 5 → Fin 5 := ![0,1,3,2,4]

private def block (r s : Fin 5) : Fin 6 :=
  if r = 0 then 5 else (s * inverseResidue r).castSucc

private def evenBlock : Fin 6 → Fin 6 := ![1,2,3,4,0,5]
private def oddBlock : Fin 6 → Fin 6 := ![0,3,4,2,5,5]

private def place (k : Fin 6) (u v : ℕ) : Fin 12 → ℕ :=
  if k = 5 then ![0,0,0,0,0,0,0,0,0,0,0,u]
  else fun i => if i.val = 1 + 2*k.val then u else if i.val = 2 + 2*k.val then v else 0

private theorem block_routes :
    ∀ r s : Fin 5, let w := if r = 0 then 0 else r+s
      block r w = evenBlock (block r s) ∧ block w s = oddBlock (block r s) := by
  decide +kernel

private theorem block_frozen : ∀ r s : Fin 5, block r s = 5 ↔ r = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- Each of the six blocks is checked against both twelve-coordinate digit rows.
private theorem place_routes (k : Fin 6) (u v : ℕ) :
    let w := if k = 5 then u+u else u+v
    place (evenBlock k) u w = evenDigit *ᵥ place k u v ∧
      place (oddBlock k) w v = oddDigit *ᵥ place k u v := by
  fin_cases k <;> constructor <;>
    (funext i; fin_cases i <;>
      norm_num [evenBlock, oddBlock, place, mulVec, dotProduct, Fin.sum_univ_succ,
        evenDigit, oddDigit, two_mul])

private def pairState (u v : ℕ) : Fin 12 → ℕ :=
  place (block (Fin.ofNat 5 u) (Fin.ofNat 5 v)) u v

private theorem pair_digits (u v : ℕ) :
    let w := if u % 5 = 0 then u+u else u+v
    pairState u w = evenDigit *ᵥ pairState u v ∧
      pairState w v = oddDigit *ᵥ pairState u v := by
  let r := Fin.ofNat 5 u
  let s := Fin.ofNat 5 v
  have hr : r = 0 ↔ u % 5 = 0 := Fin.ext_iff
  let w := if u % 5 = 0 then u+u else u+v
  have hadd (a b : ℕ) : Fin.ofNat 5 (a+b) = Fin.ofNat 5 a + Fin.ofNat 5 b := by
    apply Fin.ext
    exact Nat.add_mod a b 5
  have hw : Fin.ofNat 5 w = if r = 0 then 0 else r+s := by
    by_cases h : r = 0
    · rw [show w = u+u from ite_eq_left (hr.mp h), hadd, ite_eq_left h]
      change r+r = 0
      rw [h, zero_add]
    · rw [show w = u+v from ite_eq_right (mt hr.mpr h), hadd, ite_eq_right h]
  change pairState u w = _ ∧ pairState w v = _
  have routes := block_routes r s
  rw [← hw] at routes
  have hstate : (if block r s = 5 then u+u else u+v) = w := by
    rw [if_congr ((block_frozen r s).trans hr) rfl rfl]
  simp only [pairState]
  change place (block r (Fin.ofNat 5 w)) u w = _ ∧ place (block (Fin.ofNat 5 w) s) w v = _
  rw [routes.1, routes.2]
  simpa only [hstate] using place_routes (block r s) u v

/-- The consecutive recurrence entries placed in their digit coordinates. -/
def digitVector (n : ℕ) : Fin 12 → ℕ :=
  if n = 0 then initial else pairState (aFive n) (aFive (n+1))

theorem digitVector_even (n : ℕ) : digitVector (2*n) = evenDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    decide +kernel
  · rw [digitVector, ite_eq_right (by omega), aFive_even, aFive_odd _ (by omega),
      digitVector, ite_eq_right hn]
    exact (pair_digits _ _).1

theorem digitVector_odd (n : ℕ) : digitVector (2*n+1) = oddDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    have ha : aFive 2 = 1 := (aFive_even 1).trans aFive.eq_2
    simp only [Nat.mul_zero, Nat.zero_add, digitVector, one_ne_zero, ite_false, ite_true,
      aFive.eq_2, ha]
    decide +kernel
  · rw [digitVector, ite_eq_right (by omega), show 2*n+1+1 = 2*(n+1) by omega,
      aFive_even, aFive_odd _ (by omega), digitVector, ite_eq_right hn]
    exact (pair_digits _ _).2

/-- The row that reads the original sequence. -/
def output {R : Type*} [CommRing R] : Fin 12 → R := ![0,1,0,1,0,1,0,1,0,1,0,1]

theorem digitVector_read (n : ℕ) :
    (aFive n : ℚ) = output ⬝ᵥ (fun i => (digitVector n i : ℚ)) := by
  by_cases h : n = 0
  · subst n
    norm_num [aFive.eq_1, digitVector, initial, output, dotProduct, Fin.sum_univ_succ]
  · rw [digitVector, ite_eq_right h, pairState]
    generalize block (Fin.ofNat 5 (aFive n)) (Fin.ofNat 5 (aFive (n + 1))) = k
    fin_cases k <;> simp [place, output, dotProduct, Fin.sum_univ_succ]

/-- The first positive index in the divisible state is eleven, with value five. -/
theorem first_freezing_index :
    aFive 11 = 5 ∧ ∀ n : Fin 11, n ≠ 0 → aFive n.val % 5 ≠ 0 := by
  constructor
  · decide +kernel
  · decide +kernel

end D5.S1.Recurrence.DingDualIndicator.AFive
