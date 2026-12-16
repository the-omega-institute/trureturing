/- GID: D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.LaurentSeries]
   utility: none
   digest: A finite digit realization for Ding’s original modulus-eight series. -/

import D5.S1.Recurrence.DingOriginalIndicator.Transcendence
import D5.S1.Recurrence.DingDualIndicator.AFiveMahlerOrder

/-! Ding, arXiv:2612.17056v2, (10.1) and §13, Question 5 at modulus eight. -/

open scoped BigOperators Matrix LaurentSeries
open Matrix

namespace D5.S1.Recurrence.DingOriginalIndicator.AEight

open DingDualIndicator
open AFive (rationalOrders rational_order_iff)
open AFour (signedMinors signedMinors_mul det_ne_zero_of_evaluation rational_det_of_modular)

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ
private abbrev F := ZMod 101
private abbrev source : ℕ → ℕ := (sourceSolution 8).val

/-- The generating function of the original Ding sequence at modulus eight. -/
def aEightSeries : PowerSeries ℚ := indicatorSeries (sourceSolution 8).val

-- The seed precedes the pairs for (1,0), …, (1,7), (2,1), (2,3), (4,1).
-- The final entry keeps only the first coordinate of the divisible state.
private def evenRows (i : Fin 24) : List (Fin 24) :=
  match i.val with
  | 0 => [0]
  | 1 => [15]
  | 2 => [15, 16]
  | 3 => [1]
  | 4 => [1, 2]
  | 5 => [3]
  | 6 => [3, 4]
  | 7 => [5]
  | 8 => [5, 6]
  | 9 => [7]
  | 10 => [7, 8]
  | 11 => [9]
  | 12 => [9, 10]
  | 13 => [11]
  | 14 => [11, 12]
  | 15 => [13]
  | 16 => [13, 14]
  | 17 => [19]
  | 18 => [19, 20]
  | 19 => [17]
  | 20 => [17, 18]
  | 21 => [21]
  | 22 => [21, 22]
  | _ => [23]

private def oddRows (i : Fin 24) : List (Fin 24) :=
  match i.val with
  | 0 => []
  | 1 => [1, 2]
  | 2 => [2]
  | 3 => [0]
  | 4 => [0]
  | 5 => [13, 14]
  | 6 => [14]
  | 7 => [17, 18]
  | 8 => [18]
  | 9 => [9, 10]
  | 10 => [10]
  | 11 => [21, 22]
  | 12 => [22]
  | 13 => [5, 6]
  | 14 => [6]
  | 15 => [19, 20]
  | 16 => [20]
  | 17 => [3, 4]
  | 18 => [4]
  | 19 => [11, 12]
  | 20 => [12]
  | 21 => [7, 8]
  | 22 => [8]
  | _ => [15, 16, 23, 23]

private def sumRow {R : Type*} [AddMonoid R] (row : List (Fin 24)) (v : Fin 24 → R) : R :=
  (row.map v).sum

private def initial (i : Fin 24) : ℕ := if i = 0 then 1 else 0

private def admissible (r s : Fin 8) : Prop :=
  r = 0 ∨ r.val % 2 = 1 ∨ s.val % 2 = 1

-- Each odd residue modulo eight is its own inverse. When the first residue
-- is even, normalize by the odd second residue and group its unit orbit.
private def block (r s : Fin 8) : Fin 12 :=
  if r = 0 then 11
  else if r.val % 2 = 1 then Fin.ofNat 12 (r*s).val
  else if (r*s).val = 4 then 10
  else if (r*s).val = 2 then 8 else 9

private def evenBlock (k : Fin 12) : Fin 12 :=
  ![1,2,3,4,5,6,7,0,9,8,10,11] k

private def oddBlock (k : Fin 12) : Fin 12 :=
  ![0,8,6,10,4,9,2,11,3,7,5,11] k

private def place (k : Fin 12) (u v : ℕ) (i : Fin 24) : ℕ :=
  if k = 11 then if i = 23 then u else 0
  else if i.val = 1 + 2*k.val then u else if i.val = 2 + 2*k.val then v else 0

set_option maxHeartbeats 6000000 in
private theorem place_routes (k : Fin 12) (u v : ℕ) :
    let w := if k = 11 then u+u else u+v
    place (evenBlock k) u w = (fun i => sumRow (evenRows i) (place k u v)) ∧
      place (oddBlock k) w v = (fun i => sumRow (oddRows i) (place k u v)) := by
  fin_cases k <;> constructor <;>
    (funext i; fin_cases i <;>
      norm_num [evenBlock, oddBlock, place, sumRow, evenRows, oddRows])

private def residue (u : ℕ) : Fin 8 := Fin.ofNat 8 u

private theorem residue_add (u v : ℕ) : residue (u+v) = residue u + residue v :=
  Fin.ext (Nat.add_mod u v 8)

private theorem residue_eq_zero (u : ℕ) : residue u = 0 ↔ 8 ∣ u :=
  Fin.ext_iff.trans Nat.dvd_iff_mod_eq_zero.symm

private def next (u v : ℕ) : ℕ := if 8 ∣ u then u+u else u+v

private theorem residue_next (u v : ℕ) :
    residue (next u v) = if residue u = 0 then 0 else residue u + residue v := by
  by_cases h : residue u = 0
  · rw [next, if_pos ((residue_eq_zero u).mp h), residue_add, if_pos h, h, zero_add]
  · rw [next, if_neg (mt (residue_eq_zero u).mpr h), residue_add, if_neg h]

private theorem block_routes : ∀ r s : Fin 8, admissible r s →
    let w := if r = 0 then 0 else r+s
    (admissible r w ∧ admissible w s) ∧
      (block r w = evenBlock (block r s) ∧ block w s = oddBlock (block r s)) := by
  unfold admissible
  decide +kernel

private theorem block_divisible : ∀ r s : Fin 8, block r s = 11 ↔ r = 0 := by
  decide +kernel

private def pairState (u v : ℕ) : Fin 24 → ℕ :=
  place (block (residue u) (residue v)) u v

private theorem pair_digits (u v : ℕ) (h : admissible (residue u) (residue v)) :
    pairState u (next u v) = (fun i => sumRow (evenRows i) (pairState u v)) ∧
      pairState (next u v) v = (fun i => sumRow (oddRows i) (pairState u v)) := by
  have routes := (block_routes _ _ h).2
  rw [← residue_next] at routes
  change place (block (residue u) (residue (next u v))) u (next u v) = _ ∧
    place (block (residue (next u v)) (residue v)) (next u v) v = _
  rw [routes.1, routes.2]
  have hw : (if block (residue u) (residue v) = 11 then u+u else u+v) = next u v := by
    rw [next, if_congr ((block_divisible _ _).trans (residue_eq_zero u)) rfl rfl]
  simpa only [hw, pairState] using place_routes (block (residue u) (residue v)) u v

private theorem source_even (n : ℕ) (hn : 0 < n) : source (2*n) = source n :=
  ((sourceSolution 8).property.2.2 n hn).1

private theorem source_odd (n : ℕ) (hn : 0 < n) :
    source (2*n+1) = next (source n) (source (n+1)) := by
  have h := ((sourceSolution 8).property.2.2 n hn).2
  change source (2*n+1) = source n + source (n + if 8 ∣ source n then 0 else 1) at h
  rw [h, next]
  split <;> simp [*]

private theorem source_one : source 1 = 1 := (sourceSolution 8).property.2.1

private theorem source_two : source 2 = 1 := (source_even 1 (by decide)).trans source_one

private theorem source_admissible (n : ℕ) (hn : 0 < n) :
    admissible (residue (source n)) (residue (source (n+1))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hbase : n = 1
    · subst n
      rw [source_one, show 1+1 = 2 by decide, source_two]
      unfold admissible
      decide +kernel
    have hm : 0 < n/2 := by omega
    have h := (block_routes _ _ (ih (n/2) (by omega) hm)).1
    rw [← residue_next, ← source_odd _ hm] at h
    by_cases he : n % 2 = 0
    · rw [← show 2*(n/2) = n by omega, source_even _ hm]
      exact h.1
    · rw [← show 2*(n/2)+1 = n by omega, show 2*(n/2)+1+1 = 2*(n/2+1) by omega,
        source_even _ (by omega)]
      exact h.2

private def digitVector (n : ℕ) : Fin 24 → ℕ :=
  if n = 0 then initial else pairState (source n) (source (n+1))

private theorem digit_even (n : ℕ) :
    digitVector (2*n) = fun i => sumRow (evenRows i) (digitVector n) := by
  by_cases hn : n = 0
  · subst n
    decide +kernel
  · rw [digitVector, if_neg (by omega), source_even _ (by omega), source_odd _ (by omega),
      digitVector, if_neg hn]
    exact (pair_digits _ _ (source_admissible n (by omega))).1

private theorem digit_odd (n : ℕ) :
    digitVector (2*n+1) = fun i => sumRow (oddRows i) (digitVector n) := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.mul_zero, Nat.zero_add, digitVector, one_ne_zero, ite_false, ite_true,
      source_one, source_two, Nat.reduceAdd]
    decide +kernel
  · rw [digitVector, if_neg (by omega), show 2*n+1+1 = 2*(n+1) by omega,
      source_even _ (by omega), source_odd _ (by omega), digitVector, if_neg hn]
    exact (pair_digits _ _ (source_admissible n (by omega))).2

private def outputRows : List (Fin 24) := [1,3,5,7,9,11,13,15,17,19,21,23]

set_option maxHeartbeats 1000000 in
private theorem digit_read (n : ℕ) : source n = sumRow outputRows (digitVector n) := by
  by_cases h : n = 0
  · subst n
    rw [show source 0 = 0 from (sourceSolution 8).property.1]
    decide +kernel
  · rw [digitVector, if_neg h, pairState]
    generalize block (residue (source n)) (residue (source (n+1))) = k
    fin_cases k <;> norm_num [place, outputRows, sumRow]

end D5.S1.Recurrence.DingOriginalIndicator.AEight
