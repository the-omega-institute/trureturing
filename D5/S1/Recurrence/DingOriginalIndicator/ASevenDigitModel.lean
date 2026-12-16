/- GID: D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Determinant.Basic]
   utility: none
   digest: Ding’s original modulus-seven recurrence has a sixteen-coordinate digit realization. -/

import D5.S1.Recurrence.DingOriginalIndicator.Transcendence
import D5.S1.Recurrence.DingDualIndicator.MahlerOrder

/-! The coordinate order for Ding, arXiv:2612.17056v2, (10.1), is the
zero-index seed, two entries for each ratio from 0 through 6, and the divisible entry. -/

open scoped BigOperators Matrix
open Matrix

namespace D5.S1.Recurrence.DingOriginalIndicator.ASeven

private abbrev source : ℕ → ℕ := (sourceSolution 7).val

/-- The even binary digit transition on the sixteen coordinates. -/
def evenDigit : Matrix (Fin 16) (Fin 16) ℕ :=
  !![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0;
     0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0;
     0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]

/-- The odd binary digit transition on the sixteen coordinates. -/
def oddDigit : Matrix (Fin 16) (Fin 16) ℕ :=
  !![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
     1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0;
     0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0;
     0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0;
     0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2]

private def initial : Fin 16 → ℕ := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def inverseResidue : Fin 7 → Fin 7 := ![0,1,4,5,2,3,6]

private def block (r s : Fin 7) : Fin 8 :=
  if r = 0 then 7 else (s * inverseResidue r).castSucc

private def evenBlock : Fin 8 → Fin 8 := ![1,2,3,4,5,6,0,7]
private def oddBlock : Fin 8 → Fin 8 := ![0,4,3,6,5,2,7,7]

private def place (k : Fin 8) (u v : ℕ) : Fin 16 → ℕ :=
  if k = 7 then ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,u]
  else fun i => if i.val = 1 + 2*k.val then u else if i.val = 2 + 2*k.val then v else 0

set_option maxHeartbeats 6000000 in
-- Check both 16-entry digit transitions for each of the eight blocks.
private theorem place_routes (k : Fin 8) (u v : ℕ) :
    let w := if k = 7 then u+u else u+v
    place (evenBlock k) u w = evenDigit *ᵥ place k u v ∧
      place (oddBlock k) w v = oddDigit *ᵥ place k u v := by
  fin_cases k <;> constructor <;>
    (funext i; fin_cases i <;>
      norm_num [evenBlock, oddBlock, place, mulVec, dotProduct, Fin.sum_univ_succ,
        evenDigit, oddDigit, two_mul])

private def pairState (u v : ℕ) : Fin 16 → ℕ :=
  place (block (Fin.ofNat 7 u) (Fin.ofNat 7 v)) u v

private theorem pair_digits (u v : ℕ) :
    let w := if 7 ∣ u then u+u else u+v
    pairState u w = evenDigit *ᵥ pairState u v ∧
      pairState w v = oddDigit *ᵥ pairState u v := by
  let r := Fin.ofNat 7 u
  let s := Fin.ofNat 7 v
  have hr : r = 0 ↔ 7 ∣ u := Fin.ext_iff.trans Nat.dvd_iff_mod_eq_zero.symm
  let w := if 7 ∣ u then u+u else u+v
  have hadd (a b : ℕ) : Fin.ofNat 7 (a+b) = Fin.ofNat 7 a + Fin.ofNat 7 b := by
    apply Fin.ext
    exact Nat.add_mod a b 7
  have hw : Fin.ofNat 7 w = if r = 0 then 0 else r+s := by
    by_cases h : r = 0
    · rw [show w = u+u from ite_eq_left (hr.mp h), hadd, ite_eq_left h]
      change r+r = 0
      rw [h, zero_add]
    · rw [show w = u+v from ite_eq_right (mt hr.mpr h), hadd, ite_eq_right h]
  change pairState u w = _ ∧ pairState w v = _
  have blockRoutes :
      ∀ r s : Fin 7, let w := if r = 0 then 0 else r+s
        block r w = evenBlock (block r s) ∧ block w s = oddBlock (block r s) := by
    decide +kernel
  have blockDivisible : ∀ r s : Fin 7, block r s = 7 ↔ r = 0 := by
    decide +kernel
  have routes := blockRoutes r s
  rw [← hw] at routes
  have hstate : (if block r s = 7 then u+u else u+v) = w := by
    rw [if_congr ((blockDivisible r s).trans hr) rfl rfl]
  change place (block r (Fin.ofNat 7 w)) u w = _ ∧
    place (block (Fin.ofNat 7 w) s) w v = _
  rw [routes.1, routes.2]
  simpa only [hstate, pairState] using place_routes (block r s) u v

/-- The source coefficients at consecutive indices in their digit coordinates. -/
def digitVector (n : ℕ) : Fin 16 → ℕ :=
  if n = 0 then initial else pairState (source n) (source (n+1))

private theorem source_odd (n : ℕ) (hn : 0 < n) :
    source (2*n+1) = if 7 ∣ source n then source n + source n else source n + source (n+1) := by
  have h : source (2*n+1) = source n + source (n + if 7 ∣ source n then 0 else 1) :=
    ((sourceSolution 7).property.2.2 n hn).2
  rw [h]
  split <;> simp [*]

theorem digitVector_even (n : ℕ) : digitVector (2*n) = evenDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    decide +kernel
  · have he : source (2*n) = source n := ((sourceSolution 7).property.2.2 n (by omega)).1
    rw [digitVector, ite_eq_right (by omega), he, source_odd _ (by omega),
      digitVector, ite_eq_right hn]
    exact (pair_digits _ _).1

theorem digitVector_odd (n : ℕ) : digitVector (2*n+1) = oddDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    have h₁ : source 1 = 1 := (sourceSolution 7).property.2.1
    have h₂ : source 2 = 1 := (((sourceSolution 7).property.2.2 1 (by decide)).1).trans h₁
    simp only [Nat.mul_zero, Nat.zero_add, digitVector, one_ne_zero, ite_false, ite_true,
      h₁, h₂, Nat.reduceAdd]
    decide +kernel
  · have he : source (2*(n+1)) = source (n+1) :=
      ((sourceSolution 7).property.2.2 (n+1) (by omega)).1
    rw [digitVector, ite_eq_right (by omega), show 2*n+1+1 = 2*(n+1) by omega,
      he, source_odd _ (by omega), digitVector, ite_eq_right hn]
    exact (pair_digits _ _).2

/-- The output row reads the first entry of each active pair and the divisible entry. -/
def output {R : Type*} [CommRing R] : Fin 16 → R := ![0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]

theorem digitVector_read (n : ℕ) :
    ((sourceSolution 7).val n : ℚ) = output ⬝ᵥ (fun i => (digitVector n i : ℚ)) := by
  change (source n : ℚ) = _
  by_cases h : n = 0
  · subst n
    have h₀ : source 0 = 0 := (sourceSolution 7).property.1
    norm_num [h₀, digitVector, initial, output, dotProduct, Fin.sum_univ_succ]
  · rw [digitVector, ite_eq_right h, pairState]
    generalize block (Fin.ofNat 7 (source n)) (Fin.ofNat 7 (source (n + 1))) = k
    fin_cases k <;> simp [place, output, dotProduct, Fin.sum_univ_succ]

end D5.S1.Recurrence.DingOriginalIndicator.ASeven
