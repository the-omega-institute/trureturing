/- GID: D5/S1/Recurrence/DingThueMorse/MahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingThueMorse/MahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand,
     mathlib/module/Mathlib.LinearAlgebra.Matrix.Adjugate]
   utility: none
   digest: The Thue-Morse-coupled Stern sequence and its homogeneous 2-Mahler equation. -/

import D5.S1.Recurrence.DingDualIndicator.MahlerOrder
import D5.S1.Words.ThueMorseDyadic

/-!
The recurrence is (11.3) of Ding, arXiv:2612.17056v2. Its five digit
coordinates satisfy a first-order matrix equation with one polynomial row relation.
-/

open scoped BigOperators Matrix

namespace D5.S1.Recurrence.DingThueMorse

open Matrix
open D5.S1.Words.Complexity (thueMorse thueMorse_two_mul thueMorse_two_mul_add_one)

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ

/-- Ding's Thue–Morse-coupled Stern sequence, with self-referential parity. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 =>
    if (n+2) % 2 = 0 then stern ((n+2)/2)
    else
      let m := (n+2)/2
      stern m + 2 * stern (m + stern m % 2) + 1
termination_by n => n
decreasing_by all_goals omega

private theorem stern_even (n : ℕ) : stern (2*n) = stern n := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [show 2*(m+1) = 2*m+2 by omega, stern.eq_3, ite_eq_left (by omega)]
    congr 1
    omega

private theorem stern_odd (n : ℕ) :
    stern (2*n+1) = stern n + 2 * stern (n + stern n % 2) + 1 := by
  cases n with
  | zero => exact (by decide +kernel)
  | succ m =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, stern.eq_3, ite_eq_right (by omega)]
    rw [show (2*m+1+2)/2 = m+1 by omega]

private theorem stern_parity (n : ℕ) : stern n % 2 = (thueMorse n).toNat := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      decide +kernel
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · rw [stern_even, thueMorse_two_mul, ih m (by omega)]
    · rw [stern_odd, thueMorse_two_mul_add_one]
      have hm := ih m (by omega)
      cases hb : thueMorse m <;> rw [hb] at hm <;>
        simp [Bool.toNat] at hm ⊢ <;> omega

/-- The ordinary rational series of Ding's Thue–Morse-coupled Stern sequence. -/
noncomputable def thueMorseSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (stern n : ℚ)

private def evenDigit : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1,0,0,0,0; 0,0,1,0,0; 0,-2,3,0,0;
     -3/2,-3/2,9/2,-1,1/2; -3,0,6,-4,2]

private def oddDigit : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0,1,0,0,0; 0,0,0,1,0; 0,0,0,0,1; 0,0,-1,1,1; -3,0,1,3,0]

private def stateIndex : Fin 5 → ℕ × ℕ := ![(0,0), (1,1), (2,1), (2,3), (3,5)]

private def state (n : ℕ) (i : Fin 5) : ℚ :=
  stern (2^(stateIndex i).1 * n + (stateIndex i).2)

private def endpoints (n : ℕ) : Fin 3 → ℚ := ![stern n, stern (n+1), 1]

/-- Affine coefficients in the two endpoint values and the constant 1. -/
private def affine (b : Bool) : ℕ → ℕ → Fin 3 → ℚ
  | 0, j => if j = 0 then ![1,0,0] else ![0,1,0]
  | h+1, j =>
    let u := j/2
    if j % 2 = 0 then affine b h u
    else affine b h u + 2 • affine b h (u + (Bool.xor b (thueMorse u)).toNat) + ![0,0,1]

private theorem affine_eq (n h j : ℕ) (hj : j ≤ 2 ^ h) :
    affine (thueMorse n) h j ⬝ᵥ endpoints n = (stern (n * 2^h + j) : ℚ) := by
  induction h generalizing j with
  | zero =>
    have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp [affine, endpoints, dotProduct, Fin.sum_univ_succ]
  | succ h ih =>
    have hbound : j ≤ 2 * 2^h := by simpa [pow_succ, mul_comm] using hj
    obtain ⟨u, rfl | rfl⟩ := j.even_or_odd'
    · rw [affine, ite_eq_left (by omega), show (2*u)/2 = u by omega,
        show n * 2^(h+1) + 2*u = 2*(n * 2^h + u) by rw [pow_succ]; ring,
        stern_even]
      exact ih u (by omega)
    · have hu : u < 2^h := by omega
      let c := (Bool.xor (thueMorse n) (thueMorse u)).toNat
      have hc : c ≤ 1 := by unfold c; cases Bool.xor (thueMorse n) (thueMorse u) <;> decide
      have hp : stern (n * 2^h + u) % 2 = c := by
        rw [stern_parity, D5.S1.Words.ThueMorseDyadic.dyadic_block _ _ _ hu]
      rw [affine, ite_eq_right (by omega), show (2*u+1)/2 = u by omega]
      change (affine (thueMorse n) h u + 2 • affine (thueMorse n) h (u+c) +
        ![0,0,1]) ⬝ᵥ endpoints n = _
      rw [add_dotProduct, add_dotProduct, smul_dotProduct, ih u (by omega),
        ih (u+c) (by omega),
        show n * 2^(h+1) + (2*u+1) = 2*(n * 2^h + u)+1 by rw [pow_succ]; ring,
        stern_odd, hp]
      simp [endpoints, dotProduct, Fin.sum_univ_succ, add_assoc]

private def stateRows (b : Bool) (k d : ℕ) : Matrix (Fin 5) (Fin 3) ℚ :=
  of fun i => affine b ((stateIndex i).1 + k) (2^(stateIndex i).1 * d + (stateIndex i).2)

private theorem stateRows_eq (n k d : ℕ)
    (hb : ∀ i : Fin 5, 2^(stateIndex i).1 * d + (stateIndex i).2 ≤ 2^((stateIndex i).1 + k)) :
    stateRows (thueMorse n) k d *ᵥ endpoints n = state (2^k*n+d) := by
  funext i
  simp only [mulVec, stateRows, of_apply, state]
  rw [affine_eq n _ _ (hb i), pow_add]
  congr 1
  simp only [mul_add]
  ring

private theorem state_zero : state 0 = ![0,1,1,4,10] := by
  decide +kernel

private theorem state_even (n : ℕ) : state (2*n) = evenDigit *ᵥ state n := by
  have hen := stateRows_eq n 1 0 (by decide +kernel)
  have hpar := stateRows_eq n 0 0 (by decide +kernel)
  simp only [pow_one, pow_zero, one_mul, add_zero] at hen hpar
  have ht (b : Bool) : stateRows b 1 0 = evenDigit * stateRows b 0 0 := by
    cases b <;> decide +kernel
  rw [← hen, ← hpar, ht, mulVec_mulVec]

private theorem state_odd (n : ℕ) : state (2*n+1) = oddDigit *ᵥ state n := by
  have hod := stateRows_eq n 1 1 (by decide +kernel)
  have hpar := stateRows_eq n 0 0 (by decide +kernel)
  simp only [pow_one, pow_zero, one_mul, add_zero] at hod hpar
  have ht (b : Bool) : stateRows b 1 1 = oddDigit * stateRows b 0 0 := by
    cases b <;> decide +kernel
  rw [← hod, ← hpar, ht, mulVec_mulVec]

end D5.S1.Recurrence.DingThueMorse
