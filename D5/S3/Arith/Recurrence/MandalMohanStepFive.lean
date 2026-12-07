/- GID: D5/S3/Arith/Recurrence/MandalMohanStepFive
   generality: I
   mirror-B: D5/B/S3/Arith/Recurrence/MandalMohanStepFive
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Unbounded odd self-divisors of the step-five Fibonacci sum. -/

import D5.S3.Arith.GoldenApparition
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Reflection
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace D5.S3.Arith.Recurrence.MandalMohanStepFive

open scoped Matrix
open Finset D5.S3.Arith.GoldenApparition

private def Q (m : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod m) := !![1, 1; 1, 0]

private theorem q_pow_succ (m k : ℕ) :
    Q m ^ (k + 1) =
      !![(Nat.fib (k + 2) : ZMod m), Nat.fib (k + 1);
        Nat.fib (k + 1), Nat.fib k] := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    rw [pow_succ (Q m) (k + 1), ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

private theorem q_pow_entry (m k : ℕ) : (Q m ^ k) 0 1 = Nat.fib k := by
  cases k with
  | zero => simp
  | succ k => simp [q_pow_succ]

private theorem q_pow_mod {m t k : ℕ} (h : Q m ^ t = 1) :
    Q m ^ k = Q m ^ (k % t) := by
  conv_lhs => rw [← Nat.mod_add_div k t]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

private theorem q_order_even_index (k : ℕ) (hk : 4 ≤ k) (he : Even k) :
    orderOf (Q (Nat.fib k)) = 2 * k := by
  let m := Nat.fib k
  let q := Q m
  have hzero : (Nat.fib k : ZMod m) = 0 := ZMod.natCast_self m
  have hscalar : q ^ k = Matrix.diagonal (fun _ => (Nat.fib (k - 1) : ZMod m)) := by
    have hi : k - 1 + 1 = k := by omega
    have hj : k - 1 + 2 = k + 1 := by omega
    have h := q_pow_succ m (k - 1)
    rw [hj, hi] at h
    have hadd : (Nat.fib (k + 1) : ZMod m) = Nat.fib (k - 1) := by
      rw [Nat.fib_add_one (by omega), Nat.cast_add, hzero, add_zero]
    rw [show q = Q m from rfl, h, hadd, hzero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hdet : q.det = -1 := by simp [q, Q, Matrix.det_fin_two]
  have hsquare : (Nat.fib (k - 1) : ZMod m) ^ 2 = 1 := by
    have h := congrArg Matrix.det hscalar
    simpa [Matrix.det_pow, hdet, he.neg_one_pow, Matrix.det_diagonal, Fin.prod_univ_two,
      pow_two] using h.symm
  have hreturn : q ^ (2 * k) = 1 := by
    rw [mul_comm, pow_mul, hscalar, Matrix.diagonal_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hsquare]
  have hnot : q ^ k ≠ 1 := by
    intro h
    rw [hscalar] at h
    have hcast : (Nat.fib (k - 1) : ZMod m) = 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M 0 0) h
    have hlt : Nat.fib (k - 1) < m := (Nat.fib_lt_fib (by omega)).2 (by omega)
    have htwo : 2 ≤ Nat.fib (k - 1) :=
      Nat.fib_mono (show 3 ≤ k - 1 by omega)
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one'' (show m ≠ 1 by omega)] at hv
    omega
  have hd : orderOf q ∣ 2 * k := orderOf_dvd_of_pow_eq_one hreturn
  have hf : m ∣ Nat.fib (orderOf q) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← q_pow_entry, ← show q = Q m from rfl, pow_orderOf_eq_one]
    simp
  have hg : Nat.fib (Nat.gcd k (orderOf q)) = Nat.fib k := by
    rw [Nat.fib_gcd, Nat.gcd_eq_left_iff_dvd.mpr hf]
  have hgk : k ∣ orderOf q := by
    apply Nat.gcd_eq_left_iff_dvd.mp
    have hge : 2 ≤ Nat.gcd k (orderOf q) := by
      by_contra! h
      have hle : Nat.fib (Nat.gcd k (orderOf q)) ≤ Nat.fib 1 := Nat.fib_mono (by omega)
      have hb : Nat.fib 3 ≤ Nat.fib k := Nat.fib_mono (by omega)
      rw [hg] at hle
      change 2 ≤ Nat.fib k at hb
      simp at hle
      omega
    have hle := Nat.gcd_le_left (orderOf q) (show 0 < k by omega)
    by_contra hne
    have hlt := (Nat.fib_lt_fib hge).2 (lt_of_le_of_ne hle hne)
    omega
  obtain ⟨j, hj⟩ := hgk
  rw [hj, mul_comm 2 k, Nat.mul_dvd_mul_iff_left (show 0 < k by omega)] at hd
  have : j = 1 ∨ j = 2 := by
    have hjpos : 0 < j := Nat.pos_of_dvd_of_pos hd (by decide)
    have hjle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  rcases this with rfl | rfl
  · exact False.elim (hnot (by simpa [hj] using pow_orderOf_eq_one q))
  · simpa [mul_comm] using hj

private theorem fib_mod_four (p : ℕ) (hp : p % 6 = 5) :
    Nat.fib (2 * p) % 4 = 3 := by
  have hperiod : Q 4 ^ 6 = 1 := by decide
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) => M 0 1)
    (q_pow_mod (k := 2 * p) hperiod)
  rw [show 2 * p % 6 = 4 by omega, q_pow_entry, q_pow_entry] at h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  exact hval.trans (by decide)

private theorem fib_coprime_eleven (p : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3) :
    Nat.Coprime 11 (Nat.fib (2 * p)) := by
  have hperiod : Q 11 ^ 10 = 1 := by decide
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 11) => M 0 1)
    (q_pow_mod (k := 2 * p) hperiod)
  rw [q_pow_entry, q_pow_entry] at h
  have hidx : 2 * p % 10 = 4 ∨ 2 * p % 10 = 6 := by omega
  apply (show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr
  intro hd
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at h
  rcases hidx with hidx | hidx <;> rw [hidx] at h <;> exact (by decide : ¬ _) h

/-- The congruence in the proof of Mandal and Mohan's Theorem 1.27(4)(b).
The prime is in residue class 17 or 23 modulo 30. -/
private theorem four_mul_prime_dvd_fib_add_one {p : ℕ} (hp : p.Prime)
    (hr : p % 30 = 17 ∨ p % 30 = 23) : 4 * p ∣ Nat.fib (2 * p) + 1 := by
  have hmod5 : p % 5 = 2 ∨ p % 5 = 3 := by omega
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hleg : legendreSym 5 (p : ℤ) = -1 := by
    apply (legendreSym.eq_neg_one_iff (p := 5) (a := (p : ℤ))).2
    have hcast : (p : ZMod 5) = (2 : ZMod 5) ∨ (p : ZMod 5) = (3 : ZMod 5) := by
      rcases hmod5 with h | h
      · exact Or.inl ((ZMod.natCast_eq_natCast_iff' p 2 5).mpr h)
      · exact Or.inr ((ZMod.natCast_eq_natCast_iff' p 3 5).mpr h)
    rw [Int.cast_natCast]
    rcases hcast with h | h
    · rw [h]
      decide
    · rw [h]
      decide
  have hnot : ¬ p ∣ 5 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega
  obtain ⟨hnext, hcurr⟩ := fibonacci_apparition_entry_point hp hnot
  rw [hleg, Int.cast_neg, Int.cast_one, Int.fib_natCast, Int.cast_natCast] at hcurr
  rw [hleg, sub_neg_eq_add, ← Int.natCast_succ, Int.fib_natCast, Int.cast_natCast] at hnext
  have hprev : (Nat.fib (p - 1) : ZMod p) = 1 := by
    rw [Nat.fib_add_one hp.ne_zero, Nat.cast_add, hcurr, ← eq_add_neg_iff_add_eq] at hnext
    simpa using hnext
  have hpdiv : p ∣ Nat.fib (2 * p) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have heq := Nat.fib_add (p - 1) p
    rw [show p - 1 + p + 1 = 2 * p by have := hp.two_le; omega] at heq
    rw [Nat.cast_add, heq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.sub_add_cancel hp.one_le, hprev, hnext, hcurr]
    simp
  have h4div : 4 ∣ Nat.fib (2 * p) + 1 := by
    have h := fib_mod_four p (by omega)
    omega
  have hcop : p.Coprime 4 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 4) h
    omega)
  exact hcop.symm.mul_dvd_of_dvd_of_dvd h4div hpdiv

private theorem step_five_sum_of_period {n : ℕ} (hc : Nat.Coprime 11 n)
    (hperiod : Q n ^ (n + 1) = 1) :
    n ∣ ∑ i ∈ range n, Nat.fib (5 * (i + 1)) := by
  let A := Q n ^ 5
  have hp : A ^ (n + 1) = 1 := by
    rw [show A = Q n ^ 5 from rfl, ← pow_mul, mul_comm, pow_mul, hperiod, one_pow]
  have hdet : (A - 1).det = (-11 : ZMod n) := by
    norm_num [A, show (5 : ℕ) = 4 + 1 by decide, q_pow_succ, Matrix.det_fin_two,
      Matrix.sub_apply, show Nat.fib 4 = 3 by decide, show Nat.fib 5 = 5 by decide,
      show Nat.fib 6 = 8 by decide]
  have hu : IsUnit (A - 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact ((ZMod.isUnit_iff_coprime 11 n).2 hc).neg
  have hsum : (∑ i ∈ range (n + 1), A ^ i) = 0 := by
    apply hu.mul_left_cancel
    rw [mul_zero, mul_geom_sum, hp, sub_self]
  rw [Finset.sum_range_succ'] at hsum
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod n) => M 0 1) hsum
  simpa [A, Matrix.sum_apply, Matrix.add_apply, ← pow_mul, q_pow_entry, Nat.cast_sum] using hentry

/-- Each prime in either progression gives an odd divisor equal to the length of the sum. -/
theorem prime_family {p : ℕ} (hp : p.Prime) (hr : p % 30 = 17 ∨ p % 30 = 23) :
    Odd (Nat.fib (2 * p)) ∧
      Nat.fib (2 * p) ∣ ∑ i ∈ range (Nat.fib (2 * p)), Nat.fib (5 * (i + 1)) := by
  have horder := q_order_even_index (2 * p) (by have := hp.two_le; omega) (even_two_mul p)
  have hreturn : Q (Nat.fib (2 * p)) ^ (Nat.fib (2 * p) + 1) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [horder, ← mul_assoc]
    exact four_mul_prime_dvd_fib_add_one hp hr
  have h4 := fib_mod_four p (by omega)
  exact ⟨Nat.odd_iff.mpr (by omega), step_five_sum_of_period
    (fib_coprime_eleven p (by omega)) hreturn⟩

/-- Remark 1.6 at offset zero and step five, in its unbounded form. -/
theorem result (B : ℕ) :
    ∃ n : ℕ, max B 1 < n ∧ Odd n ∧
      n ∣ ∑ i ∈ range n, Nat.fib (5 * (i + 1)) := by
  obtain ⟨p, hbig, hp, hres⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 1 + 1)
      (q := 30) (a := 17) (by decide) (by decide)
  have hr : p % 30 = 17 := hres
  refine ⟨Nat.fib (2 * p), ?_, prime_family hp (Or.inl hr)⟩
  have hle := Nat.le_fib_add_one (2 * p)
  omega

#print axioms prime_family
#print axioms result

end D5.S3.Arith.Recurrence.MandalMohanStepFive
