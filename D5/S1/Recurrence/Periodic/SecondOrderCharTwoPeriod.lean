/- GID: D5/S1/Recurrence/Periodic/SecondOrderCharTwoPeriod
   generality: G
   mirror-B: D5/B/S1/Recurrence/Periodic/SecondOrderCharTwoPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite order and period bounds for second-order recurrences over rings of characteristic two. -/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod

open Matrix

section Units

variable {S : Type*} [Ring S]

/-- The equation `u ^ q + u⁻¹ ^ q = u + u⁻¹`, with `q = r + 1`, factors. -/
private theorem factor_eq_zero (u : Sˣ) (r : ℕ)
    (h : (u : S) ^ (r + 1) + (↑u⁻¹ : S) ^ (r + 1) = u + ↑u⁻¹) :
    ((u : S) ^ r - 1) * ((u : S) ^ (r + 2) - 1) = 0 := by
  have hinv : (u : S) ^ (r + 1) * (↑u⁻¹ : S) ^ (r + 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      mul_inv_cancel, Units.val_one]
  have hlast : (u : S) ^ (r + 1) * (↑u⁻¹ : S) = (u : S) ^ r := by
    rw [pow_succ, mul_assoc, Units.mul_inv, mul_one]
  have key := congrArg (fun z => (u : S) ^ (r + 1) * z) h
  simp only [mul_add, hinv, hlast, ← pow_add, ← pow_succ] at key
  rw [sub_mul, mul_sub, ← pow_add, show r + (r + 2) = r + 1 + (r + 1) by omega, one_mul, mul_one,
    sub_sub_sub_eq, key]
  abel

/-- The two factors annihilate `u ^ (r * (r + 2)) - 1` from the left. -/
private theorem annihilate (u : Sˣ) (r : ℕ)
    (h : ((u : S) ^ r - 1) * ((u : S) ^ (r + 2) - 1) = 0) :
    ((u : S) ^ (r * (r + 2)) - 1) * ((u : S) ^ r - 1) = 0 ∧
      ((u : S) ^ (r * (r + 2)) - 1) * ((u : S) ^ (r + 2) - 1) = 0 := by
  have hcomm : Commute ((u : S) ^ r - 1) ((u : S) ^ (r + 2) - 1) :=
    ((Commute.pow_pow_self (u : S) r (r + 2)).sub_right (.one_right _)).sub_left (.one_left _)
  constructor
  · rw [Nat.mul_comm, pow_mul, ← geom_sum_mul, mul_assoc, ← hcomm.eq, h, mul_zero]
  · rw [pow_mul, ← geom_sum_mul, mul_assoc, h, mul_zero]

private theorem pow_eq_one_of_factor [CharP S 2] (u : Sˣ) (r : ℕ)
    (h : ((u : S) ^ r - 1) * ((u : S) ^ (r + 2) - 1) = 0) :
    (u : S) ^ (2 * (r * (r + 2))) = 1 := by
  have hsq : ((u : S) ^ (r * (r + 2)) - 1) ^ 2 = 0 := by
    have hfactor : (u : S) ^ (r * (r + 2)) - 1 =
        ((u : S) ^ r - 1) * ∑ i ∈ Finset.range (r + 2), ((u : S) ^ r) ^ i := by
      rw [mul_geom_sum, ← pow_mul]
    rw [pow_two]
    nth_rewrite 2 [hfactor]
    rw [← mul_assoc, (annihilate u r h).1, zero_mul]
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul, sub_eq_zero] at hsq
  rw [Nat.mul_comm, hsq]

/-- When `u + u⁻¹` is a unit, `u ^ 2 - 1` is one too, and it annihilates the defect. -/
private theorem pow_eq_one_of_factor_of_isUnit [CharP S 2] (u : Sˣ) (r : ℕ)
    (hu : IsUnit ((u : S) + ↑u⁻¹))
    (h : ((u : S) ^ r - 1) * ((u : S) ^ (r + 2) - 1) = 0) :
    (u : S) ^ (r * (r + 2)) = 1 := by
  obtain ⟨h₁, h₂⟩ := annihilate u r h
  have hsq : ((u : S) + ↑u⁻¹) * u = (u : S) ^ 2 - 1 := by
    rw [add_mul, Units.inv_mul, ← pow_two, CharTwo.sub_eq_add]
  have hunit : IsUnit ((u : S) ^ 2 - 1) := hsq ▸ hu.mul u.isUnit
  have hzero : ((u : S) ^ (r * (r + 2)) - 1) * ((u : S) ^ 2 - 1) = 0 := by
    have hsplit : (u : S) ^ 2 - 1 =
        ((u : S) ^ (r + 2) - 1) - ((u : S) ^ r - 1) * (u : S) ^ 2 := by
      rw [sub_mul, ← pow_add, one_mul]
      abel
    rw [hsplit, mul_sub, h₂, ← mul_assoc, h₁, zero_mul, sub_zero]
  exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hzero)

end Units

variable {R : Type*} [Ring R] [CharP R 2]

/-- The transition matrix as a unit; the inverse swaps the roles of the two layers. -/
private def transition (A : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, 1; 1, A]
  inv := !![A, 1; 1, 0]
  val_inv := by
    simp [Matrix.one_fin_two, CharTwo.add_self_eq_zero]
  inv_val := by
    simp [Matrix.one_fin_two, CharTwo.add_self_eq_zero]

/-- The coefficient, as a scalar matrix, is the sum of the transition and its inverse, and the
Frobenius map transports this identity to all `2 ^ j`-th powers. -/
private theorem scalar_pow_two_pow (A : R) (j : ℕ) :
    Matrix.scalar (Fin 2) (A ^ 2 ^ j) =
      (transition A : Matrix (Fin 2) (Fin 2) R) ^ 2 ^ j + (↑(transition A)⁻¹) ^ 2 ^ j := by
  have hsum : Matrix.scalar (Fin 2) A =
      (transition A : Matrix (Fin 2) (Fin 2) R) + ↑(transition A)⁻¹ := by
    change _ = !![0, 1; 1, A] + !![A, 1; 1, 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CharTwo.add_self_eq_zero]
  rw [map_pow, hsum, add_pow_char_pow_of_commute]
  exact ((Commute.refl (transition A)).inv_right).units_val

private theorem factor_of_periodic (A : R) (s k : ℕ) (h : A ^ 2 ^ (s + k) = A ^ 2 ^ s) :
    (((transition A ^ 2 ^ s : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R)
        ^ (2 ^ k - 1) - 1) *
      (((transition A ^ 2 ^ s : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R)
        ^ (2 ^ k - 1 + 2) - 1) = 0 := by
  apply factor_eq_zero
  have hs := congrArg (Matrix.scalar (Fin 2)) h
  rw [scalar_pow_two_pow, scalar_pow_two_pow] at hs
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, ← pow_add]
  exact hs

private theorem four_pow_sub_one (k : ℕ) :
    4 ^ k - 1 = (2 ^ k - 1) * (2 ^ k - 1 + 2) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.one_le_two_pow (n := k))
  rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, hr, Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

/-- If the iterated squares of `A` close up after `k` steps from the `s`-th one on, then the
recurrence `x (t + 1) = x (t - 1) + A x t` returns after `2 ^ (s + 1) * (4 ^ k - 1)` steps. -/
theorem transition_pow_eq_one (A : R) (s k : ℕ) (h : A ^ 2 ^ (s + k) = A ^ 2 ^ s) :
    (!![0, 1; 1, A] : Matrix (Fin 2) (Fin 2) R) ^ (2 ^ (s + 1) * (4 ^ k - 1)) = 1 := by
  have key := pow_eq_one_of_factor _ _ (factor_of_periodic A s k h)
  rwa [Units.val_pow_eq_pow_val, ← pow_mul, ← mul_assoc, ← pow_succ, ← four_pow_sub_one] at key

/-- For an invertible coefficient the factor two in the period bound is not needed. -/
theorem transition_pow_eq_one_of_isUnit (A : R) (hA : IsUnit A) (s k : ℕ)
    (h : A ^ 2 ^ (s + k) = A ^ 2 ^ s) :
    (!![0, 1; 1, A] : Matrix (Fin 2) (Fin 2) R) ^ (2 ^ s * (4 ^ k - 1)) = 1 := by
  have hunit : IsUnit (((transition A ^ 2 ^ s : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) + ↑(transition A ^ 2 ^ s)⁻¹) := by
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← scalar_pow_two_pow]
    exact (hA.pow _).map _
  have key := pow_eq_one_of_factor_of_isUnit _ _ hunit (factor_of_periodic A s k h)
  rwa [Units.val_pow_eq_pow_val, ← pow_mul, ← four_pow_sub_one] at key

/-- The recurrence is periodic exactly when the sequence `A, A ^ 2, A ^ 4, A ^ 8, …` is
eventually periodic. -/
theorem exists_transition_pow_eq_one_iff (A : R) :
    (∃ n : ℕ, 0 < n ∧ (!![0, 1; 1, A] : Matrix (Fin 2) (Fin 2) R) ^ n = 1) ↔
      ∃ s k : ℕ, 1 ≤ k ∧ A ^ 2 ^ (s + k) = A ^ 2 ^ s := by
  constructor
  · rintro ⟨n, hn, hpow⟩
    obtain ⟨s, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hu : transition A ^ (2 ^ s * b) = 1 := Units.ext hpow
    have hcop : Nat.Coprime 2 b := Nat.coprime_two_left.mpr hb
    have hdvd : b ∣ 2 ^ b.totient - 1 :=
      (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp (Nat.ModEq.pow_totient hcop).symm
    refine ⟨s, b.totient, Nat.totient_pos.mpr hb.pos, ?_⟩
    have hreturn : transition A ^ 2 ^ (s + b.totient) = transition A ^ 2 ^ s := by
      obtain ⟨c, hc⟩ := hdvd
      have hexp : 2 ^ (s + b.totient) = 2 ^ s * b * c + 2 ^ s := by
        rw [pow_add, mul_assoc, ← hc, ← Nat.mul_succ, Nat.succ_eq_add_one,
          Nat.sub_add_cancel Nat.one_le_two_pow]
      rw [hexp, pow_add, pow_mul, hu, one_pow, one_mul]
    apply Matrix.scalar_inj (n := Fin 2) |>.mp
    rw [scalar_pow_two_pow, scalar_pow_two_pow]
    simp only [← Units.val_pow_eq_pow_val, inv_pow, hreturn]
  · rintro ⟨s, k, hk, h⟩
    refine ⟨2 ^ (s + 1) * (4 ^ k - 1), ?_, transition_pow_eq_one A s k h⟩
    exact Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega)))

end D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod
