/- GID: D5/S3/Arith/FiniteFields/QuarticTracePhase
   generality: G
   mirror-B: none(waiver:covered-by-quartic-trace-degree-three-blueprint)
   mirror-E: none(waiver:symbolic-finite-field-theorem)
   anchors: [mathlib/module/Mathlib.Algebra.Group.AddChar, mathlib/module/Mathlib.Algebra.Polynomial.Roots, mathlib/module/Mathlib.FieldTheory.Finite.Trace]
   utility: none
   digest: Character-sum bounds for the two trace polynomials in Fernando–Kousik Question 6.2. -/

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Character-sum bounds for the quartic trace polynomials -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Arith.FiniteFields.QuarticTracePhase

namespace PhasePolynomial

private theorem fourth_add {K : Type*} [CommRing K] [CharP K 2] (x y : K) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow x y 2 2

variable {K A : Type*} [CommRing K] [CharP K 2] [AddCommMonoid A]

/-- The polynomial before moving Frobenius powers across the trace. -/
private def phasePolynomial (lam mu x : K) : K :=
  lam * (x ^ 9 + x ^ 6) + mu * (x ^ 13 + x ^ 10 + x ^ 7)

private def normalizedPhase (lam lamRoot mu muRoot x : K) : K :=
  lam * x ^ 9 + lamRoot * x ^ 3 + mu * x ^ 13 + muRoot * x ^ 5 + mu * x ^ 7

private theorem trace_fourth (τ : K →+ A) (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    (z : K) : τ (z ^ 4) = τ z := by
  calc
    τ (z ^ 4) = τ ((z ^ 2) ^ 2) := by
      apply congrArg (fun w : K => τ w)
      ring
    _ = τ (z ^ 2) := hSquare _
    _ = τ z := hSquare _

private theorem trace_mul_sq (τ : K →+ A) (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {c r : K} (hRoot : r ^ 2 = c) (z : K) : τ (c * z ^ 2) = τ (r * z) := by
  rw [← hRoot, ← mul_pow, hSquare]

private theorem trace_mul_fourth (τ : K →+ A)
    (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {c r : K} (hRoot : r ^ 4 = c) (z : K) : τ (c * z ^ 4) = τ (r * z) := by
  rw [← hRoot, ← mul_pow, trace_fourth τ hSquare]

/-- The phase with zero `mu` has quadratic degrees three and nine and zero affine part. -/
private theorem trace_p_normal_form (τ : K →+ A) (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {lam lamRoot : K} (hLam : lamRoot ^ 2 = lam) (x : K) :
    τ (lam * (x ^ 9 + x ^ 6)) = τ (lamRoot * x ^ 3 + lam * x ^ 9) := by
  have h6 : τ (lam * x ^ 6) = τ (lamRoot * x ^ 3) := by
    rw [show x ^ 6 = (x ^ 3) ^ 2 from pow_mul x 3 2]
    exact trace_mul_sq τ hSquare hLam (x ^ 3)
  simpa only [mul_add, map_add, h6] using
    (add_comm (τ (lam * x ^ 9)) (τ (lamRoot * x ^ 3)))

private theorem trace_phase_normalized (τ : K →+ A)
    (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {lam lamRoot mu muRoot : K} (hLam : lamRoot ^ 2 = lam)
    (hMu : muRoot ^ 2 = mu) (x : K) :
    τ (phasePolynomial lam mu x) = τ (normalizedPhase lam lamRoot mu muRoot x) := by
  have h10 : τ (mu * x ^ 10) = τ (muRoot * x ^ 5) := by
    rw [show x ^ 10 = (x ^ 5) ^ 2 from pow_mul x 5 2]
    exact trace_mul_sq τ hSquare hMu (x ^ 5)
  unfold phasePolynomial normalizedPhase
  rw [map_add, trace_p_normal_form τ hSquare hLam]
  simp only [mul_add, map_add, h10]
  ac_rfl

private theorem add_eighth (x a : K) : (x + a) ^ 8 = x ^ 8 + a ^ 8 := by
  simpa only [← pow_mul] using
    (calc
      ((x + a) ^ 4) ^ 2 = (x ^ 4 + a ^ 4) ^ 2 := by rw [fourth_add]
      _ = (x ^ 4) ^ 2 + (a ^ 4) ^ 2 := CharTwo.add_sq _ _)

private theorem diff_two_bits (x a : K) (n : ℕ)
    (hn : (x + a) ^ n = x ^ n + a ^ n) :
    (x + a) ^ (n + 1) + x ^ (n + 1) = x * a ^ n + a * x ^ n + a ^ (n + 1) := by
  rw [pow_succ (x + a) n, pow_succ x n, pow_succ a n, hn]
  calc
    _ = (x ^ n * x + x ^ n * x) + (x * a ^ n + a * x ^ n + a ^ n * a) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

private theorem diff_three_bits (x a : K) (m n : ℕ)
    (hm : (x + a) ^ m = x ^ m + a ^ m)
    (hn : (x + a) ^ n = x ^ n + a ^ n) :
    (x + a) ^ (m + n + 1) + x ^ (m + n + 1) =
      a * x ^ (m + n) + a ^ m * x ^ (n + 1) + a ^ n * x ^ (m + 1) +
        (a ^ m * a ^ n * x + a * a ^ n * x ^ m + a * a ^ m * x ^ n) +
        a ^ (m + n + 1) := by
  simp only [pow_succ _ (m + n), pow_add _ m n, pow_succ _ n, pow_succ _ m, hm, hn]
  calc
    _ = (x ^ m * x ^ n * x + x ^ m * x ^ n * x) +
        (a * (x ^ m * x ^ n) + a ^ m * (x ^ n * x) + a ^ n * (x ^ m * x) +
          (a ^ m * a ^ n * x + a * a ^ n * x ^ m + a * a ^ m * x ^ n) +
          a ^ m * a ^ n * a) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- The power-of-two terms in the normalized polynomial's derivative. -/
private def derivativeLinearPart (lam lamRoot mu muRoot a : K) : K →+ K where
  toFun x :=
    (lam * a ^ 8 + lamRoot * a ^ 2 + muRoot * a ^ 4 + mu * (a ^ 12 + a ^ 6)) * x +
      (lamRoot * a + mu * a ^ 5) * x ^ 2 +
      (muRoot * a + mu * (a ^ 9 + a ^ 3)) * x ^ 4 +
      (lam * a + mu * a ^ 5) * x ^ 8
  map_zero' := by simp
  map_add' x y := by
    simp only [CharTwo.add_sq, fourth_add, add_eighth]
    ring

private theorem normalized_phase_diff (lam lamRoot mu muRoot a x : K) :
    normalizedPhase lam lamRoot mu muRoot (x + a) +
        normalizedPhase lam lamRoot mu muRoot x =
      normalizedPhase lam lamRoot mu muRoot a +
        derivativeLinearPart lam lamRoot mu muRoot a x +
        (mu * a * x ^ 12 + mu * a * x ^ 6 + mu * a ^ 4 * x ^ 3 +
          mu * (a ^ 8 + a ^ 2) * x ^ 5 + mu * a ^ 4 * x ^ 9) := by
  calc
    _ = lam * ((x + a) ^ 9 + x ^ 9) + lamRoot * ((x + a) ^ 3 + x ^ 3) +
        mu * ((x + a) ^ 13 + x ^ 13) + muRoot * ((x + a) ^ 5 + x ^ 5) +
        mu * ((x + a) ^ 7 + x ^ 7) := by
          unfold normalizedPhase
          ring
    _ = _ := by
      have h9 := diff_two_bits x a 8 (add_eighth x a)
      have h3 := diff_two_bits x a 2 (CharTwo.add_sq x a)
      have h13 := diff_three_bits x a 4 8 (fourth_add x a) (add_eighth x a)
      have h5 := diff_two_bits x a 4 (fourth_add x a)
      have h7 := diff_three_bits x a 2 4 (CharTwo.add_sq x a) (fourth_add x a)
      rw [h9, h3, h13, h5, h7]
      change _ = normalizedPhase lam lamRoot mu muRoot a +
        ((lam * a ^ 8 + lamRoot * a ^ 2 + muRoot * a ^ 4 + mu * (a ^ 12 + a ^ 6)) * x +
          (lamRoot * a + mu * a ^ 5) * x ^ 2 +
          (muRoot * a + mu * (a ^ 9 + a ^ 3)) * x ^ 4 +
          (lam * a + mu * a ^ 5) * x ^ 8) + _
      unfold normalizedPhase
      ring

/-- The trace of the additive derivative has the displayed constant and additive
parts, with quadratic degrees three, five, and nine. The coefficient of degree
nine is exactly `mu * a ^ 4`. -/
private theorem trace_add_diff_normal_form (τ : K →+ A) (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {lam lamRoot mu muRoot a rootTwo rootFour : K}
    (hLam : lamRoot ^ 2 = lam) (hMu : muRoot ^ 2 = mu)
    (hTwo : rootTwo ^ 2 = mu * a) (hFour : rootFour ^ 4 = mu * a) (x : K) :
    τ (phasePolynomial lam mu (x + a) + phasePolynomial lam mu x) =
      τ (phasePolynomial lam mu a) +
        τ (derivativeLinearPart lam lamRoot mu muRoot a x) +
        τ ((rootFour + rootTwo + mu * a ^ 4) * x ^ 3 +
          mu * (a ^ 8 + a ^ 2) * x ^ 5 + (mu * a ^ 4) * x ^ 9) := by
  have h6 : τ (mu * a * x ^ 6) = τ (rootTwo * x ^ 3) := by
    rw [show x ^ 6 = (x ^ 3) ^ 2 from pow_mul x 3 2]
    exact trace_mul_sq τ hSquare hTwo (x ^ 3)
  have h12 : τ (mu * a * x ^ 12) = τ (rootFour * x ^ 3) := by
    rw [show x ^ 12 = (x ^ 3) ^ 4 from pow_mul x 3 4]
    exact trace_mul_fourth τ hSquare hFour (x ^ 3)
  calc
    _ = τ (normalizedPhase lam lamRoot mu muRoot (x + a) +
        normalizedPhase lam lamRoot mu muRoot x) := by
      simp only [map_add, trace_phase_normalized τ hSquare hLam hMu]
    _ = _ := by
      rw [normalized_phase_diff]
      simp only [add_mul, map_add, ← trace_phase_normalized τ hSquare hLam hMu, h12, h6]

end PhasePolynomial

namespace BinaryCharacterSums

variable {K : Type*} [AddCommGroup K]

/-- Reindex each row of the square by translation, then exchange the two sums. -/
private theorem sum_sign_sq_eq_sum_translate [Fintype K] (s : K → ℤ) :
    (∑ x : K, s x) ^ 2 = ∑ a : K, ∑ x : K, s (x + a) * s x := by
  calc
    (∑ x : K, s x) ^ 2 = ∑ x : K, ∑ y : K, s x * s y := by
      rw [pow_two, Fintype.sum_mul_sum]
    _ = ∑ x : K, ∑ y : K, s y * s x := by simp only [mul_comm]
    _ = ∑ x : K, ∑ a : K, s (x + a) * s x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (Fintype.sum_equiv (Equiv.addLeft x)
        (fun a ↦ s (x + a) * s x) (fun y ↦ s y * s x) (fun _ ↦ rfl)).symm
    _ = _ := Finset.sum_comm

/-- The integer sign of a binary phase. -/
private def sign (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

@[simp] private theorem sign_zero : sign 0 = 1 := by simp [sign]

private theorem sign_add (u v : ZMod 2) : sign (u + v) = sign u * sign v := by
  fin_cases u <;> fin_cases v <;> decide

private theorem sign_le_one (u : ZMod 2) : sign u ≤ 1 := by
  unfold sign
  split <;> decide

/-- The square is a sum over binary phase derivatives. -/
private theorem sum_sign_sq_eq_sum_derivative [Fintype K] (q : K → ZMod 2) :
    (∑ x : K, sign (q x)) ^ 2 = ∑ a : K, ∑ x : K, sign (q (x + a) + q x) := by
  simpa only [sign_add] using (sum_sign_sq_eq_sum_translate fun x ↦ sign (q x))

/-- The polar form of a binary phase, including its constant term. -/
private def polar (q : K → ZMod 2) (x a : K) : ZMod 2 :=
  (q (x + a) + q x) + (q a + q 0)

private theorem derivative_eq_polar (q : K → ZMod 2) (x a : K) :
    q (x + a) + q x = (q a + q 0) + polar q x a := by
  unfold polar
  calc
    q (x + a) + q x = (q (x + a) + q x) + ((q a + q 0) + (q a + q 0)) := by
      rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by abel

/-- The directions for which the polar form vanishes identically. -/
private noncomputable def radical [Fintype K] (q : K → ZMod 2) : Finset K := by
  classical
  exact Finset.univ.filter (fun a ↦ ∀ x, polar q x a = 0)

@[simp] private theorem mem_radical [Fintype K] (q : K → ZMod 2) (a : K) :
    a ∈ radical q ↔ ∀ x, polar q x a = 0 := by
  classical
  simp [radical]

/-- Only radical directions contribute when the polar form is additive in its first variable. -/
private theorem sum_sign_sq_eq_sum_radical [Fintype K] (q : K → ZMod 2)
    (hPolar : ∀ x y a : K, polar q (x + y) a = polar q x a + polar q y a) :
    (∑ x : K, sign (q x)) ^ 2 =
      ∑ a ∈ radical q, sign (q a + q 0) * (Fintype.card K : ℤ) := by
  classical
  rw [sum_sign_sq_eq_sum_derivative, radical, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hFactor : (∑ x : K, sign (q (x + a) + q x)) =
      sign (q a + q 0) * ∑ x : K, sign (polar q x a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [derivative_eq_polar, sign_add]
  rw [hFactor]
  by_cases ha : ∀ x, polar q x a = 0
  · simp [ha]
  · obtain ⟨b, hb⟩ := not_forall.mp ha
    let ψ : AddChar K ℤ :=
      { toFun := fun x ↦ sign (polar q x a)
        map_zero_eq_one' := by
          simp [polar, CharTwo.add_self_eq_zero]
        map_add_eq_mul' := fun x y ↦ by rw [hPolar, sign_add] }
    have hψ : ψ ≠ 0 := by
      intro he
      have hvalue : ψ b = (0 : AddChar K ℤ) b := congrArg (fun χ : AddChar K ℤ ↦ χ b) he
      rw [AddChar.zero_apply] at hvalue
      change sign (polar q b a) = 1 at hvalue
      simp [sign, hb] at hvalue
    -- Mathlib's additive-character sum lemma cancels the sum by translation.
    have hzero : (∑ x : K, sign (polar q x a)) = 0 := by
      change (∑ x : K, ψ x) = 0
      exact AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
    rw [hzero, mul_zero, if_neg ha]

/-- The integer square of the phase sum is bounded by the group size times the radical size. -/
private theorem sum_sign_sq_le_card_mul_card_radical [Fintype K] (q : K → ZMod 2)
    (hPolar : ∀ x y a : K, polar q (x + y) a = polar q x a + polar q y a) :
    (∑ x : K, sign (q x)) ^ 2 ≤ (Fintype.card K : ℤ) * ((radical q).card : ℤ) := by
  rw [sum_sign_sq_eq_sum_radical q hPolar]
  calc
    (∑ a ∈ radical q, sign (q a + q 0) * (Fintype.card K : ℤ)) ≤
        ∑ _a ∈ radical q, (Fintype.card K : ℤ) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hCard : 0 ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg' _
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sign_le_one (q a + q 0)) hCard
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end BinaryCharacterSums

namespace QuadraticRadical

open Polynomial

variable {K : Type*} [Field K]

/-- The coefficient of the trace pairing in the polar form. -/
private def polarCoeff (n : ℕ) (c₁ c₂ c₃ a : K) : K :=
  (c₁ * a ^ 2 + (c₁ * a) ^ (2 ^ (n - 1))) +
  (c₂ * a ^ 4 + (c₂ * a) ^ (2 ^ (n - 2))) +
  (c₃ * a ^ 8 + (c₃ * a) ^ (2 ^ (n - 3)))

/-- The polynomial representing the eighth power of the polar coefficient. -/
private noncomputable def radicalPolynomial (c₁ c₂ c₃ : K) : K[X] :=
  monomial 64 (c₃ ^ 8) +
    (monomial 32 (c₂ ^ 8) + monomial 16 (c₁ ^ 8) +
      monomial 4 (c₁ ^ 4) + monomial 2 (c₂ ^ 2) + monomial 1 c₃)

private theorem natDegree_radicalPolynomial {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0) :
    (radicalPolynomial c₁ c₂ c₃).natDegree = 64 := by
  unfold radicalPolynomial
  have hlead := natDegree_monomial_eq 64 (pow_ne_zero 8 hc₃)
  refine (natDegree_add_eq_left_of_natDegree_lt ?_).trans hlead
  rw [hlead]
  apply lt_of_le_of_lt _ (show 32 < 64 by decide)
  repeat' first
    | apply natDegree_add_le_of_degree_le
    | exact (natDegree_monomial_le _).trans (by decide)

variable [CharP K 2]

private theorem add_pow_two_pow (x y : K) (j : ℕ) :
    (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow x y 2 j

private theorem pow_eight_after_pow {n j : ℕ}
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x) (hjn : j ≤ n) (hj : j ≤ 3) (t : K) :
    (t ^ (2 ^ (n - j))) ^ 8 = t ^ (2 ^ (3 - j)) := by
  calc
    (t ^ (2 ^ (n - j))) ^ 8 = t ^ (2 ^ ((n - j) + 3)) := by
      change (t ^ (2 ^ (n - j))) ^ (2 ^ 3) = _
      rw [pow_add, pow_mul]
    _ = t ^ (2 ^ (n + (3 - j))) := by
      rw [show n - j + 3 = n + (3 - j) by omega]
    _ = t ^ (2 ^ (3 - j)) := by
      rw [pow_add, pow_mul, hperiod t]

private theorem eval_radicalPolynomial {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x) (c₁ c₂ c₃ a : K) :
    (radicalPolynomial c₁ c₂ c₃).eval a = (polarCoeff n c₁ c₂ c₃ a) ^ 8 := by
  have hadd (x y : K) : (x + y) ^ 8 = x ^ 8 + y ^ 8 := add_pow_two_pow x y 3
  have h₁ (t : K) : (t ^ (2 ^ (n - 1))) ^ 8 = t ^ 4 :=
    pow_eight_after_pow (j := 1) hperiod (by omega) (by decide) t
  have h₂ (t : K) : (t ^ (2 ^ (n - 2))) ^ 8 = t ^ 2 :=
    pow_eight_after_pow (j := 2) hperiod (by omega) (by decide) t
  have h₃ (t : K) : (t ^ (2 ^ (n - 3))) ^ 8 = t :=
    (pow_eight_after_pow (j := 3) hperiod (by omega) (by decide) t).trans (pow_one t)
  simp only [radicalPolynomial, eval_add, eval_monomial, polarCoeff, hadd, h₁, h₂, h₃]
  simp only [mul_pow, ← pow_mul, pow_one]
  ac_rfl

private theorem isRoot_radicalPolynomial_iff {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x) (c₁ c₂ c₃ a : K) :
    (radicalPolynomial c₁ c₂ c₃).IsRoot a ↔ polarCoeff n c₁ c₂ c₃ a = 0 := by
  change (radicalPolynomial c₁ c₂ c₃).eval a = 0 ↔ _
  rw [eval_radicalPolynomial hn hperiod, pow_eq_zero_iff (by decide : (8 : ℕ) ≠ 0)]

/-- Any finite set on which the polar coefficient vanishes has at most 64 elements. -/
private theorem card_le_of_polarCoeff_eq_zero {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x) {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0)
    (s : Finset K) (hs : ∀ a ∈ s, polarCoeff n c₁ c₂ c₃ a = 0) :
    s.card ≤ 64 := by
  have hdeg := natDegree_radicalPolynomial (c₁ := c₁) (c₂ := c₂) hc₃
  have hne : radicalPolynomial c₁ c₂ c₃ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact (by decide : (0 : ℕ) ≠ 64) hdeg
  have hroots : s.val ⊆ (radicalPolynomial c₁ c₂ c₃).roots := by
    intro a ha
    exact (mem_roots hne).2 ((isRoot_radicalPolynomial_iff hn hperiod c₁ c₂ c₃ a).2 (hs a ha))
  exact (card_le_degree_of_subset_roots hroots).trans_eq hdeg

section Trace

variable {A : Type*} [AddCommMonoid A]

private theorem trace_mul_frobenius_pow {n j : ℕ} (hj : j ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x) (b x : K) :
    τ (b * x ^ (2 ^ j)) = τ (x * b ^ (2 ^ (n - j))) := by
  have hinv (k : ℕ) (t : K) : τ (t ^ (2 ^ k)) = τ t := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ (2 : ℕ) k, pow_mul, hτ, ih]
  calc
    τ (b * x ^ (2 ^ j)) = τ ((b * x ^ (2 ^ j)) ^ (2 ^ (n - j))) :=
      (hinv (n - j) _).symm
    _ = τ (x * b ^ (2 ^ (n - j))) := by
      rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le hj, hperiod x, mul_comm]

private theorem polar_monomial {n j : ℕ} (hj : j ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x) (c x a : K) :
    τ (c * (x + a) ^ (2 ^ j + 1)) + τ (c * x ^ (2 ^ j + 1)) +
        τ (c * a ^ (2 ^ j + 1)) =
      τ (x * (c * a ^ (2 ^ j) + (c * a) ^ (2 ^ (n - j)))) := by
  have hexpand :
      c * (x + a) ^ (2 ^ j + 1) + c * x ^ (2 ^ j + 1) + c * a ^ (2 ^ j + 1) =
        x * (c * a ^ (2 ^ j)) + (c * a) * x ^ (2 ^ j) := by
    simp only [pow_succ _ (2 ^ j), add_pow_two_pow]
    calc
      _ = x * (c * a ^ (2 ^ j)) + (c * a) * x ^ (2 ^ j) +
            (c * (x ^ (2 ^ j) * x) + c * (x ^ (2 ^ j) * x)) +
            (c * (a ^ (2 ^ j) * a) + c * (a ^ (2 ^ j) * a)) := by ring
      _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]
  rw [← map_add, ← map_add, hexpand, map_add,
    trace_mul_frobenius_pow hj hperiod τ hτ (c * a) x, ← map_add, ← mul_add]

/-- The cubic, quintic and ninth-power terms under the trace. -/
private def quadratic (τ : K →+ A) (c₁ c₂ c₃ x : K) : A :=
  τ (c₁ * x ^ 3 + c₂ * x ^ 5 + c₃ * x ^ 9)

private theorem polar_eq_trace_mul {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x) (c₁ c₂ c₃ x a : K) :
    quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x + quadratic τ c₁ c₂ c₃ a =
      τ (x * polarCoeff n c₁ c₂ c₃ a) := by
  have h₁ := polar_monomial (j := 1) (by omega) hperiod τ hτ c₁ x a
  have h₂ := polar_monomial (j := 2) (by omega) hperiod τ hτ c₂ x a
  have h₃ := polar_monomial (j := 3) (by omega) hperiod τ hτ c₃ x a
  simp only [show (2 : ℕ) ^ 1 + 1 = 3 from rfl,
    show (2 : ℕ) ^ 2 + 1 = 5 from rfl, show (2 : ℕ) ^ 3 + 1 = 9 from rfl] at h₁ h₂ h₃
  simp only [show (2 : ℕ) ^ 1 = 2 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl,
    show (2 : ℕ) ^ 3 = 8 from rfl] at h₁ h₂ h₃
  simp only [quadratic, map_add]
  calc
    _ = (τ (c₁ * (x + a) ^ 3) + τ (c₁ * x ^ 3) + τ (c₁ * a ^ 3)) +
        (τ (c₂ * (x + a) ^ 5) + τ (c₂ * x ^ 5) + τ (c₂ * a ^ 5)) +
        (τ (c₃ * (x + a) ^ 9) + τ (c₃ * x ^ 9) + τ (c₃ * a ^ 9)) := by ac_rfl
    _ = _ := by
      rw [h₁, h₂, h₃, ← map_add, ← map_add]
      simp only [polarCoeff, mul_add]

/-- A nonzero trace identifies the polar radical with the kernel of the coefficient. -/
private theorem mem_polar_radical_iff {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x)
    (htrace : ∃ t : K, τ t ≠ 0) (c₁ c₂ c₃ a : K) :
    (∀ x : K, quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
      quadratic τ c₁ c₂ c₃ a = 0) ↔ polarCoeff n c₁ c₂ c₃ a = 0 := by
  simp only [polar_eq_trace_mul hn hperiod τ hτ]
  constructor
  · intro h
    by_contra hne
    obtain ⟨t, ht⟩ := htrace
    apply ht
    simpa only [div_mul_cancel₀ t hne] using h (t / polarCoeff n c₁ c₂ c₃ a)
  · intro ha x
    rw [ha, mul_zero, map_zero]

private theorem card_polar_radical_le {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x)
    (htrace : ∃ t : K, τ t ≠ 0) {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0)
    (s : Finset K)
    (hs : ∀ a ∈ s, ∀ x : K, quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
      quadratic τ c₁ c₂ c₃ a = 0) :
    s.card ≤ 64 :=
  card_le_of_polarCoeff_eq_zero hn hperiod hc₃ s fun a ha =>
    (mem_polar_radical_iff hn hperiod τ hτ htrace c₁ c₂ c₃ a).1 (hs a ha)

end Trace

end QuadraticRadical

namespace QuadraticSumBounds

open BinaryCharacterSums
open QuadraticRadical

section Quadratic

variable {K : Type*} [Field K]

/-- An additive map and a constant give the affine part of the binary phase. -/
private def quadraticPhase (τ ℓ : K →+ ZMod 2) (b : ZMod 2) (c₁ c₂ c₃ x : K) : ZMod 2 :=
  ℓ x + b + quadratic τ c₁ c₂ c₃ x

private theorem polar_quadraticPhase (τ ℓ : K →+ ZMod 2) (b : ZMod 2)
    (c₁ c₂ c₃ x a : K) :
    polar (quadraticPhase τ ℓ b c₁ c₂ c₃) x a =
      quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
        quadratic τ c₁ c₂ c₃ a := by
  have hzero : quadratic τ c₁ c₂ c₃ 0 = 0 := by simp [quadratic]
  calc
    _ = (quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
          quadratic τ c₁ c₂ c₃ a) +
        ((ℓ x + ℓ x) + (ℓ a + ℓ a) + (b + b) + (b + b)) := by
      simp only [polar, quadraticPhase, map_add, map_zero, hzero, zero_add, add_zero]
      abel
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

variable [CharP K 2] [Fintype K]

/-- The quadratic phase has an integer sign sum whose square is at most sixty-four
times the field cardinality. -/
private theorem sum_sign_sq_le_of_quadraticPhase {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ ZMod 2) (hτ : ∀ x : K, τ (x ^ 2) = τ x)
    (htrace : ∃ t : K, τ t ≠ 0) (ℓ : K →+ ZMod 2) (b : ZMod 2)
    {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0) :
    (∑ x : K, sign (quadraticPhase τ ℓ b c₁ c₂ c₃ x)) ^ 2 ≤
      64 * (Fintype.card K : ℤ) := by
  let q := quadraticPhase τ ℓ b c₁ c₂ c₃
  change (∑ x : K, sign (q x)) ^ 2 ≤ 64 * (Fintype.card K : ℤ)
  have hPolarQuadratic (x a : K) :
      polar q x a = quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
        quadratic τ c₁ c₂ c₃ a :=
    polar_quadraticPhase τ ℓ b c₁ c₂ c₃ x a
  have hPolar (x y a : K) : polar q (x + y) a = polar q x a + polar q y a := by
    simp only [hPolarQuadratic, polar_eq_trace_mul hn hperiod τ hτ, add_mul, map_add]
  have hRadical : (radical q).card ≤ 64 := by
    apply card_polar_radical_le hn hperiod τ hτ htrace hc₃
    intro a ha x
    rw [← hPolarQuadratic]
    exact (mem_radical q a).mp ha x
  have hRadicalInt : ((radical q).card : ℤ) ≤ 64 := by exact_mod_cast hRadical
  have hCard : 0 ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg' _
  calc
    _ ≤ (Fintype.card K : ℤ) * ((radical q).card : ℤ) :=
      sum_sign_sq_le_card_mul_card_radical q hPolar
    _ ≤ (Fintype.card K : ℤ) * 64 := mul_le_mul_of_nonneg_left hRadicalInt hCard
    _ = _ := mul_comm _ _

end Quadratic

/-- Differencing bounds a binary phase when every nonzero derivative has the
quadratic sign-sum bound. Here `s` is the positive integer square root of the
group cardinality. -/
private theorem sum_sign_sq_le_of_derivative_bounds {K : Type*} [AddCommGroup K] [Fintype K]
    (q : K → ZMod 2) (s : ℤ) (hs : 1 ≤ s) (hsquare : s ^ 2 = (Fintype.card K : ℤ))
    (hDerivative : ∀ a : K, a ≠ 0 →
      (∑ x : K, sign (q (x + a) + q x)) ^ 2 ≤ 64 * (Fintype.card K : ℤ)) :
    (∑ x : K, sign (q x)) ^ 2 ≤ 9 * (Fintype.card K : ℤ) * s := by
  classical
  let D (a : K) : ℤ := ∑ x : K, sign (q (x + a) + q x)
  have hDzero : D 0 = (Fintype.card K : ℤ) := by
    simp [D, CharTwo.add_self_eq_zero]
  have hDle (a : K) (ha : a ≠ 0) : D a ≤ 8 * s := by
    have hsq : D a ^ 2 ≤ (8 * s) ^ 2 := calc
      D a ^ 2 ≤ 64 * (Fintype.card K : ℤ) := hDerivative a ha
      _ = (8 * s) ^ 2 := by rw [← hsquare]; ring
    by_contra! h
    have hpos : 0 < D a + 8 * s := by omega
    have hprod := mul_pos (sub_pos.mpr h) hpos
    nlinarith only [hsq, hprod]
  have hzero_mem : (0 : K) ∈ Finset.univ := Finset.mem_univ _
  have hcard : 0 ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg' _
  have hcard_erase :
      ((Finset.univ.erase (0 : K)).card : ℤ) = (Fintype.card K : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem hzero_mem, Finset.card_univ,
      Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos (α := K))), Nat.cast_one]
  calc
    (∑ x : K, sign (q x)) ^ 2 = ∑ a : K, D a := sum_sign_sq_eq_sum_derivative q
    _ = D 0 + ∑ a ∈ Finset.univ.erase (0 : K), D a :=
      (Finset.add_sum_erase Finset.univ D hzero_mem).symm
    _ ≤ (Fintype.card K : ℤ) + ∑ _a ∈ Finset.univ.erase (0 : K), 8 * s := by
      rw [hDzero]
      exact add_le_add_right
        (Finset.sum_le_sum fun a ha => hDle a (Finset.mem_erase.mp ha).1) _
    _ = (Fintype.card K : ℤ) + ((Fintype.card K : ℤ) - 1) * (8 * s) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
    _ ≤ (Fintype.card K : ℤ) * s + (Fintype.card K : ℤ) * (8 * s) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by omega) (by omega))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hcard
    _ = _ := by ring

end QuadraticSumBounds

namespace FieldTraces

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The additive trace to the prime field. A characteristic-two field can
supply the algebra structure with `letI := ZMod.algebra K 2`. -/
private noncomputable def τ : K →+ ZMod 2 :=
  (Algebra.trace (ZMod 2) K).toAddMonoidHom

variable [Finite K]

/-- Squaring commutes with the trace and acts trivially on its target. -/
private theorem tau_sq (x : K) : τ (x ^ 2) = τ x := by
  let : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have traceSum (y : K) :
      algebraMap (ZMod 2) K (τ y) =
        ∑ i ∈ Finset.range (Module.finrank (ZMod 2) K), y ^ (2 ^ i) := by
    change algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K y) = _
    simpa only [Nat.card_zmod] using
      FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K y
  apply (algebraMap (ZMod 2) K).injective
  calc
    algebraMap (ZMod 2) K (τ (x ^ 2)) =
        ∑ i ∈ Finset.range (Module.finrank (ZMod 2) K), (x ^ 2) ^ (2 ^ i) :=
      traceSum (x ^ 2)
    _ = frobenius K 2
        (∑ i ∈ Finset.range (Module.finrank (ZMod 2) K), x ^ (2 ^ i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_pow (frobenius K 2) x (2 ^ i)).symm
    _ = algebraMap (ZMod 2) K (τ x) := by
      rw [← traceSum x, frobenius_def, ← map_pow, ZMod.pow_card]

/-- Each nonzero first argument of the trace pairing has a nonzero pairing. -/
private theorem tau_mul_nondegenerate {a : K} (ha : a ≠ 0) :
    ∃ x : K, τ (a * x) ≠ 0 := by
  have h := (traceForm_nondegenerate (ZMod 2) K).1 a
  simp_rw [Algebra.traceForm_apply] at h
  change ∃ x : K, Algebra.trace (ZMod 2) K (a * x) ≠ 0
  by_contra! hzero
  exact ha (h hzero)

section Relative

variable (F : IntermediateField (ZMod 2) K)

private theorem relativeTrace_mul (a : F) (x : K) :
    Algebra.trace F K ((a : K) * x) = a * Algebra.trace F K x := by
  simpa [Algebra.smul_def] using (Algebra.trace F K).map_smul a x

/-- Apply the prime-field trace on the intermediate field after taking the
relative trace. For a four-element field the relative trace is the quartic sum. -/
private theorem tau_mul_eq_quartic (a : F) (x : K) :
    τ ((a : K) * x) = τ (a * Algebra.trace F K x) := by
  change Algebra.trace (ZMod 2) K ((a : K) * x) =
    Algebra.trace (ZMod 2) F (a * Algebra.trace F K x)
  rw [← Algebra.trace_trace (S := F), relativeTrace_mul F]

end Relative

end FieldTraces

namespace PhaseSumBounds

open PhasePolynomial
open QuadraticSumBounds
open QuadraticRadical (quadratic)
open BinaryCharacterSums (sign sign_add sign_zero)
open FieldTraces (τ tau_sq tau_mul_nondegenerate tau_mul_eq_quartic)

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

private local instance : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2

/-- The integer sum of the signs of the prime-field traces of the phase polynomial. -/
private noncomputable def traceSignSum (lam mu : K) : ℤ :=
  ∑ x : K, sign (τ (phasePolynomial lam mu x))

private theorem sum_sign_sq_le_quadratic {e : ℕ} (hcard : Fintype.card K = 4 ^ e)
    (ℓ : K →+ ZMod 2) (b : ZMod 2) {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0) :
    (∑ x : K, sign (quadraticPhase τ ℓ b c₁ c₂ c₃ x)) ^ 2 ≤
      64 * (Fintype.card K : ℤ) := by
  by_cases he : 3 ≤ e
  · have hperiod (x : K) : x ^ (2 ^ (2 * e)) = x := by
      rw [show (2 : ℕ) ^ (2 * e) = 4 ^ e from pow_mul (2 : ℕ) 2 e, ← hcard]
      exact FiniteField.pow_card x
    have htrace : ∃ x : K, τ x ≠ 0 := by
      simpa only [one_mul] using
        (tau_mul_nondegenerate (a := (1 : K)) one_ne_zero)
    exact sum_sign_sq_le_of_quadraticPhase (by omega) hperiod τ tau_sq htrace ℓ b hc₃
  · have hcardBound : Fintype.card K ≤ 64 := by
      rw [hcard]
      have heCases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases heCases with rfl | rfl | rfl <;> decide
    have hcardBoundInt : (Fintype.card K : ℤ) ≤ 64 := by exact_mod_cast hcardBound
    let f (x : K) := sign (quadraticPhase τ ℓ b c₁ c₂ c₃ x)
    have hAbs : |∑ x : K, f x| ≤ (Fintype.card K : ℤ) := by
      calc
        _ ≤ ∑ x : K, |f x| := Finset.abs_sum_le_sum_abs f Finset.univ
        _ = ∑ _x : K, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [f, sign]
          split <;> decide
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hnonneg : 0 ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg' _
    change (∑ x : K, f x) ^ 2 ≤ 64 * (Fintype.card K : ℤ)
    calc
      _ ≤ (Fintype.card K : ℤ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hnonneg])
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hcardBoundInt hnonneg

/-- With zero `mu`, trace invariance under squaring gives a quadratic phase. -/
private theorem traceSignSum_sq_le_of_mu_zero {e : ℕ} (hcard : Fintype.card K = 4 ^ e)
    {lam : K} (hLamNe : lam ≠ 0) :
    traceSignSum lam 0 ^ 2 ≤ 64 * (Fintype.card K : ℤ) := by
  obtain ⟨lamRoot, hLam⟩ := surjective_frobenius K 2 lam
  change lamRoot ^ 2 = lam at hLam
  have hPhase (x : K) :
      τ (phasePolynomial lam 0 x) = quadraticPhase τ (0 : K →+ ZMod 2) 0 lamRoot 0 lam x := by
    simpa only [phasePolynomial, quadraticPhase, quadratic, AddMonoidHom.zero_apply,
      zero_mul, zero_add, add_zero] using
      (trace_p_normal_form (τ : K →+ ZMod 2) tau_sq hLam x)
  unfold traceSignSum
  simp only [hPhase]
  exact sum_sign_sq_le_quadratic hcard 0 0 hLamNe

/-- With nonzero `mu`, each nonzero direction has a quadratic derivative with
nonzero degree-nine coefficient. -/
private theorem traceSignSum_sq_le_of_mu_ne_zero {e : ℕ} (hcard : Fintype.card K = 4 ^ e)
    (lam : K) {mu : K} (hMuNe : mu ≠ 0) :
    traceSignSum lam mu ^ 2 ≤ 9 * (Fintype.card K : ℤ) * 2 ^ e := by
  obtain ⟨lamRoot, hLam⟩ := surjective_frobenius K 2 lam
  obtain ⟨muRoot, hMu⟩ := surjective_frobenius K 2 mu
  change lamRoot ^ 2 = lam at hLam
  change muRoot ^ 2 = mu at hMu
  have hs : 1 ≤ (2 : ℤ) ^ e := by
    have hpos : 0 < (2 : ℤ) ^ e := pow_pos (by decide) _
    omega
  have hsquare : ((2 : ℤ) ^ e) ^ 2 = (Fintype.card K : ℤ) := by
    have hNat : ((2 : ℕ) ^ e) ^ 2 = Fintype.card K := calc
      _ = (2 : ℕ) ^ (e * 2) := by rw [pow_mul]
      _ = (2 : ℕ) ^ (2 * e) := by rw [Nat.mul_comm e 2]
      _ = _ := (pow_mul (2 : ℕ) 2 e).trans hcard.symm
    exact_mod_cast hNat
  unfold traceSignSum
  refine sum_sign_sq_le_of_derivative_bounds
    (fun x : K => τ (phasePolynomial lam mu x)) (2 ^ e) hs hsquare ?_
  intro a ha
  obtain ⟨rootTwo, hTwo⟩ := surjective_frobenius K 2 (mu * a)
  obtain ⟨rootFour, hFour⟩ := (bijective_iterateFrobenius K 2 2).surjective (mu * a)
  change rootTwo ^ 2 = mu * a at hTwo
  change rootFour ^ 4 = mu * a at hFour
  let ℓ := τ.comp (derivativeLinearPart lam lamRoot mu muRoot a)
  have hPhase (x : K) :
      τ (phasePolynomial lam mu (x + a)) + τ (phasePolynomial lam mu x) =
        quadraticPhase τ ℓ (τ (phasePolynomial lam mu a))
          (rootFour + rootTwo + mu * a ^ 4) (mu * (a ^ 8 + a ^ 2)) (mu * a ^ 4) x := by
    rw [← map_add, trace_add_diff_normal_form (τ : K →+ ZMod 2) tau_sq hLam hMu hTwo hFour]
    simp only [quadraticPhase, ℓ, AddMonoidHom.comp_apply, quadratic]
    simp only [add_assoc, add_left_comm, add_comm]
  simp only [hPhase]
  exact sum_sign_sq_le_quadratic hcard ℓ (τ (phasePolynomial lam mu a))
    (mul_ne_zero hMuNe (pow_ne_zero 4 ha))

/-- The prime-field trace character of the intermediate field gives the two
square bounds for the relative trace phases in Question 6.2. -/
theorem exists_character_with_phase_bounds
    (F : IntermediateField (ZMod 2) K) {e : ℕ} (hcard : Fintype.card K = 4 ^ e) :
    let U (x : K) : F := Algebra.trace F K (x ^ 9 + x ^ 6)
    let V (x : K) : F := Algebra.trace F K (x ^ 13 + x ^ 10 + x ^ 7)
    ∃ χ : AddChar F ℤ, χ ≠ 0 ∧
      (∀ lam : F, lam ≠ 0 →
        (∑ x : K, χ (lam * U x + 0 * V x)) ^ 2 ≤ 64 * (Fintype.card K : ℤ)) ∧
      (∀ lam mu : F, mu ≠ 0 →
        (∑ x : K, χ (lam * U x + mu * V x)) ^ 2 ≤
          9 * (Fintype.card K : ℤ) * (2 : ℤ) ^ e) := by
  classical
  let χ : AddChar F ℤ :=
    { toFun := fun a ↦ sign (τ a)
      map_zero_eq_one' := by rw [map_zero, sign_zero]
      map_add_eq_mul' := fun a b ↦ by rw [map_add, sign_add] }
  have hχ : χ ≠ 0 := by
    obtain ⟨a, ha⟩ := tau_mul_nondegenerate (K := F) (a := 1) one_ne_zero
    rw [one_mul] at ha
    intro h
    have hvalue : χ a = (0 : AddChar F ℤ) a :=
      congrArg (fun ψ : AddChar F ℤ ↦ ψ a) h
    rw [AddChar.zero_apply] at hvalue
    change sign (τ a) = 1 at hvalue
    simp [sign, ha] at hvalue
  let U (x : K) : F := Algebra.trace F K (x ^ 9 + x ^ 6)
  let V (x : K) : F := Algebra.trace F K (x ^ 13 + x ^ 10 + x ^ 7)
  have hSum (lam mu : F) :
      (∑ x : K, χ (lam * U x + mu * V x)) =
        ∑ x : K, sign (τ (phasePolynomial (lam : K) (mu : K) x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change sign (τ (lam * U x + mu * V x)) =
      sign (τ (phasePolynomial (lam : K) (mu : K) x))
    simp only [U, V, phasePolynomial, map_add, tau_mul_eq_quartic F]
  have coe_ne_zero {a : F} (ha : a ≠ 0) : (a : K) ≠ 0 := by
    intro h
    apply ha
    apply (algebraMap F K).injective
    simpa only [IntermediateField.algebraMap_apply, IntermediateField.coe_zero] using h
  have hZero (lam : F) (hlam : lam ≠ 0) :
      (∑ x : K, χ (lam * U x + 0 * V x)) ^ 2 ≤ 64 * (Fintype.card K : ℤ) := by
    simpa only [hSum, IntermediateField.coe_zero, traceSignSum] using
      traceSignSum_sq_le_of_mu_zero hcard (lam := (lam : K)) (coe_ne_zero hlam)
  have hNonzero (lam mu : F) (hmu : mu ≠ 0) :
      (∑ x : K, χ (lam * U x + mu * V x)) ^ 2 ≤ 9 * (Fintype.card K : ℤ) * (2 : ℤ) ^ e := by
    simpa only [hSum, traceSignSum] using
      traceSignSum_sq_le_of_mu_ne_zero hcard (lam : K) (mu := (mu : K)) (coe_ne_zero hmu)
  exact ⟨χ, hχ, hZero, hNonzero⟩

end PhaseSumBounds

end D5.S3.Arith.FiniteFields.QuarticTracePhase
