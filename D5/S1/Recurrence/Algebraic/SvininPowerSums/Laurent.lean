/- GID: D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent
   generality: G
   mirror-B: D5/B/S1/Recurrence/Algebraic/SvininPowerSums/Laurent
   mirror-E: none(waiver:symbolic-marked-subset-identity)
   anchors: []
   utility: none
   digest: The marked-subset Laurent sum has the same antisymmetric part as the weighted ordered powers. -/

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! The finite Laurent coefficient identity underlying Svinin’s odd-power identity.
In the tuple interface, `m` is the tuple length minus one. -/

set_option autoImplicit false

open scoped BigOperators
open Finset (range antidiagonal)
open Polynomial (C X)
open LaurentPolynomial (T invert)

namespace D5.S1.Recurrence.Algebraic.SvininPowerSums

noncomputable section

abbrev Laurent := LaurentPolynomial ℤ

/-- The polynomial for one unshifted entry, with exponents from 1 through `n`. -/
def Q (n : ℕ) : Laurent := ∑ i ∈ range n, T ((i : ℤ) + 1)

/-- The polynomial for one entry after exponent negation. -/
def R (n : ℕ) : Laurent := invert (Q n)

/-- The weighted sum of ordered-tuple powers of lengths 1 through `m + 1`. -/
def H (N m : ℕ) (w : Laurent) : Laurent :=
  ∑ q ∈ range (m + 1), (N.choose q : Laurent) * w ^ (m + 1 - q)

/-- Marked-subset Laurent sum. The mark is `b + 1` in `{1, …, L}`.
The antidiagonal pair counts the other selected elements below and above the mark. -/
def marked (n L m : ℕ) : Laurent :=
  ∑ b ∈ range L, ∑ p ∈ antidiagonal m,
    (b.choose p.1 : Laurent) * ((L - 1 - b).choose p.2 : Laurent) *
      T ((b : ℤ) + 1 - ((n : ℤ) + 1) * p.1)

/-- Range form of the marked sum. A mark `b + 1` and rank `a` have
`b` available positions below and `L - 1 - b` above. -/
theorem marked_eq_sum_range (n L m : ℕ) :
    marked n L m = ∑ b ∈ range L, ∑ a ∈ range (m + 1),
      (b.choose a : Laurent) * ((L - 1 - b).choose (m - a) : Laurent) *
        T ((b : ℤ) + 1 - ((n : ℤ) + 1) * a) := by
  unfold marked
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _

private abbrev Aux := Polynomial Laurent

private def binomial (v : Laurent) : Aux := 1 + C v * X

private lemma coeff_binomial (v : Laurent) (l q : ℕ) :
    ((binomial v) ^ l).coeff q = (l.choose q : Laurent) * v ^ q := by
  rw [binomial, add_comm, add_pow]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single q]
  · simp [mul_comm]
  · intro i _ hi
    simp [hi.symm]
  · intro hq
    simp only [Finset.mem_range, not_lt] at hq
    simp [Nat.choose_eq_zero_of_lt (show l < q by omega)]

private def geom (a b : Aux) (l : ℕ) : Aux :=
  ∑ i ∈ range l, a ^ i * b ^ (l - 1 - i)

private abbrev z : Laurent := T 1

private def step (n : ℕ) : Laurent := T (-((n : ℤ) + 1))

private def A (n : ℕ) : Aux := C z * binomial (step n)
private def B : Aux := binomial 1

private lemma marked_coeff (n L m : ℕ) :
    marked n L m = (C z * geom (A n) B L).coeff m := by
  simp only [geom, Finset.mul_sum, Polynomial.finsetSum_coeff, A, B, mul_pow,
    ← map_pow, ← map_mul, ← mul_assoc]
  unfold marked
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_binomial, coeff_binomial, one_pow, mul_one]
  simp only [z, step, LaurentPolynomial.T_pow, mul_one]
  have he : (b : ℤ) + 1 - ((n : ℤ) + 1) * p.1 =
      (1 + (b : ℤ)) + (p.1 : ℤ) * (-((n : ℤ) + 1)) := by ring
  rw [he, LaurentPolynomial.T_add, LaurentPolynomial.T_add 1 (b : ℤ)]
  ring

private lemma R_sum (n : ℕ) : R n = ∑ i ∈ range n, T (-((i : ℤ) + 1)) := by
  simp [R, Q, map_sum]

private lemma sub_one_mul_R (n : ℕ) : (z - 1) * R n = 1 - T (-(n : ℤ)) := by
  induction n with
  | zero => simp [R_sum]
  | succ n ih =>
    rw [R_sum, Finset.sum_range_succ, ← R_sum, mul_add, ih, sub_mul, one_mul,
      ← LaurentPolynomial.T_add]
    have he : 1 + -((n : ℤ) + 1) = -(n : ℤ) := by ring
    rw [he, Nat.cast_succ]
    ring

private lemma shift_R (n : ℕ) : T ((n : ℤ) + 1) * R n = Q n := by
  rw [R_sum, Finset.mul_sum, Q, ← Finset.sum_range_reflect (fun i : ℕ => T ((i : ℤ) + 1))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← LaurentPolynomial.T_add]
  have hi' := Finset.mem_range.mp hi
  congr 1
  omega

private lemma shift_one_add_R (n : ℕ) : T (n : ℤ) * (1 + R n) = 1 + Q n := by
  have hR : 1 + R n = ∑ i ∈ range (n + 1), T (-(i : ℤ)) := by
    rw [Finset.sum_range_succ', R_sum, add_comm]
    simp
  have hQ : 1 + Q n = ∑ i ∈ range (n + 1), T (i : ℤ) := by
    rw [Finset.sum_range_succ', Q, add_comm]
    simp
  rw [hR, hQ, Finset.mul_sum, ← Finset.sum_range_reflect (fun i : ℕ => T (i : ℤ))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← LaurentPolynomial.T_add]
  have hi' := Finset.mem_range.mp hi
  congr 1
  omega

private lemma z_mul_step (n : ℕ) : z * step n = T (-(n : ℤ)) := by
  rw [step, ← LaurentPolynomial.T_add]
  congr 1
  ring

private lemma A_sub_B (n : ℕ) :
    A n - B = C (z - 1) * (1 - C (R n) * X) := by
  have h₁ : C z - (1 : Aux) = C (z - 1) := by simp
  have h₂ : C (z - 1) * C (R n) = 1 - C (z * step n) := by
    rw [← map_mul, sub_one_mul_R, z_mul_step, map_sub, map_one]
  calc
    A n - B = (C z - 1) + (C (z * step n) - 1) * X := by
      rw [A, B, binomial, binomial, map_one, map_mul]
      ring
    _ = _ := by
      rw [h₁, mul_sub, mul_one, ← mul_assoc, h₂]
      ring

private lemma z_mul_one_sub_step (n : ℕ) :
    z * (1 - step n) = (z - 1) * (1 + R n) := by
  rw [mul_sub, mul_add, mul_one, mul_one, z_mul_step, sub_one_mul_R]
  ring

/-- A finite coefficient of the product with the truncated geometric series in `u`. -/
private def weightedCoeff (r : Laurent) (m : ℕ) (p : Aux) : Laurent :=
  ∑ q ∈ range (m + 1), p.coeff q * r ^ (m - q)

private lemma weightedCoeff_succ (r : Laurent) (m : ℕ) (p : Aux) :
    weightedCoeff r (m + 1) p = weightedCoeff r m p * r + p.coeff (m + 1) := by
  rw [weightedCoeff, Finset.sum_range_succ, weightedCoeff, Finset.sum_mul]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_range.mp hq
  rw [show m + 1 - q = m - q + 1 by omega, pow_succ, mul_assoc]

private lemma weightedCoeff_cancel (r : Laurent) (m : ℕ) (p : Aux) :
    weightedCoeff r m ((1 - C r * X) * p) = p.coeff m := by
  induction m with
  | zero =>
    simp [weightedCoeff, sub_mul, mul_assoc, Polynomial.coeff_C_mul]
  | succ m ih =>
    rw [weightedCoeff_succ, ih, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    ring

private lemma weightedCoeff_sub (r : Laurent) (m : ℕ) (p q : Aux) :
    weightedCoeff r m (p - q) = weightedCoeff r m p - weightedCoeff r m q := by
  simp only [weightedCoeff, Polynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]

private lemma weightedCoeff_C_mul (r c : Laurent) (m : ℕ) (p : Aux) :
    weightedCoeff r m (C c * p) = c * weightedCoeff r m p := by
  simp only [weightedCoeff, Polynomial.coeff_C_mul, mul_assoc, Finset.mul_sum]

private lemma chooseSum_step (l m : ℕ) (w : Laurent) :
    (1 + w) * (∑ q ∈ range (m + 1), (l.choose q : Laurent) * w ^ (m - q)) =
      (l.choose m : Laurent) + H (l + 1) m w := by
  unfold H
  have endTerm := Finset.sum_range_succ
    (fun q => (l.choose q : Laurent) * w ^ (m - q)) m
  have firstTerm := Finset.sum_range_succ'
    (fun q => (l.choose q : Laurent) * w ^ (m - q)) m
  have pascalFirst := Finset.sum_range_succ'
    (fun q => ((l + 1).choose q : Laurent) * w ^ (m + 1 - q)) m
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_zero, one_mul] at endTerm firstTerm pascalFirst
  have combine :
      (∑ q ∈ range m, (l.choose q : Laurent) * w ^ (m - q)) +
        (∑ q ∈ range m, w * ((l.choose (q + 1) : Laurent) * w ^ (m - (q + 1)))) =
      ∑ q ∈ range m, ((l + 1).choose (q + 1) : Laurent) * w ^ (m + 1 - (q + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    rw [Nat.choose_succ_succ', Nat.cast_add,
      show m + 1 - (q + 1) = m - q by omega,
      show m - q = (m - (q + 1)) + 1 by omega, pow_succ]
    ring
  calc
    _ = (∑ q ∈ range m, (l.choose q : Laurent) * w ^ (m - q)) + (l.choose m : Laurent) +
        (∑ q ∈ range m, w * ((l.choose (q + 1) : Laurent) * w ^ (m - (q + 1)))) +
        w ^ (m + 1) := by
      rw [add_mul, one_mul]
      conv_lhs => lhs; rw [endTerm]
      rw [firstTerm, mul_add, Finset.mul_sum, pow_succ]
      ring
    _ = _ := by rw [pascalFirst, ← combine]; ring

private lemma weightedCoeff_A (n m : ℕ) :
    weightedCoeff (R n) m (A n ^ ((m + 1) * n + m)) =
      T (n : ℤ) *
        (∑ q ∈ range (m + 1), (((m + 1) * n + m).choose q : Laurent) * Q n ^ (m - q)) := by
  simp only [weightedCoeff, A, mul_pow, ← map_pow, Polynomial.coeff_C_mul,
    coeff_binomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_range.mp hq
  rw [← shift_R n, mul_pow]
  dsimp [z, step]
  simp only [LaurentPolynomial.T_pow, mul_one]
  have he :
      (((m + 1) * n + m : ℕ) : ℤ) + (q : ℤ) * (-((n : ℤ) + 1)) =
        (n : ℤ) + ((m - q : ℕ) : ℤ) * ((n : ℤ) + 1) := by
    push_cast [show q ≤ m by omega]
    ring
  calc
    _ = (((m + 1) * n + m).choose q : Laurent) *
        (T ((((m + 1) * n + m : ℕ) : ℤ) + (q : ℤ) * (-((n : ℤ) + 1))) *
          R n ^ (m - q)) := by rw [LaurentPolynomial.T_add]; ring
    _ = _ := by rw [he, LaurentPolynomial.T_add]; ring

private lemma weightedCoeff_B (n l m : ℕ) :
    weightedCoeff (R n) m (B ^ l) =
      ∑ q ∈ range (m + 1), (l.choose q : Laurent) * R n ^ (m - q) := by
  simp [weightedCoeff, B, coeff_binomial]

private lemma polynomial_telescope (n L : ℕ) :
    (1 - C (R n) * X) * (C (z * (1 - step n)) * geom (A n) B L) =
      C (1 + R n) * (A n ^ L - B ^ L) := by
  have hz : z - 1 ≠ 0 := by
    intro h
    have h' := congrArg (fun f : Laurent => f.coeff 1) (sub_eq_zero.mp h)
    have hone : (1 : Laurent).coeff 1 = 0 := by
      change (T 0 : Laurent).coeff 1 = 0
      rw [LaurentPolynomial.T_apply]
      decide
    rw [hone, z, LaurentPolynomial.T_apply, ite_eq_left rfl] at h'
    exact one_ne_zero h'
  have hC : C (z - 1) ≠ (0 : Aux) := by
    exact fun h => hz (Polynomial.C_injective (h.trans (map_zero C).symm))
  apply mul_left_cancel₀ hC
  rw [z_mul_one_sub_step, map_mul]
  calc
    _ = C (z - 1) * C (1 + R n) *
        ((C (z - 1) * (1 - C (R n) * X)) * geom (A n) B L) := by ring
    _ = _ := by
      rw [← A_sub_B, geom, (Commute.all (A n) B).mul_geom_sum₂ L]
      exact mul_assoc _ _ _

/-- Finite coefficient extraction for the marked-subset sum at `L = (m+1)(n+1)-1`. -/
private theorem marked_telescope (n m : ℕ) :
    (1 - T (-((n : ℤ) + 1))) * marked n ((m + 1) * n + m) m =
      H (((m + 1) * n + m) + 1) m (Q n) - H (((m + 1) * n + m) + 1) m (R n) := by
  change (1 - step n) * _ = _
  have h := congrArg (weightedCoeff (R n) m) (polynomial_telescope n ((m + 1) * n + m))
  rw [weightedCoeff_cancel, Polynomial.coeff_C_mul, weightedCoeff_C_mul, weightedCoeff_sub,
    weightedCoeff_A, weightedCoeff_B] at h
  rw [marked_coeff, Polynomial.coeff_C_mul, ← mul_assoc, mul_comm (1 - step n) z, h,
    mul_sub, ← mul_assoc, mul_comm (1 + R n) (T (n : ℤ)), shift_one_add_R,
    chooseSum_step, chooseSum_step, add_sub_add_left_eq_sub]

/-- Reflection sends the mark `b + 1` to `L - b` and interchanges the antidiagonal counts.
For `L = (m+1)(n+1)-1`, the two associated exponents sum to `n+1`. -/
private theorem invert_marked (n m : ℕ) :
    invert (marked n ((m + 1) * n + m) m) =
      T (-((n : ℤ) + 1)) * marked n ((m + 1) * n + m) m := by
  let L := (m + 1) * n + m
  change invert (marked n L m) = step n * marked n L m
  simp only [marked, map_sum, map_mul, map_natCast, LaurentPolynomial.invert_T, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun b => ∑ p ∈ antidiagonal m,
    step n * ((b.choose p.1 : Laurent) * ((L - 1 - b).choose p.2 : Laurent) *
      T ((b : ℤ) + 1 - ((n : ℤ) + 1) * p.1)))]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p => step n *
    ((((L - 1 - b).choose p.1 : Laurent) * ((L - 1 - (L - 1 - b)).choose p.2 : Laurent)) *
      T (((L - 1 - b : ℕ) : ℤ) + 1 - ((n : ℤ) + 1) * p.1)))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hb' := Finset.mem_range.mp hb
  have hp' := Finset.mem_antidiagonal.mp hp
  have hbb : L - 1 - (L - 1 - b) = b := by omega
  have hL : (L : ℤ) = ((n : ℤ) + 1) * ((m : ℤ) + 1) - 1 := by
    dsimp [L]
    ring
  simp only [Prod.swap, hbb]
  have he : -(((b : ℤ) + 1) - ((n : ℤ) + 1) * (p.1 : ℤ)) =
      -((n : ℤ) + 1) + (((L - 1 - b : ℕ) : ℤ) + 1 - ((n : ℤ) + 1) * (p.2 : ℤ)) := by
    have hc : ((L - 1 - b : ℕ) : ℤ) = (L : ℤ) - 1 - (b : ℤ) := by omega
    have hm : (m : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) := by omega
    rw [hc, hL, hm]
    ring
  rw [he, LaurentPolynomial.T_add, step]
  ring

/-- The signed Laurent identity for tuples of length `m+1`.
A tuple consumer only needs the marked-subset counting bridge to `marked`. -/
theorem signed_marked (n m : ℕ) :
    marked n ((m + 1) * n + m) m - invert (marked n ((m + 1) * n + m) m) =
      H (((m + 1) * n + m) + 1) m (Q n) - H (((m + 1) * n + m) + 1) m (R n) := by
  rw [invert_marked, ← one_sub_mul]
  exact marked_telescope n m

end

end D5.S1.Recurrence.Algebraic.SvininPowerSums
