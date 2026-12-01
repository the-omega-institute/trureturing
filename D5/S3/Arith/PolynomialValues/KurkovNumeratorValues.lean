/- GID: D5/S3/Arith/PolynomialValues/KurkovNumeratorValues
   generality: I
   mirror-B: D5/B/S3/Arith/PolynomialValues/KurkovNumeratorValues
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Derivative, mathlib/module/Mathlib.Data.Nat.Choose.Basic]
   utility: none
   digest: Exact evaluations, derivative coefficients, coefficient rows and factorial blocks for Kurkov's numerator polynomials. -/

import D5.S1.Recurrence.Invariants.SelfReferentialQuotientFirstOccurrence
import D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace D5.S3.Arith.PolynomialValues.KurkovNumeratorValues

open Polynomial
open scoped BigOperators
open KurkovA248667CompositeFactorization
  (Q Q_coeff Q_map source_Q primitive_iff_no_prime C_dvd_iff_zmod sourcePolynomial)
open D5.S1.Recurrence.Invariants.SelfReferentialQuotientFirstOccurrence (T)

private def arrayEntry : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => (m + 1) * arrayEntry m 0 + 1
  | m + 1, k + 1 => arrayEntry m k + (m + 1) * arrayEntry m (k + 1)

/-- The recurrence-defined row of A248669, with row index starting at one. -/
def increasingRow (n : ℕ) : List ℕ :=
  (List.range n).map (arrayEntry (n - 1))

/-- The recurrence-defined row of A248670, in descending degree order. -/
def decreasingRow (n : ℕ) : List ℕ :=
  (List.range n).reverse.map (arrayEntry (n - 1))

private theorem eval_zero_Q {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    (Q a m).eval 0 = (T m : R) := by
  induction m with
  | zero => simp [Q, T]
  | succ m ih => simp [Q, T, ih]

private theorem eval_neg_one_Q (m : ℕ) :
    (Q (1 : ℚ) (m + 1)).eval (-1) = (T m : ℚ) := by
  induction m with
  | zero => norm_num [Q, T]
  | succ m ih =>
    rw [Q]
    simp only [C_1, one_mul, eval_add, eval_mul, eval_X, eval_C, eval_one, ih]
    rw [T]
    push_cast
    ring

private theorem T_factorial_sum {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    (T m : K) = (m.factorial : K) * ∑ j ∈ Finset.range (m + 1), 1 / (j.factorial : K) := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
    have hs : (∑ j ∈ Finset.range (m + 1 + 1), 1 / (j.factorial : K)) =
        (∑ j ∈ Finset.range (m + 1), 1 / (j.factorial : K)) +
          1 / ((m + 1).factorial : K) := Finset.sum_range_succ _ _
    rw [T, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ih, hs, Nat.factorial_succ, Nat.cast_mul]
    have hm : (↑(m + 1) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp

private def derivativeSum (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range m, (1 / (↑(k + 1) : ℚ)) *
    ∑ j ∈ Finset.range (k + 1), 1 / (j.factorial : ℚ)

private theorem derivative_eval_Q (m : ℕ) :
    (Q (1 : ℚ) m).derivative.eval 0 =
      (m.factorial : ℚ) * derivativeSum m := by
  induction m with
  | zero => simp [Q, derivativeSum]
  | succ m ih =>
    simp only [Q, C_1, one_mul, derivative_add, derivative_mul, derivative_X,
      derivative_C, derivative_one, add_zero, eval_add, eval_mul, eval_X,
      eval_C, zero_add, eval_zero_Q, ih]
    have hs : derivativeSum (m + 1) = derivativeSum m +
      (1 / (↑(m + 1) : ℚ)) * (∑ j ∈ Finset.range (m + 1), 1 / (j.factorial : ℚ)) :=
        Finset.sum_range_succ _ _
    rw [T_factorial_sum, hs, Nat.factorial_succ, Nat.cast_mul]
    have hm : (↑(m + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast at hm ⊢
    field_simp
    ring

private theorem arrayEntry_eq_coeff (m k : ℕ) :
    (arrayEntry m k : ℚ) = (Q (1 : ℚ) m).coeff k := by
  induction m generalizing k with
  | zero => cases k <;> simp [arrayEntry, Q, coeff_one]
  | succ m ih =>
    have h : Q (1 : ℚ) (m + 1) = Q (1 : ℚ) m * X +
        C (↑(m + 1) : ℚ) * Q (1 : ℚ) m + 1 := by
      rw [Q, C_1, one_mul]
      push_cast
      ring
    rw [h]
    cases k with
    | zero => simp [arrayEntry, ih]
    | succ k =>
      simp only [arrayEntry, Nat.cast_add, Nat.cast_mul, ih, coeff_add, coeff_mul_X,
        coeff_C_mul, coeff_one, Nat.succ_ne_zero, ite_false, add_zero]

/-- Values at zero and minus one, and the exact derivative at zero.
The minus-one clause uses row m+2, and the derivative sum starts at i=k+1. -/
theorem unit_values (m : ℕ) :
    (Q (1 : ℚ) m).eval 0 = (T m : ℚ) ∧
    (Q (1 : ℚ) (m + 1)).eval (-1) = (T m : ℚ) ∧
    (Q (1 : ℚ) m).derivative.eval 0 =
      (m.factorial : ℚ) * ∑ k ∈ Finset.range m, (1 / (↑(k + 1) : ℚ)) *
        ∑ j ∈ Finset.range (k + 1), 1 / (j.factorial : ℚ) :=
  ⟨eval_zero_Q 1 m, eval_neg_one_Q m, derivative_eval_Q m⟩

/-- The one-based array row n=m+1 has degree m, with the two specified orders. -/
theorem coefficient_rows (m : ℕ) :
    let p := Q (1 : ℚ) m
    p.natDegree = m ∧
    (increasingRow (m + 1)).map (fun c : ℕ => (c : ℚ)) =
      (List.range (m + 1)).map p.coeff ∧
    (decreasingRow (m + 1)).map (fun c : ℕ => (c : ℚ)) =
      (List.range (m + 1)).reverse.map p.coeff := by
  dsimp only
  have h := Q_coeff (1 : ℚ) m
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr h.1) (by rw [h.2, one_pow]; exact one_ne_zero)
  exact ⟨hdeg, by simp only [increasingRow, Nat.add_sub_cancel, List.map_map, Function.comp_def, arrayEntry_eq_coeff],
    by simp only [decreasingRow, Nat.add_sub_cancel, List.map_map, Function.comp_def, arrayEntry_eq_coeff]⟩

private theorem tail_descFactorial (b h j : ℕ) (hj : j < h) :
    (∏ i ∈ Finset.Ico (j + 1) h, (b + i)) =
      (b + h - 1).descFactorial (h - 1 - j) := by
  rw [Finset.prod_Ico_eq_prod_range, Nat.descFactorial_eq_prod_range,
    ← Finset.prod_range_reflect (fun i => b + h - 1 - i)]
  rw [show h - (j + 1) = h - 1 - j by omega]
  exact Finset.prod_congr rfl fun i hi => by
    have := Finset.mem_range.mp hi
    omega

private theorem eval₂_source {K : Type*} [CommRing K] (n m : ℕ) :
    (sourcePolynomial n).eval₂ (Int.castRingHom K) (m : K) =
      ∑ j ∈ Finset.range n, ((n * m + n - 1).descFactorial (n - 1 - j) : K) := by
  rw [sourcePolynomial]
  simp only [eval₂_finsetSum, eval₂_finsetProd, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
    Int.coe_castRingHom, Int.cast_natCast, ← Nat.cast_mul, ← Nat.cast_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Nat.cast_prod, tail_descFactorial _ _ _ (Finset.mem_range.mp hj)]

private theorem T_descFactorial (m : ℕ) :
    T m = ∑ k ∈ Finset.range (m + 1), m.descFactorial k := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
    rw [T, ih, Finset.sum_range_succ' (m + 1).descFactorial (m + 1),
      Nat.descFactorial_zero, Finset.mul_sum]
    simp only [Nat.succ_descFactorial_succ]

private theorem eval₂_source_reflect {K : Type*} [CommRing K] (n m : ℕ) :
    (sourcePolynomial n).eval₂ (Int.castRingHom K) (m : K) =
      ∑ k ∈ Finset.range n, ((n * m + n - 1).descFactorial k : K) := by
  rw [eval₂_source]
  exact Finset.sum_range_reflect (fun k => ((n * m + n - 1).descFactorial k : K)) n

private theorem source_constant (n : ℕ) (hn : 0 < n) :
    (sourcePolynomial n).coeff 0 = (T (n - 1) : ℤ) := by
  rw [coeff_zero_eq_eval_zero, ← eval₂_id, ← Int.castRingHom_int,
    ← Nat.cast_zero, eval₂_source_reflect, T_descFactorial, Nat.cast_sum]
  simp [Nat.sub_add_cancel hn]

private theorem Q_zero_eq_C {R : Type*} [CommRing R] (m : ℕ) :
    Q (0 : R) m = C (T m : R) := by
  induction m with
  | zero => simp [Q, T]
  | succ m ih =>
    simp only [Q, ih, map_zero, zero_mul, zero_add, ← C_mul, T,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [map_add, map_one]

private theorem source_map_of_dvd {p n : ℕ} (hn : 0 < n) (hpn : p ∣ n) :
    (sourcePolynomial n).map (Int.castRingHom (ZMod p)) = C (T (n - 1) : ZMod p) := by
  have hz : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
  rw [source_Q n hn, Q_map, map_natCast, hz, Q_zero_eq_C]

/-- Taylor's exact constant term and primitive-coefficient criterion for A248667. -/
theorem source_constant_and_primitive (n : ℕ) (hn : 0 < n) :
    (sourcePolynomial n).coeff 0 = (T (n - 1) : ℤ) ∧
    ((sourcePolynomial n).IsPrimitive ↔ Nat.gcd n (T (n - 1)) = 1) := by
  refine ⟨source_constant n hn, ?_⟩
  rw [primitive_iff_no_prime, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    apply Nat.coprime_of_dvd'
    intro p hp hpn hpt
    exfalso
    apply h p hp
    rw [C_dvd_iff_zmod, source_map_of_dvd hn hpn, C_eq_zero, ZMod.natCast_eq_zero_iff]
    exact hpt
  · intro h p hp hd
    have hpow := (C_dvd_iff_dvd_coeff _ _).mp hd (n - 1)
    rw [source_Q n hn, (Q_coeff (n : ℤ) (n - 1)).2] at hpow
    have hpn : p ∣ n := Int.natCast_dvd_natCast.mp
      ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpow)
    have ht : p ∣ T (n - 1) := by
      rwa [C_dvd_iff_zmod, source_map_of_dvd hn hpn, C_eq_zero,
        ZMod.natCast_eq_zero_iff] at hd
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpn ht) h

private theorem desc_div_factorial {K : Type*} [Field K] [CharZero K] {b k : ℕ}
    (hk : k ≤ b) :
    (b.descFactorial k : K) = (b.factorial : K) / ((b - k).factorial : K) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).2
  rw [mul_comm, ← Nat.cast_mul, Nat.factorial_mul_descFactorial hk]

private theorem T_split (b n : ℕ) (hn : n ≤ b) :
    (T b : ℚ) = (∑ k ∈ Finset.range n, (b.descFactorial k : ℚ)) +
      ((b.factorial : ℚ) / ((b - n).factorial : ℚ)) * (T (b - n) : ℚ) := by
  rw [T_descFactorial b, Nat.cast_sum, ← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ b + 1),
    Finset.sum_Ico_eq_sum_range, show b + 1 - n = b - n + 1 by omega,
    T_factorial_sum, ← mul_assoc, div_mul_cancel₀ _ (by positivity), Finset.mul_sum,
    ← Finset.sum_range_reflect (fun j => (b.factorial : ℚ) * (1 / (j.factorial : ℚ)))]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [desc_div_factorial (by omega), show b - (n + j) = b - n + 1 - 1 - j by omega]
  ring

/-- Bala's sum and the corrected A248668 subtraction formula at a positive index. -/
theorem source_eval_one (n : ℕ) (hn : 0 < n) :
    (sourcePolynomial n).eval₂ (Int.castRingHom ℚ) 1 =
      (∑ k ∈ Finset.range n, (k.factorial : ℚ) * ((2 * n - 1).choose k : ℚ)) ∧
    (sourcePolynomial n).eval₂ (Int.castRingHom ℚ) 1 =
      (T (2 * n - 1) : ℚ) -
        ((2 * n - 1).factorial : ℚ) / ((n - 1).factorial : ℚ) * (T (n - 1) : ℚ) := by
  have he : (sourcePolynomial n).eval₂ (Int.castRingHom ℚ) 1 =
      ∑ k ∈ Finset.range n, ((2 * n - 1).descFactorial k : ℚ) := by
    simpa [Nat.two_mul] using eval₂_source_reflect (K := ℚ) n 1
  constructor
  · rw [he]
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  · rw [he, T_split (2 * n - 1) n (by omega), show 2 * n - 1 - n = n - 1 by omega]
    ring

private theorem block_eval (h m : ℕ) :
    (∑ j ∈ Finset.range h, (m.factorial : ℝ) ^ h / ((h * m + j).factorial : ℝ)) =
      (m.factorial : ℝ) ^ h * (sourcePolynomial h).eval₂ (Int.castRingHom ℝ) (m : ℝ) /
          ((h * m + h - 1).factorial : ℝ) := by
  rw [eval₂_source, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [desc_div_factorial (by omega), show h * m + h - 1 - (h - 1 - j) = h * m + j by omega]
  field_simp

/-- A single factorial block, with the upper endpoint hm+h−1 included. -/
theorem factorial_block (h m : ℕ) :
    (∑ N ∈ Finset.Ico (h * m) (h * m + h), (m.factorial : ℝ) ^ h / (N.factorial : ℝ)) =
      (m.factorial : ℝ) ^ h * (sourcePolynomial h).eval₂ (Int.castRingHom ℝ) (m : ℝ) /
          ((h * m + h - 1).factorial : ℝ) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact block_eval h m

/-- The term indexed by the original denominator N. -/
noncomputable def factorialTerm (h N : ℕ) : ℝ :=
  ((N / h).factorial : ℝ) ^ h / (N.factorial : ℝ)

/-- The term indexed by the block quotient m. -/
noncomputable def blockTerm (h m : ℕ) : ℝ :=
  (m.factorial : ℝ) ^ h *
    (sourcePolynomial h).eval₂ (Int.castRingHom ℝ) (m : ℝ) /
      ((h * m + h - 1).factorial : ℝ)

private theorem block_start_summable {h : ℕ} (hh : 2 ≤ h) :
    Summable (fun m : ℕ => (m.factorial : ℝ) ^ h / ((h * m).factorial : ℝ)) := by
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  apply Filter.Eventually.of_forall
  intro m
  have hbase : m + 1 ≤ h * m + 1 :=
    Nat.succ_le_succ (Nat.le_mul_of_pos_left m (by omega))
  have hbound : 2 * ((h * m).factorial * (m + 1) ^ h) ≤ (h * (m + 1)).factorial := by
    have hgrow : (h * m).factorial * (h * m + 1) ^ (h - 1) ≤
        (h * m + (h - 1)).factorial := Nat.factorial_mul_pow_le_factorial
    have hfirst := (Nat.mul_le_mul_left ((h * m).factorial)
      (Nat.pow_le_pow_left hbase (h - 1))).trans hgrow
    have hlast := Nat.mul_le_mul_right (m + 1) hh
    have hproduct := Nat.mul_le_mul hlast hfirst
    rw [show h * (m + 1) = h * m + (h - 1) + 1 by rw [Nat.mul_succ]; omega,
      Nat.factorial_succ]
    conv_lhs => rw [show (m + 1) ^ h = (m + 1) ^ (h - 1) * (m + 1) by
      nth_rw 1 [show h = (h - 1) + 1 by omega]
      exact Nat.pow_succ ..]
    rw [show h * m + (h - 1) + 1 = h * m + h by omega, ← Nat.mul_succ]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hproduct
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Nat.factorial_succ, Nat.cast_mul, mul_pow]
  have hreal : (2 : ℝ) * (↑((h * m).factorial) * (↑(m + 1) : ℝ) ^ h) ≤
      ↑((h * (m + 1)).factorial) := by exact_mod_cast hbound
  have hden : (0 : ℝ) < ↑((h * m).factorial) := by positivity
  have hden' : (0 : ℝ) < ↑((h * (m + 1)).factorial) := by positivity
  apply (div_le_iff₀ hden').2
  rw [show (1 / 2 : ℝ) * ((m.factorial : ℝ) ^ h / ((h * m).factorial : ℝ)) *
      ((h * (m + 1)).factorial : ℝ) =
      (m.factorial : ℝ) ^ h * (((h * (m + 1)).factorial : ℝ) /
        (2 * ((h * m).factorial : ℝ))) by ring]
  rw [mul_comm (((m + 1 : ℕ) : ℝ) ^ h)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (le_div_iff₀ (by positivity)).2
  convert hreal using 1
  ring

/-- Both A248664 series converge and agree for h ≥ 2. -/
theorem factorial_series {h : ℕ} (hh : 2 ≤ h) :
    Summable (factorialTerm h) ∧ Summable (blockTerm h) ∧
      ∑' N, factorialTerm h N = ∑' m, blockTerm h m := by
  let : NeZero h := ⟨by omega⟩
  let e := (Nat.divModEquiv h).symm
  let f (p : ℕ × Fin h) : ℝ :=
    (p.1.factorial : ℝ) ^ h / ((h * p.1 + p.2.val).factorial : ℝ)
  have he : factorialTerm h ∘ e = f := by
    funext p
    change ((e p / h).factorial : ℝ) ^ h / ((e p).factorial : ℝ) = _
    have hquot : e p / h = p.1 := congrArg Prod.fst ((Nat.divModEquiv h).apply_symm_apply p)
    rw [hquot]
    change (p.1.factorial : ℝ) ^ h / ((p.1 * h + p.2.val).factorial : ℝ) = _
    rw [Nat.mul_comm p.1 h]
  have hsum (m : ℕ) : (∑' j : Fin h, f (m, j)) = blockTerm h m := by
    rw [tsum_fintype]
    change (∑ j : Fin h, (m.factorial : ℝ) ^ h / ((h * m + j.val).factorial : ℝ)) = _
    exact (Fin.sum_univ_eq_sum_range
      (fun j => (m.factorial : ℝ) ^ h / ((h * m + j).factorial : ℝ)) h).trans
        (block_eval h m)
  have hs : Summable (blockTerm h) := by
    refine ((block_start_summable hh).mul_left (h : ℝ)).of_nonneg_of_le ?_ ?_
    · intro m
      rw [← hsum, tsum_fintype]
      exact Finset.sum_nonneg fun _ _ => by positivity
    · intro m
      rw [← hsum, tsum_fintype]
      calc
        (∑ j : Fin h, f (m, j)) ≤ ∑ _j : Fin h,
            (m.factorial : ℝ) ^ h / ((h * m).factorial : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact_mod_cast Nat.factorial_le (Nat.le_add_right (h * m) j.val)
        _ = _ := by simp
  have hf : Summable f :=
    (summable_prod_of_nonneg (fun _ => by dsimp [f]; positivity)).2
      ⟨fun _ => hasSum_fintype _ |>.summable, by simpa only [hsum] using hs⟩
  refine ⟨e.summable_iff.mp (he ▸ hf), hs, ?_⟩
  rw [← e.tsum_eq (factorialTerm h)]
  change (∑' p, (factorialTerm h ∘ e) p) = _
  rw [he, hf.tsum_prod]
  simp only [hsum]

/-- For h=1 every term of both series is one, so neither series converges. -/
theorem factorial_series_one :
    ¬ Summable (factorialTerm 1) ∧ ¬ Summable (blockTerm 1) := by
  have hf : factorialTerm 1 = fun _ => (1 : ℝ) := by
    funext n
    simp [factorialTerm, div_self (show (n.factorial : ℝ) ≠ 0 by positivity)]
  have hb : blockTerm 1 = fun _ => (1 : ℝ) := by
    funext m
    simp [blockTerm, sourcePolynomial, div_self (show (m.factorial : ℝ) ≠ 0 by positivity)]
  rw [hf, hb, summable_const_iff]
  simp

#print axioms unit_values
#print axioms coefficient_rows
#print axioms source_constant_and_primitive
#print axioms source_eval_one
#print axioms factorial_block
#print axioms factorial_series
#print axioms factorial_series_one

end D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
