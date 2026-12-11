/- GID: D5/S3/Analysis/KovalyovOddBernoulli/Estimates
   generality: G
   mirror-B: D5/B/S3/Analysis/KovalyovOddBernoulli/Estimates
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exponential-field data and bounds for the normalized Bernoulli sum. -/

import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Odd-degree Bernoulli bounds in ordered exponential fields

The normalized binomial sum is compared coefficientwise for finite
logarithms with nonzero standard part and bounded directly for positive infinite logarithms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analysis.KovalyovOddBernoulli

section BinomialNormalization

open Finset Polynomial
open scoped Nat


noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def falling (y : F) (k : ℕ) : F := (descPochhammer F k).eval y / (k ! : F)
private def rising (w : F) (k : ℕ) : F := (ascPochhammer F k).eval w / (k ! : F)
def truncExp (n : ℕ) (z : F) : F := ∑ k ∈ range (n + 1), z ^ k / (k ! : F)
def truncBinom (n : ℕ) (y x : F) : F := ∑ k ∈ range (n + 1), falling y k * x ^ k
private def truncRising (n : ℕ) (w t : F) : F := ∑ k ∈ range (n + 1), rising w k * t ^ k

@[simp] private theorem falling_zero (y : F) : falling y 0 = 1 := by simp [falling]
@[simp] private theorem rising_zero (w : F) : rising w 0 = 1 := by simp [rising]

private theorem falling_lower (y : F) (k : ℕ) :
    falling y (k + 1) * ((k : F) + 1) = y * falling (y - 1) k := by
  rw [falling, descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_X,
    eval_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, falling]
  have h : (k ! : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h' : (k : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

private theorem falling_pascal (y : F) (k : ℕ) :
    falling (y + 1) (k + 1) = falling y (k + 1) + falling y k := by
  have h : (k : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  apply (mul_left_inj' h).1
  rw [add_mul, falling_lower, add_sub_cancel_right]
  have hl : falling y (k + 1) * ((k : F) + 1) = falling y k * (y - k) := by
    rw [falling, descPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, falling]
    have h' : (k ! : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [hl]
  ring

private def shiftedSum (n : ℕ) (y t : F) : F :=
  ∑ k ∈ range (n + 1), falling y k * t ^ k * (1 - t) ^ (n - k)

private theorem shiftedSum_step (n : ℕ) (y t : F) :
    shiftedSum (n + 1) (y + 1) t = shiftedSum n y t + falling y (n + 1) * t ^ (n + 1) := by
  have hsum : shiftedSum (n + 1) (y + 1) t =
      shiftedSum (n + 1) y t + t * shiftedSum n y t := by
    unfold shiftedSum
    conv_lhs => rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ', mul_sum]
    rw [add_right_comm, ← sum_add_distrib]
    simp only [falling_zero, pow_zero, one_mul, Nat.sub_zero, falling_pascal, add_mul]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  have htail : shiftedSum (n + 1) y t =
      (1 - t) * shiftedSum n y t + falling y (n + 1) * t ^ (n + 1) := by
    unfold shiftedSum
    rw [sum_range_succ, mul_sum]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
    ring
  rw [hsum, htail]
  ring

private theorem shifted_identity (n : ℕ) (w t : F) :
    shiftedSum n ((n : F) + w) t = truncRising n w t := by
  induction n with
  | zero => simp [shiftedSum, truncRising]
  | succ n ih =>
    rw [Nat.cast_succ, add_right_comm, shiftedSum_step, ih]
    conv_rhs => rw [truncRising, sum_range_succ]
    have h : falling ((n : F) + w) (n + 1) = rising w (n + 1) := by
      rw [falling, rising, descPochhammer_eval_eq_ascPochhammer, Nat.cast_succ]
      congr 2
      ring
    rw [h]
    rfl

end

end BinomialNormalization

section ExponentialField

open Finset Polynomial
open scoped Nat

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure FieldExponential (F : Type*) [Field F] [LinearOrder F] where
  exp : F → F
  positive : ∀ z, 0 < exp z
  add : ∀ z w, exp (z + w) = exp z * exp w
  strictMono : StrictMono exp
  ontoPositive : ∀ b, 0 < b → ∃ z, exp z = b

namespace FieldExponential

variable (e : FieldExponential F)

omit [IsStrictOrderedRing F] in
@[simp] private theorem zero : e.exp 0 = 1 := by
  have h := e.add 0 0
  rw [add_zero, ← mul_one (e.exp 0)] at h
  exact ((mul_right_inj' (e.positive 0).ne').1 (by simpa only [mul_one] using h)).symm

omit [IsStrictOrderedRing F] in
private theorem neg (z : F) : e.exp (-z) = (e.exp z)⁻¹ := by
  have h := e.add z (-z)
  rw [add_neg_cancel, e.zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

omit [IsStrictOrderedRing F] in
private theorem nat_mul (z : F) (n : ℕ) : e.exp ((n : F) * z) = (e.exp z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, e.add, ih, pow_succ]

def log (b : F) (hb : 0 < b) : F := (e.ontoPositive b hb).choose

omit [IsStrictOrderedRing F] in
@[simp] private theorem exp_log (b : F) (hb : 0 < b) : e.exp (e.log b hb) = b :=
  (e.ontoPositive b hb).choose_spec

end FieldExponential

private theorem scaled_shifted_identity (n : ℕ) (w b : F) (hb : b ≠ 0) :
    truncBinom n ((n : F) + w) (b - 1) =
      b ^ n * truncRising n w (1 - b⁻¹) := by
  rw [← shifted_identity]
  unfold truncBinom shiftedSum
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have h₁ : b - 1 = b * (1 - b⁻¹) := by rw [mul_sub, mul_one, mul_inv_cancel₀ hb]
  have h₂ : b ^ n = b ^ k * b ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  conv_lhs => rw [h₁, mul_pow]
  rw [sub_sub_cancel, h₂]
  have h₃ : b ^ (n - k) * (b⁻¹) ^ (n - k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
  calc
    _ = falling ((n : F) + w) k * (b ^ k * (1 - b⁻¹) ^ k) *
        (b ^ (n - k) * (b⁻¹) ^ (n - k)) := by rw [h₃, mul_one]
    _ = _ := by ring

private theorem truncExp_zero (n : ℕ) : truncExp n (0 : F) = 1 := by
  rw [truncExp, sum_range_succ']
  simp

private theorem truncBinom_zero (n : ℕ) (y : F) : truncBinom n y 0 = 1 := by
  rw [truncBinom, sum_range_succ']
  simp

private theorem question_of_normalized_gap (e : FieldExponential F) (n : ℕ)
    (lower : ∀ z, truncExp n z ≤ e.exp z)
    (gap : ∀ z w : F, z ≠ 0 → 0 < w →
      truncRising n w (1 - e.exp (-z)) < truncExp n (w * z))
    (x y : F) (hx : -1 < x) (hy : (n : F) < y) (hx₀ : x ≠ 0) :
    truncBinom n y x < e.exp (y * e.log (1 + x) (by linarith)) := by
  let b : F := 1 + x
  have hb : 0 < b := by dsimp [b]; linarith
  let z : F := e.log b hb
  have he : e.exp z = b := e.exp_log b hb
  have hz : z ≠ 0 := by
    intro h
    rw [h, e.zero] at he
    exact hx₀ (by dsimp [b] at he; linarith)
  let w : F := y - n
  have hw : 0 < w := sub_pos.mpr hy
  have hy' : y = (n : F) + w := by dsimp [w]; ring
  have hpos : 0 < b ^ n := pow_pos hb n
  change truncBinom n y x < e.exp (y * z)
  rw [hy', add_mul, e.add, e.nat_mul, he]
  conv_lhs => rw [show x = b - 1 by dsimp [b]; ring]
  rw [scaled_shifted_identity n w b hb.ne']
  apply mul_lt_mul_of_pos_left _ hpos
  rw [← he, ← e.neg]
  exact (gap z w hz hw).trans_le (lower _)

private theorem question_at_zero (e : FieldExponential F) (n : ℕ) (y : F) :
    truncBinom n y 0 = e.exp (y * e.log 1 (by positivity)) := by
  have h : e.log 1 (by positivity) = 0 := e.strictMono.injective
    ((e.exp_log 1 (by positivity)).trans e.zero.symm)
  rw [h, mul_zero, e.zero, truncBinom_zero]

private theorem truncExp_one (z : F) : truncExp 1 z = 1 + z := by
  simp [truncExp, sum_range_succ]

end

end ExponentialField

section RealCoefficientSigns

open Finset Polynomial Set
open scoped Nat

noncomputable section

private def fallingPoly (n k : ℕ) : ℝ[X] :=
  C ((k ! : ℝ)⁻¹) * (descPochhammer ℝ k).comp (C (n : ℝ) + X)

@[simp] private theorem eval_fallingPoly (n k : ℕ) (w : ℝ) :
    (fallingPoly n k).eval w = falling ((n : ℝ) + w) k := by
  simp [fallingPoly, falling, div_eq_mul_inv, mul_comm]

private theorem fallingPoly_lower (n k : ℕ) :
    C ((k : ℝ) + 1) * fallingPoly (n + 1) (k + 1) =
      (C ((n : ℝ) + 1) + X) * fallingPoly n k := by
  apply Polynomial.funext
  intro w
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_fallingPoly, Nat.cast_succ]
  rw [mul_comm _ (falling _ _), falling_lower, show (n : ℝ) + 1 + w - 1 = n + w by ring]

private def expPoly (n : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), monomial k (a ^ k / (k ! : ℝ))

private def binomPoly (n : ℕ) (x : ℝ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (x ^ k) * fallingPoly n k

private def gapPoly (n : ℕ) (x : ℝ) : ℝ[X] :=
  C ((1 + x) ^ n) * expPoly n (Real.log (1 + x)) - binomPoly n x

private def gapCoeff (n j : ℕ) (x : ℝ) : ℝ := (gapPoly n x).coeff j

private theorem expPoly_succ (n : ℕ) (a : ℝ) :
    expPoly (n + 1) a = expPoly n a + monomial (n + 1) (a ^ (n + 1) / ((n + 1)! : ℝ)) := by
  simp only [expPoly, sum_range_succ (n := n + 1)]

private theorem expPoly_deriv (n j : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun s => (expPoly (n + 1) (Real.log (1 + s))).coeff j)
      ((1 + x)⁻¹ * (X * expPoly n (Real.log (1 + x))).coeff j) x := by
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + x)⁻¹) x := by
    have hne : 1 + x ≠ 0 := by linarith
    exact ((Real.hasDerivAt_log hne).comp x
      ((hasDerivAt_id x).const_add 1)).congr_deriv (mul_one _)
  have heq : (fun s => (expPoly (n + 1) (Real.log (1 + s))).coeff j) =
      ∑ k ∈ range (n + 1 + 1), (fun s : ℝ =>
        (monomial k ((Real.log (1 + s)) ^ k / (k ! : ℝ))).coeff j) := by
    funext s
    simp only [expPoly, finsetSum_coeff, Finset.sum_apply]
  rw [heq]
  refine (HasDerivAt.sum (u := range (n + 1 + 1))
      (A := fun k s => (monomial k ((Real.log (1 + s)) ^ k / (k ! : ℝ))).coeff j)
      (A' := fun k => if k = j then
        (k : ℝ) * (Real.log (1 + x)) ^ (k - 1) * (1 + x)⁻¹ / (k ! : ℝ) else 0)
      (fun k _ => ?_)).congr_deriv ?_
  · by_cases h : k = j
    · subst k
      simpa only [coeff_monomial_same, ite_true, Pi.pow_apply] using
        (hlog.pow j).div_const (j ! : ℝ)
    · simp only [coeff_monomial, ite_eq_right h]
      exact hasDerivAt_const x (0 : ℝ)
  · rw [sum_range_succ', expPoly, mul_sum, finsetSum_coeff]
    simp only [Nat.cast_zero, zero_mul, zero_div, ite_self, add_zero]
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [X_mul_monomial, coeff_monomial]
    split_ifs
    · rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hk : (k ! : ℝ) ≠ 0 := by positivity
      have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · simp

private theorem binomPoly_deriv (n j : ℕ) (x : ℝ) :
    HasDerivAt (fun s => (binomPoly (n + 1) s).coeff j)
      (((C ((n : ℝ) + 1) + X) * binomPoly n x).coeff j) x := by
  have heq : (fun s => (binomPoly (n + 1) s).coeff j) =
      ∑ k ∈ range (n + 1 + 1), (fun s : ℝ => s ^ k * (fallingPoly (n + 1) k).coeff j) := by
    funext s
    simp only [binomPoly, finsetSum_coeff, coeff_C_mul, Finset.sum_apply]
  rw [heq]
  refine (HasDerivAt.sum (u := range (n + 1 + 1))
    (A := fun k s => s ^ k * (fallingPoly (n + 1) k).coeff j)
    (A' := fun k => (k : ℝ) * x ^ (k - 1) * (fallingPoly (n + 1) k).coeff j)
    (fun k _ => ?_)).congr_deriv ?_
  · simpa only [mul_one, Pi.pow_apply, id_eq] using ((hasDerivAt_id x).pow k).mul_const
      ((fallingPoly (n + 1) k).coeff j)
  · rw [sum_range_succ', binomPoly, mul_sum, finsetSum_coeff]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_one, Nat.cast_succ]
    refine sum_congr rfl fun k _ => ?_
    calc
      _ = (C (x ^ k) * (C ((k : ℝ) + 1) * fallingPoly (n + 1) (k + 1))).coeff j := by
        simp only [coeff_C_mul]; ring
      _ = _ := by rw [fallingPoly_lower, ← mul_assoc, mul_comm (C (x ^ k)), mul_assoc]

private theorem gapCoeff_deriv (n j : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (gapCoeff (n + 1) j)
      ((((C ((n : ℝ) + 1) + X) * gapPoly n x) +
        monomial (n + 1) ((1 + x) ^ n * Real.log (1 + x) ^ (n + 1) / (n ! : ℝ))).coeff j) x := by
  have hb : HasDerivAt (fun s : ℝ => (1 + s) ^ (n + 1))
      (((n : ℝ) + 1) * (1 + x) ^ n) x := by
    have hbase : HasDerivAt (fun s : ℝ => 1 + s) 1 x := (hasDerivAt_id x).const_add 1
    exact (hbase.pow (n + 1)).congr_deriv (by simp)
  have hne : 1 + x ≠ 0 := by linarith
  have hcancel : (1 + x) ^ (n + 1) * (1 + x)⁻¹ = (1 + x) ^ n := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have ht : ((n : ℝ) + 1) * (1 + x) ^ n *
      (Real.log (1 + x) ^ (n + 1) / ((n + 1)! : ℝ)) =
        (1 + x) ^ n * Real.log (1 + x) ^ (n + 1) / (n ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn : (n ! : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  unfold gapCoeff
  simp only [gapPoly, coeff_sub, coeff_C_mul]
  refine ((hb.mul (expPoly_deriv n j hx)).sub (binomPoly_deriv n j x)).congr_deriv ?_
  rw [expPoly_succ]
  simp only [mul_sub, add_mul, coeff_add, coeff_sub, coeff_C_mul, coeff_monomial]
  rw [show X * (C ((1 + x) ^ n) * expPoly n (Real.log (1 + x))) =
      C ((1 + x) ^ n) * (X * expPoly n (Real.log (1 + x))) by ring, coeff_C_mul]
  rw [← mul_assoc, hcancel]
  split_ifs <;> ring_nf at ht ⊢
  try linarith only [ht]

@[simp] private theorem eval_expPoly (n : ℕ) (a w : ℝ) :
    (expPoly n a).eval w = truncExp n (w * a) := by
  unfold expPoly truncExp
  rw [eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_monomial, mul_pow]
  ring

@[simp] private theorem eval_binomPoly (n : ℕ) (x w : ℝ) :
    (binomPoly n x).eval w = truncBinom n ((n : ℝ) + w) x := by
  unfold binomPoly truncBinom
  rw [eval_finsetSum]
  simp only [eval_mul, eval_C, eval_fallingPoly, mul_comm]

private theorem eval_gapPoly (n : ℕ) (x w : ℝ) :
    (gapPoly n x).eval w =
      (1 + x) ^ n * truncExp n (w * Real.log (1 + x)) -
        truncBinom n ((n : ℝ) + w) x := by
  simp [gapPoly]

@[simp] private theorem gapPoly_zero_arg (n : ℕ) : gapPoly n 0 = 0 := by
  apply Polynomial.funext
  intro w
  simp [eval_gapPoly, truncExp_zero, truncBinom_zero]

@[simp] private theorem gapCoeff_zero_index (n : ℕ) (x : ℝ) : gapCoeff n 0 x = 0 := by
  rw [gapCoeff, coeff_zero_eq_eval_zero, eval_gapPoly]
  simp only [zero_mul, truncExp_zero, mul_one, add_zero]
  unfold truncBinom
  rw [add_comm 1 x, add_pow x 1 n, sub_eq_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, falling, ← Nat.cast_choose_eq_descPochhammer_div, mul_comm]

private theorem gapCoeff_above (n j : ℕ) (x : ℝ) (hj : n < j) : gapCoeff n j x = 0 := by
  unfold gapCoeff gapPoly expPoly binomPoly
  rw [coeff_sub, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
  have he : ∑ k ∈ range (n + 1), (monomial k
      ((Real.log (1 + x)) ^ k / (k ! : ℝ))).coeff j = 0 := by
    apply sum_eq_zero
    intro k hk
    apply coeff_monomial_of_ne
    have := mem_range.mp hk
    omega
  have hb : ∑ k ∈ range (n + 1), (C (x ^ k) * fallingPoly n k).coeff j = 0 := by
    apply sum_eq_zero
    intro k hk
    have hdeg : (fallingPoly n k).natDegree ≤ k := by
      unfold fallingPoly
      refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
      rw [descPochhammer_natDegree, natDegree_C_add, natDegree_X, mul_one]
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt ?_), mul_zero]
    exact lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hk)) hj
  rw [he, hb, mul_zero, sub_zero]

private theorem gapCoeff_deriv_succ (n j : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (gapCoeff (n + 1) (j + 1))
      (((n : ℝ) + 1) * gapCoeff n (j + 1) x + gapCoeff n j x +
        if n = j then (1 + x) ^ n * Real.log (1 + x) ^ (n + 1) / (n ! : ℝ) else 0) x := by
  simpa only [gapCoeff, coeff_add, add_mul, coeff_C_mul, coeff_X_mul, coeff_monomial,
    Nat.succ.injEq] using gapCoeff_deriv n (j + 1) hx

private theorem real_gap_coeff_pos (n j : ℕ) (x : ℝ)
    (hj₀ : 0 < j) (hj : j ≤ n) (hx : 0 < x) :
    0 < gapCoeff n j x := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    have hmono : StrictMonoOn (gapCoeff (n + 1) (j + 1)) (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · intro s hs
        exact (gapCoeff_deriv_succ n j (by have := mem_Ici.mp hs; linarith : -1 < s)).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        have hs' : 0 < s := hs
        rw [(gapCoeff_deriv_succ n j (by linarith : -1 < s)).deriv]
        have hj' : j ≤ n := by omega
        have hjnonneg : 0 ≤ gapCoeff n j s := by
          by_cases h : j = 0
          · simp [h]
          · exact (ih j s (Nat.pos_of_ne_zero h) hj' hs').le
        have hn : 0 < (n : ℝ) + 1 := by positivity
        by_cases ht : j = n
        · have hlog : 0 < Real.log (1 + s) := Real.log_pos (by linarith)
          subst j
          rw [gapCoeff_above n (n + 1) s (by omega), mul_zero, zero_add, ite_eq_left rfl]
          exact add_pos_of_nonneg_of_pos hjnonneg (by positivity)
        · have hlow := ih (j + 1) s (by omega) (by omega) hs'
          rw [ite_eq_right (Ne.symm ht), add_zero]
          exact add_pos_of_pos_of_nonneg (mul_pos hn hlow) hjnonneg
    simpa [gapCoeff] using hmono (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) hx.le hx

private theorem real_gap_coeff_neg_side (n j : ℕ) (x : ℝ)
    (hj₀ : 0 < j) (hj : j ≤ n) (hx₁ : -1 < x) (hx₀ : x < 0) :
    0 < ((-1 : ℝ) ^ (n + 1)) * gapCoeff n j x := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    have hsgn : (-1 : ℝ) ^ (n + 1 + 1) = (-1) ^ n := by
      rw [pow_succ, pow_succ]
      ring
    rw [hsgn]
    have hanti : StrictAntiOn (fun s => (-1 : ℝ) ^ n * gapCoeff (n + 1) (j + 1) s)
        (Ioc (-1) 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc (-1) 0)
      · intro s hs
        exact ((gapCoeff_deriv_succ n j hs.1).const_mul _).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ioc] at hs
        rw [((gapCoeff_deriv_succ n j hs.1).const_mul ((-1 : ℝ) ^ n)).deriv]
        have hj' : j ≤ n := by omega
        have hs₁ : -1 < s := hs.1
        have hs₀ : s < 0 := hs.2
        have hn : 0 < (n : ℝ) + 1 := by positivity
        have hsign : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ, mul_neg_one]
        have hjnonpos : (-1 : ℝ) ^ n * gapCoeff n j s ≤ 0 := by
          by_cases h : j = 0
          · simp [h]
          · have hp := ih j s (Nat.pos_of_ne_zero h) hj' hs₁ hs₀
            rw [hsign, neg_mul] at hp
            linarith
        by_cases ht : j = n
        · subst j
          rw [gapCoeff_above n (n + 1) s (by omega), mul_zero, zero_add, ite_eq_left rfl, mul_add]
          refine add_neg_of_nonpos_of_neg hjnonpos ?_
          have hlog : Real.log (1 + s) < 0 := Real.log_neg (by linarith) (by linarith)
          have hpow : (-1 : ℝ) ^ n * Real.log (1 + s) ^ (n + 1) =
              -((-Real.log (1 + s)) ^ (n + 1)) := by
            rw [← neg_one_mul (Real.log (1 + s)), mul_pow, hsign]
            ring
          rw [show (-1 : ℝ) ^ n * ((1 + s) ^ n * Real.log (1 + s) ^ (n + 1) / (n ! : ℝ)) =
              (1 + s) ^ n * ((-1 : ℝ) ^ n * Real.log (1 + s) ^ (n + 1)) / (n ! : ℝ) by ring,
            hpow]
          exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (by linarith) _)
            (neg_neg_of_pos (pow_pos (neg_pos.mpr hlog) _))) (by positivity)
        · have hlow := ih (j + 1) s (by omega) (by omega) hs₁ hs₀
          rw [hsign, neg_mul] at hlow
          rw [ite_eq_right (Ne.symm ht), add_zero, mul_add, mul_left_comm]
          exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hn (by linarith)) hjnonpos
    simpa [gapCoeff] using hanti (show x ∈ Set.Ioc (-1) 0 from ⟨hx₁, hx₀.le⟩)
      (show (0 : ℝ) ∈ Set.Ioc (-1) 0 from ⟨by norm_num, le_rfl⟩) hx₀

private theorem real_gap_coeff_odd (n j : ℕ) (x : ℝ) (hn : Odd n)
    (hj₀ : 0 < j) (hj : j ≤ n) (hx : -1 < x) (hx₀ : x ≠ 0) :
    0 < gapCoeff n j x := by
  obtain h | h := lt_or_gt_of_ne hx₀
  · simpa [(hn.add_odd odd_one).neg_one_pow] using real_gap_coeff_neg_side n j x hj₀ hj hx h
  · exact real_gap_coeff_pos n j x hj₀ hj h

end

end RealCoefficientSigns

section FiniteExponentials

open Finset Polynomial ArchimedeanClass Filter
open scoped Nat Topology

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem pos_of_stdPart_pos {u : F} (h : 0 < stdPart u) : 0 < u :=
  lt_of_not_ge fun h' => (not_lt_of_ge (stdPart_nonpos h')) h

private theorem finite_nat_div {u : F} (hu : 0 ≤ mk u) (m : ℕ) :
    0 ≤ mk (u / (m : F)) := by
  rw [mk_div]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simpa [mk_natCast hm] using hu

private theorem finite_truncExp (n : ℕ) {u : F} (hu : 0 ≤ mk u) :
    0 ≤ mk (truncExp n u) := by
  induction n with
  | zero => simp [truncExp]
  | succ n ih =>
    rw [truncExp, sum_range_succ]
    apply (le_min ih ?_).trans (min_le_mk_add _ _)
    exact finite_nat_div (by rw [mk_pow]; exact nsmul_nonneg hu _) _

private theorem stdPart_pow_finite {u : F} (hu : 0 ≤ mk u) (m : ℕ) :
    stdPart (u ^ m) = stdPart u ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, stdPart_mul (by rw [mk_pow]; exact nsmul_nonneg hu _) hu, ih]

private theorem stdPart_nat_div {u : F} (hu : 0 ≤ mk u) (m : ℕ) :
    stdPart (u / (m : F)) = stdPart u / (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [stdPart_div hu (by simp [mk_natCast hm]), stdPart_natCast]

private theorem stdPart_truncExp (n : ℕ) {u : F} (hu : 0 ≤ mk u) :
    stdPart (truncExp n u) = truncExp n (stdPart u) := by
  induction n with
  | zero => simp [truncExp]
  | succ n ih =>
    simp only [truncExp, sum_range_succ (n := n + 1)]
    change stdPart (truncExp n u + u ^ (n + 1) / ((n + 1)! : F)) =
      truncExp n (stdPart u) + stdPart u ^ (n + 1) / ((n + 1)! : ℝ)
    rw [stdPart_add (finite_truncExp n hu)
      (finite_nat_div (by rw [mk_pow]; exact nsmul_nonneg hu _) _), ih,
      stdPart_nat_div (by rw [mk_pow]; exact nsmul_nonneg hu _), stdPart_pow_finite hu]

private theorem truncExp_tendsto_pow (n : ℕ) (hn : 0 < n) (a : ℝ) :
    Tendsto (fun m : ℕ => truncExp n (a / (m : ℝ)) ^ m) atTop (𝓝 (Real.exp a)) := by
  let slope : ℝ → ℝ := fun u => ∑ k ∈ range n, u ^ k / ((k + 1)! : ℝ)
  have hfactor (u : ℝ) : truncExp n u = 1 + u * slope u := by
    rw [truncExp, sum_range_succ', add_comm, mul_sum]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    congr 1
    exact sum_congr rfl fun k _ => by rw [pow_succ]; ring
  have hcont : Continuous slope := continuous_finsetSum _ fun k _ =>
    (continuous_id.pow k).div_const _
  have hzero : slope 0 = 1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [slope, hd, sum_range_succ']
  have hsmall : Tendsto (fun m : ℕ => a / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat a
  simp_rw [hfactor]
  apply Real.tendsto_one_add_pow_exp_of_tendsto
  have hlim : Tendsto (fun m : ℕ => a * slope (a / (m : ℝ))) atTop (𝓝 a) := by
    simpa [Function.comp_def, hzero] using (hcont.continuousAt.tendsto.comp hsmall).const_mul a
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]

private theorem truncExp_small_pos (n : ℕ) (a : ℝ) :
    ∀ᶠ m : ℕ in atTop, 0 < truncExp n (a / (m : ℝ)) := by
  have hcont : Continuous (fun u : ℝ => truncExp n u) :=
    continuous_finsetSum _ fun k _ => (continuous_id.pow k).div_const _
  have hlim : Tendsto (fun m : ℕ => truncExp n (a / (m : ℝ))) atTop (𝓝 1) := by
    simpa only [truncExp_zero, Function.comp_def] using hcont.continuousAt.tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat a)
  exact hlim.eventually_const_lt zero_lt_one

private theorem exp_ge_truncExp_pow (e : FieldExponential F) {n : ℕ}
    (lower : ∀ z, truncExp n z ≤ e.exp z)
    (u : F) {m : ℕ} (hm : m ≠ 0) (ht : 0 ≤ truncExp n (u / (m : F))) :
    truncExp n (u / (m : F)) ^ m ≤ e.exp u := by
  have h := pow_le_pow_left₀ ht (lower (u / (m : F))) m
  rw [← e.nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)] at h
  exact h

private theorem finite_exp_of_finite (e : FieldExponential F) {n : ℕ}
    (lower : ∀ z, truncExp n z ≤ e.exp z) {u : F} (hu : 0 ≤ mk u) :
    0 ≤ mk (e.exp u) := by
  have hnu : 0 ≤ mk (-u) := by simpa using hu
  obtain ⟨m, hm, hmpos⟩ := ((eventually_ne_atTop (0 : ℕ)).and
    (truncExp_small_pos n (stdPart (-u)))).exists
  let A := truncExp n ((-u) / (m : F))
  have hfA : 0 ≤ mk A := finite_truncExp n (finite_nat_div hnu m)
  have hsA : 0 < stdPart A := by
    dsimp [A]
    rwa [stdPart_truncExp n (finite_nat_div hnu m), stdPart_nat_div hnu]
  have hA := pos_of_stdPart_pos hsA
  have hAeq : mk A = 0 := by
    by_contra h
    exact hsA.ne' (stdPart_eq_zero.mpr h)
  have hbound : A ^ m ≤ e.exp (-u) := exp_ge_truncExp_pow e lower (-u) hm hA.le
  have hupper : e.exp u ≤ (A ^ m)⁻¹ := by
    rw [e.neg] at hbound
    simpa using (inv_le_inv₀ (inv_pos.mpr (e.positive u)) (pow_pos hA m)).2 hbound
  have hmA : mk ((A ^ m)⁻¹) = 0 := by rw [mk_inv, mk_pow, hAeq, smul_zero, neg_zero]
  rw [← hmA]
  exact mk_antitoneOn (e.positive u).le (inv_nonneg.mpr (pow_nonneg hA.le _)) hupper

private theorem real_exp_le_stdPart_exp (e : FieldExponential F) {n : ℕ} (hn : 0 < n)
    (lower : ∀ z, truncExp n z ≤ e.exp z) {u : F} (hu : 0 ≤ mk u) :
    Real.exp (stdPart u) ≤ stdPart (e.exp u) := by
  apply le_of_tendsto (truncExp_tendsto_pow n hn (stdPart u))
  filter_upwards [eventually_ne_atTop (0 : ℕ), truncExp_small_pos n (stdPart u)] with m hm hmp
  have hf : 0 ≤ mk (u / (m : F)) := finite_nat_div hu m
  have hA : 0 < stdPart (truncExp n (u / (m : F))) := by
    rwa [stdPart_truncExp n hf, stdPart_nat_div hu]
  have hf' := finite_truncExp n hf
  have h := stdPart_monotoneOn (a := truncExp n (u / (m : F)) ^ m)
    (b := e.exp u) (by
      change 0 ≤ mk (truncExp n (u / (m : F)) ^ m)
      rw [mk_pow]
      exact nsmul_nonneg hf' _)
    (finite_exp_of_finite e lower hu)
    (exp_ge_truncExp_pow e lower u hm (pos_of_stdPart_pos hA).le)
  simpa only [stdPart_pow_finite hf', stdPart_truncExp n hf, stdPart_nat_div hu] using h

private theorem stdPart_exp (e : FieldExponential F) {n : ℕ} (hn : 0 < n)
    (lower : ∀ z, truncExp n z ≤ e.exp z) {u : F} (hu : 0 ≤ mk u) :
    stdPart (e.exp u) = Real.exp (stdPart u) := by
  have h := real_exp_le_stdPart_exp e hn lower hu
  have h' := real_exp_le_stdPart_exp e hn lower (u := -u) (by simpa using hu)
  rw [stdPart_neg, Real.exp_neg, e.neg, stdPart_inv] at h'
  exact le_antisymm ((inv_le_inv₀ (Real.exp_pos _) ((Real.exp_pos _).trans_le h)).1 h') h

end

end FiniteExponentials

section FiniteCoefficientComparison

open Finset Polynomial ArchimedeanClass
open scoped Nat

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private def risingPoly (n : ℕ) (t : F) : F[X] :=
  ∑ k ∈ range (n + 1), C (t ^ k / (k ! : F)) * ascPochhammer F k

private def normGapPoly (n : ℕ) (z t : F) : F[X] :=
  (∑ k ∈ range (n + 1), monomial k (z ^ k / (k ! : F))) - risingPoly n t

private theorem normGapPoly_eval (n : ℕ) (z t w : F) :
    (normGapPoly n z t).eval w = truncExp n (w * z) - truncRising n w t := by
  simp only [normGapPoly, risingPoly, truncExp, truncRising, rising, eval_sub, eval_finsetSum,
    eval_monomial, eval_mul, eval_C, mul_pow]
  congr 1
  all_goals
    apply sum_congr rfl
    intro k hk
    ring

private theorem normGapPoly_real_eq (n : ℕ) (z : ℝ) :
    gapPoly n (Real.exp z - 1) =
      C (Real.exp z ^ n) * normGapPoly n z (1 - Real.exp (-z)) := by
  apply Polynomial.funext
  intro w
  simp only [eval_gapPoly, add_sub_cancel, eval_mul, eval_C, normGapPoly_eval]
  rw [Real.log_exp, Real.exp_neg,
    scaled_shifted_identity n w (Real.exp z) (Real.exp_pos _).ne']
  ring

private theorem normGapPoly_coeff_real_pos (n j : ℕ) (hn : Odd n) (hj : 0 < j) (hjn : j ≤ n)
    {z : ℝ} (hz : z ≠ 0) :
    0 < (normGapPoly n z (1 - Real.exp (-z))).coeff j := by
  have h := real_gap_coeff_odd n j (Real.exp z - 1) hn hj hjn
    (by have := Real.exp_pos z; linarith)
    (sub_ne_zero.mpr fun h => hz (Real.exp_injective (h.trans Real.exp_zero.symm)))
  rw [gapCoeff, normGapPoly_real_eq, coeff_C_mul] at h
  exact pos_of_mul_pos_right h (pow_nonneg (Real.exp_pos _).le _)

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem coeff_ascPochhammer_cast (k j : ℕ) :
    (ascPochhammer F k).coeff j = ((ascPochhammer ℕ k).coeff j : F) := by
  rw [← ascPochhammer_map (Nat.castRingHom F), coeff_map]
  rfl

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem normGapPoly_coeff (n j : ℕ) (z t : F) :
    (normGapPoly n z t).coeff j = (if j ≤ n then z ^ j / (j ! : F) else 0) -
      ∑ k ∈ range (n + 1), t ^ k / (k ! : F) * ((ascPochhammer ℕ k).coeff j : F) := by
  classical
  simp only [normGapPoly, risingPoly, coeff_sub, finsetSum_coeff, coeff_C_mul,
    coeff_ascPochhammer_cast, coeff_monomial]
  simp only [sum_ite_eq', mem_range, Nat.lt_succ_iff]

private theorem normGapPoly_coeff_zero (n : ℕ) (z t : F) : (normGapPoly n z t).coeff 0 = 0 := by
  rw [normGapPoly_coeff, sum_range_succ']
  simp [coeff_zero_eq_eval_zero]

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem normGapPoly_coeff_above (n j : ℕ) (z t : F) (hj : n < j) :
    (normGapPoly n z t).coeff j = 0 := by
  rw [normGapPoly_coeff, ite_eq_right (not_le.mpr hj)]
  have h : ∑ k ∈ range (n + 1), t ^ k / (k ! : F) * ((ascPochhammer ℕ k).coeff j : F) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hkj : k < j := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hk)) hj
    rw [coeff_eq_zero_of_natDegree_lt (by rwa [ascPochhammer_natDegree]), Nat.cast_zero, mul_zero]
  rw [h, sub_zero]

private theorem normGapPoly_eval_pos (n : ℕ) (z t w : F) (hn : 0 < n) (hw : 0 < w)
    (hcoeff : ∀ j, 0 < j → j ≤ n → 0 < (normGapPoly n z t).coeff j) :
    truncRising n w t < truncExp n (w * z) := by
  let p := normGapPoly n z t
  have hle : p.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr
    fun j hj => normGapPoly_coeff_above n j z t hj
  have hp : 0 < p.eval w := by
    have hrepr := p.as_sum_range' (n + 1) (Nat.lt_succ_of_le hle)
    rw [hrepr, eval_finsetSum]
    simp only [eval_monomial]
    refine sum_pos' (fun j hj => ?_) ⟨1, mem_range.mpr (by omega), ?_⟩
    · by_cases h : j = 0
      · subst j
        simp [p, normGapPoly_coeff_zero]
      · exact (mul_pos (hcoeff j (Nat.pos_of_ne_zero h) (Nat.le_of_lt_succ (mem_range.mp hj)))
          (pow_pos hw j)).le
    · exact mul_pos (hcoeff 1 Nat.one_pos hn) (pow_pos hw 1)
  exact sub_pos.mp (by simpa only [p, normGapPoly_eval] using hp)

private theorem finite_sum {ι : Type*} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, 0 ≤ mk (f i)) : 0 ≤ mk (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (le_min (hf i (mem_insert_self _ _))
      (ih fun j hj => hf j (mem_insert_of_mem hj))).trans (min_le_mk_add _ _)

private theorem stdPart_sum_finite {ι : Type*} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, 0 ≤ mk (f i)) :
    stdPart (∑ i ∈ s, f i) = ∑ i ∈ s, stdPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs j hj := hf j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, stdPart_add (hf i (mem_insert_self _ _))
      (finite_sum s f hs), ih hs]

private theorem stdPart_normGapPoly_coeff (n j : ℕ) {z t : F} (hz : 0 ≤ mk z) (ht : 0 ≤ mk t) :
    stdPart ((normGapPoly n z t).coeff j) =
      (normGapPoly n (stdPart z) (stdPart t)).coeff j := by
  rw [normGapPoly_coeff, normGapPoly_coeff]
  have ht' (k : ℕ) : 0 ≤ mk (t ^ k / (k ! : F)) :=
    finite_nat_div (by rw [mk_pow]; exact nsmul_nonneg ht _) _
  have hf (k : ℕ) : 0 ≤ mk (t ^ k / (k ! : F) * ((ascPochhammer ℕ k).coeff j : F)) := by
    rw [mk_mul]
    exact add_nonneg (ht' k) (mk_natCast_nonneg _)
  have hs (k : ℕ) : stdPart (t ^ k / (k ! : F) * ((ascPochhammer ℕ k).coeff j : F)) =
      stdPart t ^ k / (k ! : ℝ) * ((ascPochhammer ℕ k).coeff j : ℝ) := by
    rw [stdPart_mul (ht' k) (mk_natCast_nonneg _), stdPart_nat_div (by
      rw [mk_pow]; exact nsmul_nonneg ht _), stdPart_pow_finite ht, stdPart_natCast]
  have hz' : 0 ≤ mk (z ^ j / (j ! : F)) :=
    finite_nat_div (by rw [mk_pow]; exact nsmul_nonneg hz _) _
  have hsum := finite_sum (range (n + 1))
    (fun k => t ^ k / (k ! : F) * ((ascPochhammer ℕ k).coeff j : F)) (fun k _ => hf k)
  have hleft : 0 ≤ ArchimedeanClass.mk (if j ≤ n then z ^ j / (j ! : F) else 0) := by
    split_ifs
    · exact hz'
    · simp
  rw [stdPart_sub hleft hsum, stdPart_sum_finite _ _ (fun k _ => hf k)]
  simp only [hs]
  split_ifs
  · rw [stdPart_nat_div (by rw [mk_pow]; exact nsmul_nonneg hz _), stdPart_pow_finite hz]
  · simp

private theorem finite_noninfinitesimal_gap (e : FieldExponential F) {n : ℕ} (hn : Odd n)
    (lower : ∀ z, truncExp n z ≤ e.exp z) {z w : F} (hz : mk z = 0) (hw : 0 < w) :
    truncRising n w (1 - e.exp (-z)) < truncExp n (w * z) := by
  have hn' : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  have he := finite_exp_of_finite e lower (u := -z) (by simp [hz])
  have ht : 0 ≤ ArchimedeanClass.mk ((1 : F) - e.exp (-z)) := by
    rw [sub_eq_add_neg]
    exact (le_min (by simp) (by simpa using he)).trans (min_le_mk_add _ _)
  have hst : stdPart (1 - e.exp (-z)) = 1 - Real.exp (-stdPart z) := by
    rw [stdPart_sub (by simp) he, stdPart_one, stdPart_exp e hn' lower (by simp [hz]), stdPart_neg]
  apply normGapPoly_eval_pos n z _ w hn' hw
  intro j hj hjn
  apply pos_of_stdPart_pos
  rw [stdPart_normGapPoly_coeff n j hz.ge ht, hst]
  exact normGapPoly_coeff_real_pos n j hn hj hjn (mt stdPart_eq_zero.mp (by simp [hz]))

end

end FiniteCoefficientComparison

section InfiniteArguments

open Finset Polynomial ArchimedeanClass
open scoped Nat

noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem odd_pos {n : ℕ} (h : Odd n) : 0 < n := Odd.pos h

private theorem risingCoeff_pos (n j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    0 < (ascPochhammer ℕ n).coeff j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    by_cases hn : n = 0
    · subst n
      have : j = 0 := by omega
      subst j
      simp
    · rw [ascPochhammer_succ_right, add_comm (X : ℕ[X]), mul_add, coeff_add,
        ← C_eq_natCast, coeff_mul_C,
        coeff_mul_X]
      by_cases h : j = n
      · exact Nat.add_pos_right _ (ih j (Nat.pos_of_ne_zero (h.trans_ne hn)) h.le)
      · exact Nat.add_pos_left (Nat.mul_pos (ih (j + 1) (by omega) (by omega)) (Nat.pos_of_ne_zero hn)) _

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem pow_div_pow (a b : F) (_hb : b ≠ 0) (n k : ℕ) (hk : k ≤ n) :
    a ^ k / b ^ n = (a / b) ^ k * b⁻¹ ^ (n - k) := by
  rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← inv_pow, ← inv_pow, ← pow_add,
    Nat.add_sub_of_le hk]

private theorem positive_infinite_gap (e : FieldExponential F) {n : ℕ} (hn : Odd n)
    {z w : F} (hz₀ : 0 < z) (hz : mk z < 0) (hw : 0 < w) :
    truncRising n w (1 - e.exp (-z)) < truncExp n (w * z) := by
  let t := 1 - e.exp (-z)
  have ht₀ : 0 < t := by
    dsimp [t]
    have h := e.strictMono (neg_neg_of_pos hz₀)
    simpa only [e.zero, sub_pos] using h
  have ht₁ : t < 1 := by dsimp [t]; linarith [e.positive (-z)]
  have ht : 0 ≤ mk t := by
    have h := mk_le_mk_of_abs (show |t| ≤ |(1 : F)| by simpa [abs_of_pos ht₀] using ht₁.le)
    simpa using h
  apply normGapPoly_eval_pos n z t w (odd_pos hn) hw
  intro j hj hjn
  rw [normGapPoly_coeff, ite_eq_left hjn, sub_pos]
  have hsum : 0 ≤ mk (∑ k ∈ range (n + 1),
      t ^ k / (k ! : F) * ((ascPochhammer ℕ k).coeff j : F)) := by
    apply finite_sum
    intro k hk
    rw [mk_mul]
    exact add_nonneg (finite_nat_div (by rw [mk_pow]; exact nsmul_nonneg ht _) _)
      (mk_natCast_nonneg _)
  have hbig : mk (z ^ j / (j ! : F)) < 0 := by
    rw [mk_div, mk_natCast (Nat.factorial_ne_zero _), sub_zero, mk_pow]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [succ_nsmul]
    exact (add_le_add_left (nsmul_nonpos hz.le j) _).trans_lt (by simpa using hz)
  apply lt_of_mk_lt_mk_of_nonneg (hbig.trans_le hsum)
  positivity

private theorem truncExp_ge_one_add (n : ℕ) (hn : 0 < n) {s : F} (hs : 0 ≤ s) :
    1 + s ≤ truncExp n s := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      rw [truncExp_one]
    · have he : truncExp (n + 1) s = truncExp n s + s ^ (n + 1) / ((n + 1)! : F) :=
        sum_range_succ _ (n + 1)
      rw [he]
      exact (ih (Nat.pos_of_ne_zero h)).trans (le_add_of_nonneg_right (by positivity))
end
end InfiniteArguments

end D5.S3.Analysis.KovalyovOddBernoulli
