/- GID: D5/S3/Zeros/PochhammerDeformation/ProductIdentity
   generality: G
   mirror-B: D5/B/S3/Zeros/PochhammerDeformation/ProductIdentity
   mirror-E: none(waiver:general-theorems-no-computational-artifact)
   anchors: []
   utility: none
   digest: Weighted derivative product formula for the Pochhammer transform. -/

import D5.S3.Zeros.PochhammerDeformation.LinearFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Zeros.PochhammerDeformation.ProductIdentity

open Polynomial QuadraticInterval
open scoped BigOperators Nat

local notation "D[" k "]" => ((Polynomial.derivative : ℝ[X] → ℝ[X])^[k])

/-- The coefficient of the product of the two `k`th derivatives. -/
def weight (a : ℝ) (k : ℕ) : ℝ :=
  ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval a)⁻¹

private def B : ℝ[X] := X * (1 + X)

private def T (a : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C a * X * P + B * P.derivative

private def term (a : ℝ) (P Q : ℝ[X]) (k : ℕ) : ℝ[X] :=
  C (weight a k) * B ^ k * D[k] P * D[k] Q

/-- The weighted derivative product. Every index above `Q.natDegree` vanishes. -/
def star (a : ℝ) (P Q : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (Q.natDegree + 1),
    C (weight a k) * (X * (1 + X)) ^ k * D[k] P * D[k] Q

/-- The sum can also stop at the smaller of the two natural degrees. -/
theorem star_eq_sum_min (a : ℝ) (P Q : ℝ[X]) :
    star a P Q = ∑ k ∈ Finset.range (min P.natDegree Q.natDegree + 1),
      C (weight a k) * (X * (1 + X)) ^ k * D[k] P * D[k] Q := by
  classical
  unfold star
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right _ _)))
  intro k hk hkmin
  have hkQ := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hkP : P.natDegree < k := by
    by_contra h
    exact hkmin (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min (Nat.le_of_not_gt h) hkQ)))
  rw [iterate_derivative_eq_zero hkP, mul_zero, zero_mul]

private theorem derivative_iterate (k : ℕ) (P : ℝ[X]) :
    (D[k] P).derivative = D[k + 1] P :=
  (Function.iterate_succ_apply' _ _ _).symm

private theorem B_second_derivative : B.derivative.derivative = 2 := by
  simp [B, derivative_mul]
  ring

private theorem weight_succ_mul (a : ℝ) (ha : 0 < a) (k : ℕ) :
    weight a (k + 1) * (((k : ℝ) + 1) * (a + k)) = weight a k := by
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hpoch := (ascPochhammer_pos k a ha).ne'
  have hsucc : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsum : a + (k : ℝ) ≠ 0 := by positivity
  simp only [weight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ascPochhammer_succ_eval]
  field_simp [hfac, hpoch, hsucc, hsum]

-- At derivative order zero, the formula is the definition of T.
private theorem iterate_T_succ (a : ℝ) (P : ℝ[X]) (k : ℕ) :
    D[k + 1] (T a P) =
      B * D[k + 2] P + (C a * X + ((k : ℝ[X]) + 1) * B.derivative) * D[k + 1] P +
        C (((k : ℝ) + 1) * (a + k)) * D[k] P := by
  induction k with
  | zero =>
    rw [← derivative_iterate 0 (T a P)]
    simp only [Function.iterate_zero_apply, T, derivative_add, derivative_mul, derivative_C,
      derivative_X, zero_mul, zero_add, mul_one, ← derivative_iterate 1 P,
      Function.iterate_one, Nat.cast_zero, add_zero, one_mul]
    ring
  | succ k ih =>
    rw [← derivative_iterate (k + 1) (T a P), ih]
    simp only [derivative_mul, derivative_C, derivative_X, derivative_natCast,
      derivative_one, zero_mul, mul_zero, zero_add, add_zero, mul_one, derivative_iterate,
      B_second_derivative, Nat.cast_succ, map_mul, map_add, map_one, C_eq_natCast]
    ring

private theorem B_mul_derivative_pow (k : ℕ) :
    B * (B ^ k).derivative = (k : ℝ[X]) * B ^ k * B.derivative := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_pow_succ, pow_succ]
    simp only [map_add, map_one, C_eq_natCast, Nat.cast_succ]
    ring

private theorem T_mul_pow (a w : ℝ) (P Q : ℝ[X]) (k : ℕ) :
    T a (C w * B ^ k * P * Q) =
      C w * B ^ k * ((B * P.derivative + (C a * X + (k : ℝ[X]) * B.derivative) * P) * Q) +
        C w * B ^ (k + 1) * P * Q.derivative := by
  calc
    _ = C w * (B * (B ^ k).derivative * P * Q +
        B ^ k * (C a * X * P * Q + B * P.derivative * Q + B * P * Q.derivative)) := by
      simp only [T, derivative_mul, derivative_C, zero_mul, zero_add]
      ring
    _ = _ := by rw [B_mul_derivative_pow, pow_succ]; ring

-- The derivative on Q in term k cancels the lower derivative on P in term k+1.
private def boundary (a : ℝ) (P Q : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 0
  | k + 1 => C (weight a k) * B ^ (k + 1) * D[k] P * D[k + 1] Q

private theorem T_term (a : ℝ) (ha : 0 < a) (P Q : ℝ[X]) (k : ℕ) :
    T a (term a P Q k) + boundary a P Q k =
      term a (T a P) Q k + boundary a P Q (k + 1) := by
  change T a (C (weight a k) * B ^ k * D[k] P * D[k] Q) + boundary a P Q k = _
  rw [T_mul_pow]
  simp only [derivative_iterate]
  cases k with
  | zero => simp [boundary, term, T, add_comm, mul_assoc]
  | succ k =>
    have hw : C (weight a (k + 1)) * C (((k : ℝ) + 1) * (a + k)) = C (weight a k) := by
      rw [← map_mul, weight_succ_mul a ha]
    simp only [term, boundary, iterate_T_succ, Nat.cast_succ, pow_succ]
    linear_combination (-(B ^ k * B * D[k] P * D[k + 1] Q)) * hw

private theorem T_add (a : ℝ) (P Q : ℝ[X]) :
    T a (P + Q) = T a P + T a Q := by
  simp only [T, derivative_add, mul_add]
  ring

private theorem T_sum (a : ℝ) (ha : 0 < a) (P Q : ℝ[X]) (N : ℕ) :
    T a (∑ k ∈ Finset.range N, term a P Q k) =
      (∑ k ∈ Finset.range N, term a (T a P) Q k) + boundary a P Q N := by
  induction N with
  | zero => simp [T, boundary]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, T_add, ih]
    rw [add_assoc, add_comm (boundary a P Q N), T_term a ha, ← add_assoc]

private theorem T_star (a : ℝ) (ha : 0 < a) (P Q : ℝ[X]) :
    T a (star a P Q) = star a (T a P) Q := by
  change T a (∑ k ∈ Finset.range (Q.natDegree + 1), term a P Q k) =
    ∑ k ∈ Finset.range (Q.natDegree + 1), term a (T a P) Q k
  rw [T_sum a ha]
  have hQ : D[Q.natDegree + 1] Q = 0 := iterate_derivative_eq_zero (Nat.lt_succ_self _)
  simp [boundary, hQ]

private theorem star_add (a : ℝ) (P R Q : ℝ[X]) :
    star a (P + R) Q = star a P Q + star a R Q := by
  have hadd (k : ℕ) : D[k] (P + R) = D[k] P + D[k] R := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← derivative_iterate k, ih, derivative_add, derivative_iterate,
        derivative_iterate]
  simp only [star, hadd, mul_add, add_mul, Finset.sum_add_distrib]

private theorem star_C (a c : ℝ) (Q : ℝ[X]) : star a (C c) Q = C c * Q := by
  classical
  unfold star
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · simp [weight, ascPochhammer_zero]
  · intro k _ hk
    rw [iterate_derivative_C (Nat.pos_of_ne_zero hk), mul_zero, zero_mul]

private theorem lOp_C (a : ℝ) (ha : 0 < a) (c : ℝ) : lOp a (C c) = C c := by
  have hone : lOp a (1 : ℝ[X]) = 1 := by
    simpa [ascPochhammer_zero, descPochhammer_zero] using lOp_definition a ha 0
  simpa only [smul_eq_C_mul, mul_one] using
    ((lOp a).map_smul c (1 : ℝ[X])).trans (congrArg (c • ·) hone)

private theorem lOp_X_mul (a : ℝ) (ha : 0 < a) (f : ℝ[X]) :
    lOp a (X * f) = T a (lOp a f) := by
  have hinv : C a * C a⁻¹ = (1 : ℝ[X]) := by
    rw [← map_mul, mul_inv_cancel₀ ha.ne', map_one]
  have hscale (p : ℝ[X]) : lOp a (C a * p) = C a * lOp a p := by
    simp only [← smul_eq_C_mul, map_smul]
  calc
    _ = lOp a (C a * ((C a⁻¹ * X + C 0) * f)) := by
      simp only [map_zero, add_zero, ← mul_assoc, hinv, one_mul]
    _ = _ := by
      rw [hscale, LinearFactor.lOp_linear_factor a 0 ha]
      simp only [T, B, map_zero, add_zero, mul_add, ← mul_assoc, hinv, one_mul]

/-- The Newton Pochhammer image of a product is its weighted derivative product. -/
theorem lOp_mul (a : ℝ) (ha : 0 < a) (f g : ℝ[X]) :
    lOp a (f * g) = star a (lOp a f) (lOp a g) := by
  induction f using Polynomial.induction_on with
  | C c => simp only [lOp_C a ha, star_C, ← smul_eq_C_mul, map_smul]
  | add f₁ f₂ ih₁ ih₂ => simp only [add_mul, map_add, star_add, ih₁, ih₂]
  | monomial n c ih =>
    have h : C c * X ^ (n + 1) = X * (C c * X ^ n) := by rw [pow_succ]; ring
    rw [h, mul_assoc X (C c * X ^ n) g, lOp_X_mul a ha, lOp_X_mul a ha, ih, T_star a ha]

end D5.S3.Zeros.PochhammerDeformation.ProductIdentity
