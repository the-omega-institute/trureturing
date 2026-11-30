/- GID: D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights
   mirror-E: none(waiver:exact-reference-coefficient-recurrence)
   anchors: []
   utility: none
   digest: Shifted Jacobi weights and the explicit recurrence for reference polynomials. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reference weights for continuous Narayana Jacobi tails

Vertices start at zero, and the weight of the edge from `h - 1` to `h` has index `h`.
The reference is the unshifted Jacobi sequence below parameter one, and the constant
sequence one thereafter. The polynomial recurrence uses the explicit coefficients from
Zeng's *Continuous Narayana Interpolations*, Lemma 3.1, with the endpoint at zero
evaluated directly.
-/

set_option autoImplicit false

noncomputable section

open Polynomial

namespace D5.S3.Combinatorics.Hankel.ContinuousNarayana

/-- The Jacobi edge weight at index `h`. The separate first edge includes the value at
parameter zero. Index zero is unused. -/
def rho (θ : ℝ) (h : ℕ) : ℝ :=
  if h = 1 then 2 / (1 + θ)
  else (h : ℝ) * ((h : ℝ) + 2 * θ - 1) / (((h : ℝ) + θ - 1) * ((h : ℝ) + θ))

/-- Deleting the first `r` vertices shifts positive edge indices by `r`. -/
def tailRho (θ : ℝ) (r h : ℕ) : ℝ := rho θ (r + h)

/-- The leading reference's edge weights. -/
def referenceRho (θ : ℝ) (h : ℕ) : ℝ := if θ < 1 then rho θ h else 1

@[simp] theorem rho_zero_one : rho 0 1 = 2 := by norm_num [rho]

@[simp] theorem rho_zero_add_two (n : ℕ) : rho 0 (n + 2) = 1 := by
  simp only [rho, ite_eq_right (show n + 2 ≠ 1 by omega), mul_zero, add_zero]
  rw [mul_comm, div_self]
  have h : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
  exact mul_ne_zero (by linarith) (by linarith)

/-- At positive parameter the rational expression holds also at the first edge. -/
theorem rho_succ_of_pos {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    rho θ (n + 1) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2 * θ) / ((θ + n) * (θ + n + 1)) := by
  cases n with
  | zero =>
    have h₁ : θ ≠ 0 := hθ.ne'
    have h₂ : 1 + θ ≠ 0 := by positivity
    have h₃ : θ + 1 ≠ 0 := by positivity
    simp only [rho, Nat.cast_zero, zero_add, add_zero, one_mul, ite_true]
    field_simp
    ring
  | succ n =>
    simp only [rho, ite_eq_right (show n.succ + 1 ≠ 1 by omega),
      Nat.cast_add, Nat.cast_one]
    ring_nf

private theorem rho_succ_eq_one_add {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    rho θ (n + 1) = 1 + θ * (1 - θ) / ((θ + n) * (θ + n + 1)) := by
  rw [rho_succ_of_pos hθ]
  have h₁ : θ + (n : ℝ) ≠ 0 := by positivity
  have h₂ : θ + (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Every actual edge at a nonnegative parameter has positive scalar weight. -/
theorem rho_pos {θ : ℝ} (hθ : 0 ≤ θ) {h : ℕ} (hh : 0 < h) : 0 < rho θ h := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  cases hθ.eq_or_lt with
  | inl h =>
    subst θ
    cases n <;> norm_num
  | inr h =>
    rw [rho_succ_of_pos h]
    positivity

/-- Positive-index weights are nonincreasing below one, including at zero. -/
theorem rho_antitone_of_le_one {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Antitone (fun n : ℕ => rho θ (n + 1)) := by
  apply antitone_nat_of_succ_le
  intro n
  cases hθ.eq_or_lt with
  | inl h =>
    subst θ
    cases n <;> norm_num
  | inr h =>
    rw [rho_succ_eq_one_add h, rho_succ_eq_one_add h]
    apply add_le_add_right
    apply div_le_div_of_nonneg_left (mul_nonneg h.le (sub_nonneg.mpr hθ₁)) (by positivity)
    simp only [Nat.cast_add, Nat.cast_one]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

/-- Above one the constant reference dominates every actual edge. -/
theorem rho_le_one {θ : ℝ} (hθ : 1 ≤ θ) {h : ℕ} (hh : 0 < h) : rho θ h ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  rw [rho_succ_eq_one_add (by linarith : 0 < θ)]
  have h : θ * (1 - θ) / ((θ + n) * (θ + n + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (sub_nonpos.mpr hθ)) (by positivity)
  linarith

theorem tailRho_pos {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {h : ℕ} (hh : 0 < h) :
    0 < tailRho θ r h :=
  rho_pos hθ (by omega)

/-- The reference is nonincreasing on the positive edge indices. -/
theorem referenceRho_antitone {θ : ℝ} (hθ : 0 ≤ θ) :
    Antitone (fun n : ℕ => referenceRho θ (n + 1)) := by
  by_cases h : θ < 1
  · simpa only [referenceRho, ite_eq_left h] using rho_antitone_of_le_one hθ h.le
  · intro m n _
    simp [referenceRho, h]

/-- Every shifted actual edge is bounded by the reference at the same index. -/
theorem tailRho_le_referenceRho {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {h : ℕ} (hh : 0 < h) :
    tailRho θ r h ≤ referenceRho θ h := by
  by_cases hθ₁ : θ < 1
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
    simpa only [referenceRho, ite_eq_left hθ₁, tailRho, Nat.add_assoc] using
      rho_antitone_of_le_one hθ hθ₁.le (show n ≤ r + n by omega)
  · simpa only [referenceRho, ite_eq_right hθ₁, tailRho] using
      rho_le_one (not_lt.mp hθ₁) (show 0 < r + h by omega)

/-- At a suffix starting at vertex `u`, an edge with index `e` uses the reference
index `e - u`. -/
theorem tailRho_le_referenceRho_sub {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {u e : ℕ}
    (hu : u < e) : tailRho θ r e ≤ referenceRho θ (e - u) := by
  have he : 0 < e := by omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show e - u ≠ 0 by omega)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  have h := referenceRho_antitone hθ (show i ≤ j by omega)
  apply (tailRho_le_referenceRho hθ r he).trans
  rw [hi, hj]
  exact h

/-- The scalar defect at an eligible edge of a suffix. -/
theorem referenceRho_sub_tailRho_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {u e : ℕ}
    (hu : u < e) : 0 ≤ referenceRho θ (e - u) - tailRho θ r e :=
  sub_nonneg.mpr (tailRho_le_referenceRho_sub hθ r hu)

private def normalizedRising (θ : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval θ / n.factorial

private theorem normalizedRising_pos {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    0 < normalizedRising θ n :=
  div_pos (ascPochhammer_pos n θ hθ) (Nat.cast_pos.mpr (Nat.factorial_pos n))

private theorem normalizedRising_succ (θ : ℝ) (n : ℕ) :
    normalizedRising θ (n + 1) = normalizedRising θ n * ((θ + n) / (n + 1)) := by
  rw [normalizedRising, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, normalizedRising]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The explicit reference coefficient `e(n,d)`. The positive-parameter rising-factorial
quotient is written using factorial-normalized factors. -/
def referenceCoeff (θ : ℝ) (n d : ℕ) : ℝ :=
  if d ≤ n then
    if θ = 0 then
      if d = 0 ∨ d = n then 1 else 0
    else if θ < 1 then
      normalizedRising θ d * normalizedRising θ (n - d) / normalizedRising θ n
    else 1
  else 0

theorem referenceCoeff_of_gt {θ : ℝ} {n d : ℕ} (hd : n < d) :
    referenceCoeff θ n d = 0 := by simp [referenceCoeff, not_le.mpr hd]

theorem referenceCoeff_at_zero (n d : ℕ) :
    referenceCoeff 0 n d = if d = 0 ∨ d = n then 1 else 0 := by
  by_cases h : d ≤ n
  · simp [referenceCoeff, h]
  · simp [referenceCoeff, h, show d ≠ 0 by omega, show d ≠ n by omega]

theorem referenceCoeff_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) (n d : ℕ) :
    referenceCoeff θ n d = if d ≤ n then 1 else 0 := by
  have hn : θ ≠ 0 := by linarith
  simp [referenceCoeff, hn, not_lt.mpr hθ]

private theorem referenceCoeff_of_pos {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    {n d : ℕ} (hd : d ≤ n) :
    referenceCoeff θ n d =
      normalizedRising θ d * normalizedRising θ (n - d) / normalizedRising θ n := by
  simp [referenceCoeff, hd, hθ.ne', hθ₁]

/-- The binomial and rising-factorial formula of Lemma 3.1 in the reference's middle case. -/
theorem referenceCoeff_eq_choose {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    {n d : ℕ} (hd : d ≤ n) :
    referenceCoeff θ n d = (n.choose d : ℝ) * (ascPochhammer ℝ d).eval θ *
      (ascPochhammer ℝ (n - d)).eval θ / (ascPochhammer ℝ n).eval θ := by
  rw [referenceCoeff_of_pos hθ hθ₁ hd, Nat.cast_choose ℝ hd]
  simp only [normalizedRising, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Every scalar in the reference polynomial is nonnegative for the stated parameter range. -/
theorem referenceCoeff_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (n d : ℕ) :
    0 ≤ referenceCoeff θ n d := by
  by_cases hd : d ≤ n
  · cases hθ.eq_or_lt with
    | inl h =>
      subst θ
      rw [referenceCoeff_at_zero]
      split <;> norm_num
    | inr h =>
      by_cases hθ₁ : θ < 1
      · rw [referenceCoeff_of_pos h hθ₁ hd]
        exact (div_pos (mul_pos (normalizedRising_pos h _) (normalizedRising_pos h _))
          (normalizedRising_pos h _)).le
      · simp [referenceCoeff_of_one_le (not_lt.mp hθ₁), hd]
  · rw [referenceCoeff_of_gt (not_le.mp hd)]

@[simp] theorem referenceCoeff_const {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    referenceCoeff θ n 0 = 1 := by
  cases hθ.eq_or_lt with
  | inl h => simp [← h, referenceCoeff_at_zero]
  | inr h =>
    by_cases hθ₁ : θ < 1
    · rw [referenceCoeff_of_pos h hθ₁ (Nat.zero_le n)]
      simp [show normalizedRising θ 0 = 1 by simp [normalizedRising],
        (normalizedRising_pos h n).ne']
    · simp [referenceCoeff_of_one_le (not_lt.mp hθ₁)]

@[simp] theorem referenceCoeff_top {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    referenceCoeff θ n n = 1 := by
  cases hθ.eq_or_lt with
  | inl h => simp [← h, referenceCoeff_at_zero]
  | inr h =>
    by_cases hθ₁ : θ < 1
    · rw [referenceCoeff_of_pos h hθ₁ (le_refl n)]
      simp [show normalizedRising θ 0 = 1 by simp [normalizedRising],
        (normalizedRising_pos h n).ne']
    · simp [referenceCoeff_of_one_le (not_lt.mp hθ₁)]

/-- The polynomial obtained from the explicit coefficients of the leading reference. -/
def referencePolynomial (θ : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ d ∈ Finset.range (n + 1), monomial d (referenceCoeff θ n d)

@[simp] theorem coeff_referencePolynomial (θ : ℝ) (n d : ℕ) :
    (referencePolynomial θ n).coeff d = referenceCoeff θ n d := by
  rw [referencePolynomial, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hd : d ≤ n
  · rw [Finset.sum_eq_single d]
    · simp
    · intro i _ hi
      simp [hi]
    · exact fun h => False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [referenceCoeff_of_gt (not_le.mp hd), Finset.sum_eq_zero]
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [show i ≠ d by omega]

@[simp] theorem referencePolynomial_zero {θ : ℝ} (hθ : 0 ≤ θ) :
    referencePolynomial θ 0 = 1 := by
  simp [referencePolynomial, hθ]

@[simp] theorem referencePolynomial_one {θ : ℝ} (hθ : 0 ≤ θ) :
    referencePolynomial θ 1 = 1 + X := by
  simp [referencePolynomial, Finset.sum_range_succ, hθ, ← C_mul_X_pow_eq_monomial]

private theorem referencePolynomial_at_zero (n : ℕ) :
    referencePolynomial 0 (n + 1) = 1 + X ^ (n + 1) := by
  ext d
  rw [coeff_referencePolynomial, referenceCoeff_at_zero, coeff_add, coeff_one, coeff_X_pow]
  rcases d with _ | d
  · simp
  · by_cases h : d = n <;> simp [h, eq_comm]

private theorem referencePolynomial_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) (n : ℕ) :
    referencePolynomial θ n = ∑ d ∈ Finset.range (n + 1), X ^ d := by
  simp only [referencePolynomial, referenceCoeff_of_one_le hθ]
  apply Finset.sum_congr rfl
  intro d hd
  rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hd)),
    ← C_mul_X_pow_eq_monomial, C_1, one_mul]

/-- The scalar identity obtained from the four factorial-normalized ratios. -/
private theorem risingRatio_identity {θ : ℝ} (hθ : 0 < θ) (i j : ℕ) :
    ((θ + i) / ((i : ℝ) + 1)) * ((θ + j) / ((j : ℝ) + 1)) /
        (((θ + (i + j : ℕ)) / ((i + j : ℕ) + 1)) *
          ((θ + (i + j + 1 : ℕ)) / ((i + j + 1 : ℕ) + 1))) =
      (((θ + i) / ((i : ℝ) + 1)) + ((θ + j) / ((j : ℝ) + 1))) /
        ((θ + (i + j : ℕ)) / ((i + j : ℕ) + 1)) - rho θ (i + j + 1) := by
  rw [rho_succ_of_pos hθ]
  push_cast
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have h₁ : (i : ℝ) + j + 1 ≠ 0 := by positivity
  have h₂ : (i : ℝ) + j + 1 + 1 ≠ 0 := by positivity
  have h₃ : θ + ((i : ℝ) + j) ≠ 0 := by positivity
  have h₄ : θ + ((i : ℝ) + j) + 1 ≠ 0 := by positivity
  have h₅ : θ + ((i : ℝ) + j + 1) ≠ 0 := by positivity
  field_simp
  ring

private theorem risingCoeff_recurrence {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (i j : ℕ) :
    referenceCoeff θ (i + j + 2) (i + 1) =
      referenceCoeff θ (i + j + 1) (i + 1) + referenceCoeff θ (i + j + 1) i -
        rho θ (i + j + 1) * referenceCoeff θ (i + j) i := by
  rw [referenceCoeff_of_pos hθ hθ₁ (by omega : i + 1 ≤ i + j + 2),
    referenceCoeff_of_pos hθ hθ₁ (by omega : i + 1 ≤ i + j + 1),
    referenceCoeff_of_pos hθ hθ₁ (by omega : i ≤ i + j + 1),
    referenceCoeff_of_pos hθ hθ₁ (by omega : i ≤ i + j)]
  rw [show i + j + 2 - (i + 1) = j + 1 by omega,
    show i + j + 1 - (i + 1) = j by omega,
    show i + j + 1 - i = j + 1 by omega,
    show i + j - i = j by omega]
  rw [normalizedRising_succ θ (i + j + 1), normalizedRising_succ θ (i + j),
    normalizedRising_succ θ i, normalizedRising_succ θ j]
  -- Factor out the common older coefficient on both sides.
  convert congrArg (fun q => normalizedRising θ i * normalizedRising θ j /
    normalizedRising θ (i + j) * q) (risingRatio_identity hθ i j) using 1 <;>
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] <;> ring

private theorem referencePolynomial_step_of_pos {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (n : ℕ) :
    referencePolynomial θ (n + 2) = (1 + X) * referencePolynomial θ (n + 1) -
      X * (C (rho θ (n + 1)) * referencePolynomial θ n) := by
  ext d
  rw [add_mul, one_mul, coeff_sub, coeff_add]
  cases d with
  | zero => simp [hθ.le]
  | succ d =>
    simp only [coeff_X_mul, coeff_C_mul, coeff_referencePolynomial]
    rcases lt_trichotomy d (n + 1) with hd | hd | hd
    · have hn : d + (n - d) = n := by omega
      simpa only [hn] using risingCoeff_recurrence hθ hθ₁ d (n - d)
    · subst d
      simp [hθ.le, referenceCoeff_of_gt (show n + 1 < n + 2 by omega),
        referenceCoeff_of_gt (show n < n + 1 by omega)]
    · rw [referenceCoeff_of_gt (show n + 2 < d + 1 by omega),
        referenceCoeff_of_gt (show n + 1 < d + 1 by omega),
        referenceCoeff_of_gt hd, referenceCoeff_of_gt (show n < d by omega)]
      ring

/-- The continuant recurrence for the explicit reference polynomials, in all three regimes. -/
theorem referencePolynomial_add_two {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    referencePolynomial θ (n + 2) = (1 + X) * referencePolynomial θ (n + 1) -
      X * C (referenceRho θ (n + 1)) * referencePolynomial θ n := by
  rw [mul_assoc]
  by_cases hθ₁ : θ < 1
  · rw [referenceRho, ite_eq_left hθ₁]
    cases hθ.eq_or_lt with
    | inl h =>
      subst θ
      cases n with
      | zero =>
        rw [referencePolynomial_at_zero 1, referencePolynomial_one le_rfl,
          referencePolynomial_zero le_rfl, rho_zero_one, C_ofNat]
        ring
      | succ n =>
        rw [referencePolynomial_at_zero (n + 2), referencePolynomial_at_zero (n + 1),
          referencePolynomial_at_zero n, rho_zero_add_two, C_1, one_mul, pow_succ (X : ℝ[X])
            (n + 2), pow_succ (X : ℝ[X]) (n + 1)]
        ring
    | inr h => exact referencePolynomial_step_of_pos h hθ₁ n
  · have h := not_lt.mp hθ₁
    simp only [referenceRho, ite_eq_right hθ₁, referencePolynomial_of_one_le h, C_1, one_mul]
    rw [Finset.sum_range_succ (n := n + 2), Finset.sum_range_succ (n := n + 1),
      pow_succ' (X : ℝ[X]) (n + 1)]
    ring

/-- The initial values and the reference recurrence determine all coefficients. -/
theorem eq_referencePolynomial_of_recurrence {θ : ℝ} (hθ : 0 ≤ θ) (p : ℕ → ℝ[X])
    (h₀ : p 0 = 1) (h₁ : p 1 = 1 + X)
    (hstep : ∀ n, p (n + 2) =
      (1 + X) * p (n + 1) - X * C (referenceRho θ (n + 1)) * p n)
    (n : ℕ) : p n = referencePolynomial θ n := by
  induction n using Nat.twoStepInduction with
  | zero => rwa [referencePolynomial_zero hθ]
  | one => rwa [referencePolynomial_one hθ]
  | more n ih₀ ih₁ => rw [hstep, referencePolynomial_add_two hθ, ih₀, ih₁]

end D5.S3.Combinatorics.Hankel.ContinuousNarayana
