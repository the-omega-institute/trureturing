/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerContinuants
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerContinuants
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Continuants for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductContinuants
import Mathlib.Tactic.Ring

section

/-!
# Path continuants for Blattner's Conjecture 5.3

Vertices are zero-based. Edge `i` joins vertices `i` and `i + 1`.
The edge weight in the recurrence includes the minus sign from the
determinant expansion. In Blattner's §5 it is `s i * X`.
-/

namespace BlattnerContinuants

section Interval

variable {R : Type*} [CommSemiring R]

/-- The continuant of `n` consecutive vertices starting at `a`, with
diagonal factors `d` and signed edge weights `w`. -/
def interval (d w : ℕ → R) (a : ℕ) : ℕ → R
  | 0 => 1
  | 1 => d a
  | n + 2 => d (a + n + 1) * interval d w a (n + 1) +
      w (a + n) * interval d w a n

attribute [simp] interval.eq_1

@[simp] theorem interval_one (d w : ℕ → R) (a : ℕ) : interval d w a 1 = d a := rfl

theorem interval_right (d w : ℕ → R) (a n : ℕ) :
    interval d w a (n + 2) =
      d (a + n + 1) * interval d w a (n + 1) + w (a + n) * interval d w a n := rfl

theorem interval_left (d w : ℕ → R) (a n : ℕ) :
    interval d w a (n + 2) =
      d a * interval d w (a + 1) (n + 1) + w a * interval d w (a + 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [interval_right, mul_comm]
  | one =>
      simp [interval_right, show a + 1 + 1 = a + 2 by omega]
      ring
  | more n ih₀ ih₁ =>
      have h₁ := interval_right d w (a + 2) n
      rw [show a + 2 + n = a + (n + 2) by omega] at h₁
      have h₂ := interval_right d w (a + 1) (n + 1)
      rw [show a + 1 + (n + 1) = a + (n + 2) by omega] at h₂
      rw [interval_right d w a (n + 2), ih₁, ih₀, h₂, h₁]
      ring

/-- Reversal of an interval compares its last vertex to the first vertex of
the second interval, and its last edge to the first edge of the second interval. -/
theorem interval_reverse {d w e v : ℕ → R} {a b n : ℕ}
    (hd : ∀ i < n, d (a + i) = e (b + (n - 1 - i)))
    (hw : ∀ i, i + 1 < n → w (a + i) = v (b + (n - 2 - i))) :
    interval d w a n = interval e v b n := by
  induction n using Nat.twoStepInduction generalizing a b with
  | zero => simp
  | one => simpa using hd 0 (by omega)
  | more n ih₀ ih₁ =>
      have h₀ := ih₀ (a := a) (b := b + 2)
        (fun i hi => by convert hd i (by omega) using 2; omega)
        (fun i hi => by convert hw i (by omega) using 2; omega)
      have h₁ := ih₁ (a := a) (b := b + 1)
        (fun i hi => by convert hd i (by omega) using 2; omega)
        (fun i hi => by convert hw i (by omega) using 2; omega)
      have hd' : d (a + n + 1) = e b := by
        simpa [Nat.add_assoc] using hd (n + 1) (by omega)
      have hw' : w (a + n) = v b := by
        simpa using hw n (by omega)
      rw [interval_right, interval_left e v, h₀, h₁, hd', hw']

/-- Split between vertices `a + m` and `a + m + 1`. The two summands
correspond to leaving the split edge unused or choosing it and deleting both endpoints. -/
theorem interval_split (d w : ℕ → R) (a m n : ℕ) :
    interval d w a (m + 1 + (n + 1)) =
      interval d w a (m + 1) * interval d w (a + m + 1) (n + 1) +
        w (a + m) * interval d w a m * interval d w (a + m + 2) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
      rw [show m + 1 + (0 + 1) = m + 2 by omega, interval_right]
      simp [mul_comm]
  | one =>
      rw [show m + 1 + (1 + 1) = (m + 1) + 2 by omega, interval_right d w a (m + 1),
        interval_right d w a m]
      simp only [interval_right d w (a + m + 1) 0, interval.eq_1, interval_one,
        Nat.add_zero, mul_one, show a + (m + 1) = a + m + 1 by omega]
      rw [interval_one]
      ring
  | more n ih₀ ih₁ =>
      rw [show m + 1 + (n + 2 + 1) = (m + 1 + (n + 1)) + 2 by omega,
        interval_right d w a (m + 1 + (n + 1)),
        show m + 1 + (n + 1) + 1 = m + 1 + (n + 1 + 1) by omega, ih₀, ih₁,
        show n + 2 + 1 = (n + 1) + 2 by omega,
        interval_right d w (a + m + 1) (n + 1),
        interval_right d w (a + m + 2) n]
      rw [show a + (m + 1 + (n + 1)) = a + m + 1 + (n + 1) by omega,
        show a + m + 2 + n = a + m + 1 + (n + 1) by omega]
      ring

/-- Expand at vertex `a + m + 1`, with `m + 1` vertices to its left and
`n + 1` to its right. -/
theorem interval_center (d w : ℕ → R) (a m n : ℕ) :
    interval d w a (m + 2 + (n + 1)) =
      d (a + m + 1) * interval d w a (m + 1) * interval d w (a + m + 2) (n + 1) +
      w (a + m) * interval d w a m * interval d w (a + m + 2) (n + 1) +
      w (a + m + 1) * interval d w a (m + 1) * interval d w (a + m + 3) n := by
  rw [show m + 2 + (n + 1) = (m + 1) + 1 + (n + 1) by omega,
    interval_split d w a (m + 1) n, interval_right d w a m]
  simp only [show a + (m + 1) = a + m + 1 by omega,
    show a + m + 1 + 1 = a + m + 2 by omega,
    show a + m + 1 + 2 = a + m + 3 by omega]
  ring

/-- The center expansion for reflected halves, with no condition on the
center diagonal or its two incident edge weights. -/
theorem interval_reflected_center (d w : ℕ → R) (a m : ℕ)
    (hd : ∀ i ≤ m, d (a + i) = d (a + m + 2 + (m - i)))
    (hw : ∀ i < m, w (a + i) = w (a + m + 2 + (m - 1 - i))) :
    interval d w a (m + 2 + (m + 1)) =
      d (a + m + 1) * interval d w a (m + 1) ^ 2 +
      (w (a + m) + w (a + m + 1)) * interval d w a m * interval d w a (m + 1) := by
  have hfull : interval d w a (m + 1) = interval d w (a + m + 2) (m + 1) :=
    interval_reverse (fun i hi => by simpa using hd i (by omega))
      (fun i hi => by
        rw [show m + 1 - 2 = m - 1 by omega]
        exact hw i (by omega))
  have htrim : interval d w a m = interval d w (a + m + 3) m :=
    interval_reverse
      (fun i hi => by
        rw [show a + m + 3 + (m - 1 - i) = a + m + 2 + (m - i) by omega]
        exact hd i hi.le)
      (fun i hi => by
        rw [show a + m + 3 + (m - 2 - i) = a + m + 2 + (m - 1 - i) by omega]
        exact hw i (by omega))
  rw [interval_center, ← hfull, ← htrim]
  ring

/-- Opposite center edge weights cancel in every commutative semiring. -/
theorem interval_fold_square (d w : ℕ → R) (a m : ℕ)
    (hd : ∀ i ≤ m, d (a + i) = d (a + m + 2 + (m - i)))
    (hw : ∀ i < m, w (a + i) = w (a + m + 2 + (m - 1 - i)))
    (hc : w (a + m) + w (a + m + 1) = 0) :
    interval d w a (m + 2 + (m + 1)) =
      d (a + m + 1) * interval d w a (m + 1) ^ 2 := by
  rw [interval_reflected_center d w a m hd hw, hc]
  simp

theorem interval_map {S : Type*} [CommSemiring S] (f : R →+* S)
    (d w : ℕ → R) (a n : ℕ) :
    f (interval d w a n) = interval (fun i => f (d i)) (fun i => f (w i)) a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ => rw [interval_right, map_add, map_mul, map_mul, ih₀, ih₁, interval_right]

end Interval

open Polynomial

section Signed

variable {R : Type*} [CommRing R]

/-- Blattner's §5 polynomial on vertices `a, …, a+n-1`, using the existing
Cigler recurrence with products `-C (s i) * X`. -/
noncomputable def signed (s : ℕ → R) (a n : ℕ) : R[X] :=
  D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont
    (fun i => -(C (s (a + i)) * X)) 1 1 n

@[simp] theorem signed_one (s : ℕ → R) (a : ℕ) : signed s a 1 = 1 := rfl

theorem signed_step (s : ℕ → R) (a n : ℕ) :
    signed s a (n + 2) = signed s a (n + 1) + C (s (a + n)) * X * signed s a n := by
  simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont.eq_3]

theorem signed_eq_interval (s : ℕ → R) (a n : ℕ) :
    signed s a n = interval (fun _ => 1) (fun i => C (s i) * X) a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | one => simp
  | more n ih₀ ih₁ => rw [signed_step, interval_right, ih₀, ih₁, one_mul]

theorem signed_reverse {s t : ℕ → R} {a b n : ℕ}
    (h : ∀ i, i + 1 < n → s (a + i) = t (b + (n - 2 - i))) :
    signed s a n = signed t b n := by
  rw [signed_eq_interval, signed_eq_interval]
  exact interval_reverse (fun _ _ => rfl) (fun i hi => by rw [h i hi])

/-- The paper's ordinary odd fold, with `m+1` vertices in each half. -/
theorem signed_fold_square (s : ℕ → R) (a m : ℕ)
    (h : ∀ i < m, s (a + i) = s (a + m + 2 + (m - 1 - i)))
    (hc : s (a + m) + s (a + m + 1) = 0) :
    signed s a (m + 2 + (m + 1)) = signed s a (m + 1) ^ 2 := by
  simp only [signed_eq_interval]
  have hf :=
    interval_fold_square (fun _ => 1) (fun i => C (s i) * X) a m
      (fun _ _ => rfl) (fun i hi => by rw [h i hi])
      (by rw [← add_mul, ← map_add, hc, map_zero, zero_mul])
  change _ = (1 : R[X]) * _ at hf
  rw [one_mul] at hf
  exact hf

/-- Evaluation at `-X` negates every edge sign in the path. -/
theorem signed_comp_neg_X (s : ℕ → R) (a n : ℕ) :
    (signed s a n).comp (-X) = signed (fun i => -s i) a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | one => simp
  | more n ih₀ ih₁ =>
      rw [signed_step, signed_step, add_comp, mul_comp, C_mul_comp, X_comp, ih₁, ih₀, map_neg]
      ring

/-- Equation (19) of Blattner §5. The right block reverses and negates the
left block, and the two center edge signs are equal. -/
theorem signed_antifold (s : ℕ → R) (a m : ℕ)
    (h : ∀ i < m, -s (a + i) = s (a + m + 2 + (m - 1 - i)))
    (hc : s (a + m + 1) = s (a + m)) :
    signed s a (m + 2 + (m + 1)) =
      signed s a (m + 1) * (signed s a (m + 1)).comp (-X) +
      C (s (a + m)) * X *
        (signed s a m * (signed s a (m + 1)).comp (-X) +
          signed s a (m + 1) * (signed s a m).comp (-X)) := by
  have hfull : (signed s a (m + 1)).comp (-X) = signed s (a + m + 2) (m + 1) := by
    rw [signed_comp_neg_X]
    exact signed_reverse fun i hi => by
      rw [show m + 1 - 2 = m - 1 by omega]
      exact h i (by omega)
  have htrim : (signed s a m).comp (-X) = signed s (a + m + 3) m := by
    rw [signed_comp_neg_X]
    exact signed_reverse fun i hi => by
      rw [show a + m + 3 + (m - 2 - i) = a + m + 2 + (m - 1 - i) by omega]
      exact h i (by omega)
  conv_lhs =>
    rw [signed_eq_interval, interval_center, one_mul]
  simp only [← signed_eq_interval]
  rw [← hfull, ← htrim, hc]
  ring

@[simp] theorem signed_coeff_zero (s : ℕ → R) (a n : ℕ) :
    (signed s a n).coeff 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | one => simp
  | more n _ ih =>
      rw [signed_step, coeff_add, mul_assoc (C _) _ _, coeff_C_mul]
      simp [ih]

theorem signed_coeff_succ (s : ℕ → R) (a n k : ℕ) :
    (signed s a (n + 2)).coeff (k + 1) =
      (signed s a (n + 1)).coeff (k + 1) + s (a + n) * (signed s a n).coeff k := by
  rw [signed_step, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul]

/-- An edge matching of size `k` uses `2*k` vertices. -/
theorem signed_coeff_above (s : ℕ → R) (a n k : ℕ) (h : n < 2 * k) :
    (signed s a n).coeff k = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont, coeff_one, show k ≠ 0 by omega]
  | one => simp [coeff_one, show k ≠ 0 by omega]
  | more n ih₀ ih₁ =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [signed_coeff_succ, ih₁ (k + 1) (by omega), ih₀ k (by omega), mul_zero, add_zero]

/-- A path on `2*n` vertices has one perfect matching. Its edges have
indices `a, a+2, …, a+2*(n-1)`. -/
theorem signed_coeff_perfect (s : ℕ → R) (a n : ℕ) :
    (signed s a (2 * n)).coeff n = ∏ i ∈ Finset.range n, s (a + 2 * i) := by
  induction n with
  | zero => simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, signed_coeff_succ,
        signed_coeff_above s a (2 * n + 1) (n + 1) (by omega), zero_add,
        ih, Finset.prod_range_succ, mul_comm]

/-- In characteristic two the unsigned path of dyadic-minus-one size
has constant matching polynomial. -/
theorem unsigned_dyadic (a k : ℕ) (h : (1 : R) + 1 = 0) :
    signed (fun _ => (1 : R)) a (2 ^ k - 1) = 1 := by
  induction k with
  | zero => simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | succ k ih =>
      cases k with
      | zero => exact signed_one _ _
      | succ k =>
          let m := 2 ^ (k + 1) - 2
          have hm : m + 1 = 2 ^ (k + 1) - 1 := by
            have he : 2 ≤ 2 ^ (k + 1) := by
              rw [pow_succ]
              have : 0 < 2 ^ k := pow_pos (by decide) _
              omega
            dsimp [m]
            omega
          rw [pow_succ, show 2 ^ (k + 1) * 2 - 1 = m + 2 + (m + 1) by omega,
            signed_fold_square _ a m (fun _ _ => rfl) h, hm, ih, one_pow]

private theorem coeff_comp_neg_X (P : R[X]) (n : ℕ) :
    (P.comp (-X)).coeff n = (-1 : R) ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial k c =>
      rw [monomial_comp, neg_pow, ← mul_assoc, ← C_mul_X_pow_eq_monomial]
      have hconst : (-1 : R[X]) ^ k = C ((-1 : R) ^ k) := by simp
      rw [hconst, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      split_ifs with h
      · subst n
        exact mul_comm c ((-1 : R) ^ k)
      · exact (mul_zero ((-1 : R) ^ n)).symm

/-- The even coefficients of the anti-fold are those of the product of its
left half and that half evaluated at `-X`. -/
theorem signed_antifold_coeff_even (s : ℕ → ℤ) (a m k : ℕ)
    (h : ∀ i < m, -s (a + i) = s (a + m + 2 + (m - 1 - i)))
    (hc : s (a + m + 1) = s (a + m)) :
    (signed s a (m + 2 + (m + 1))).coeff (2 * k) =
      (signed s a (m + 1) * (signed s a (m + 1)).comp (-X)).coeff (2 * k) := by
  let P := signed s a (m + 1)
  let Q := signed s a m
  let c := C (s (a + m))
  let D := signed s a (m + 2 + (m + 1))
  have hD : D = P * P.comp (-X) + c * X * (Q * P.comp (-X) + P * Q.comp (-X)) :=
    signed_antifold s a m h hc
  have invol (F : ℤ[X]) : (F.comp (-X)).comp (-X) = F := by
    rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
  have symm : D + D.comp (-X) = P * P.comp (-X) + P * P.comp (-X) := by
    rw [hD]
    simp only [c, add_comp, mul_comp, C_comp, X_comp, invol]
    ring
  have hcoeff := congrArg (fun F : ℤ[X] => F.coeff (2 * k)) symm
  change (D + D.comp (-X)).coeff (2 * k) =
    (P * P.comp (-X) + P * P.comp (-X)).coeff (2 * k) at hcoeff
  simp only [coeff_add, coeff_comp_neg_X, pow_mul, neg_one_sq, one_pow, one_mul] at hcoeff
  change D.coeff (2 * k) = (P * P.comp (-X)).coeff (2 * k)
  omega

end Signed

section Coefficients

variable {R : Type*} [CommSemiring R]

/-- Coefficients through degree two when edge terms are divisible by
`X^3`. The last identity is valid without division by two. -/
theorem interval_low_coeff (c : ℕ → R) (w : ℕ → R[X]) (a n : ℕ) :
    let P := interval (fun i => 1 + C (c i) * X) (fun i => X ^ 3 * w i) a n
    let S := ∑ j ∈ Finset.range n, c (a + j)
    let T := ∑ j ∈ Finset.range n, c (a + j) ^ 2
    P.coeff 0 = 1 ∧ P.coeff 1 = S ∧ 2 * P.coeff 2 + T = S ^ 2 := by
  dsimp only
  induction n using Nat.twoStepInduction with
  | zero => simp [coeff_one]
  | one => simp [coeff_add, coeff_one]
  | more n _ ih =>
      let e := c (a + n + 1)
      let P := interval (fun i => 1 + C (c i) * X) (fun i => X ^ 3 * w i) a (n + 1)
      let Q := w (a + n) *
        interval (fun i => 1 + C (c i) * X) (fun i => X ^ 3 * w i) a n
      have step :
          interval (fun i => 1 + C (c i) * X) (fun i => X ^ 3 * w i) a (n + 2) =
            P + C e * (X * P) + X ^ 3 * Q := by
        rw [interval_right]
        dsimp only [e, P, Q]
        ring
      change P.coeff 0 = 1 ∧ P.coeff 1 = _ ∧ _ at ih
      obtain ⟨h₀, h₁, h₂⟩ := ih
      rw [step]
      constructor
      · simp [coeff_add, h₀]
      constructor
      · rw [Finset.sum_range_succ]
        simp [coeff_add, coeff_C_mul, coeff_X_pow_mul', h₀, h₁, e, Nat.add_assoc]
      · rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1)]
        simp only [coeff_add, coeff_C_mul, coeff_X_mul P,
          coeff_X_pow_mul', show ¬ (3 ≤ (2 : ℕ)) by decide, ite_false, add_zero, h₁]
        rw [← show e = c (a + (n + 1)) by simp [e, Nat.add_assoc]]
        calc
          _ = (2 * P.coeff 2 + ∑ j ∈ Finset.range (n + 1), c (a + j) ^ 2) +
              2 * e * (∑ j ∈ Finset.range (n + 1), c (a + j)) + e ^ 2 := by ring
          _ = _ := by rw [h₂]; ring

end Coefficients

end BlattnerContinuants

end
