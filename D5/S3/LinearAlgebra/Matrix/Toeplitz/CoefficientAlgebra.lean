/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/CoefficientAlgebra
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/CoefficientAlgebra
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Polynomial block elimination and reflected coefficients for rational Toeplitz symbols. -/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

/-! Coefficient determinants under monic division and evaluation at roots. -/

open Polynomial Matrix
open scoped Polynomial BigOperators

namespace RationalToeplitz

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Concatenation of two coefficient index ranges, in increasing degree order. -/
def degreeIndex (s t : ℕ) : Fin s ⊕ Fin t ≃ Fin (s + t) := finSumFinEquiv

/-- The matrix whose columns are truncated polynomial coefficient vectors. -/
def coeffMatrix {ι κ : Type*} (e : ι → ℕ) (p : κ → R[X]) : Matrix ι κ R :=
  fun i j => (p j).coeff (e i)

/-- The ordered columns of the multiplication-and-addition map for monic division. -/
noncomputable def divisionBasisColumns {s t : ℕ} (q : R[X]) : Fin s ⊕ Fin t → R[X]
  | .inl i => X ^ (i : ℕ)
  | .inr j => q * X ^ (j : ℕ)

/-- A degree-strict bound behaves correctly even at bound zero. -/
private theorem degree_divByMonic_lt_of_degree_lt_add {q p : R[X]} (hq : q.Monic)
    {s t : ℕ} (hs : q.natDegree = s) (hp : p.degree < (↑(s+t) : WithBot ℕ)) :
    (p /ₘ q).degree < (↑t : WithBot ℕ) := by
  by_cases h : p /ₘ q = 0
  · simp [h]
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact h (zero_divByMonic q)
  have hb : (p.natDegree : WithBot ℕ) < ↑(s + t) := by
    simpa only [degree_eq_natDegree hp0] using hp
  rw [degree_eq_natDegree h, natDegree_divByMonic p hq, hs]
  have hbound : p.natDegree < s + t := by exact_mod_cast hb
  have hl : s ≤ p.natDegree := by
    have hle : q.degree ≤ p.degree :=
      not_lt.mp (fun hlt => h ((divByMonic_eq_zero_iff hq).2 hlt))
    rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hp0, hs] at hle
    exact_mod_cast hle
  exact_mod_cast (show p.natDegree - s < t by omega)

/-- Monic division preserves volume in the coefficient order remainder, quotient. -/
private theorem det_divisionBasisColumns {s t : ℕ} {q : R[X]} (hq : q.Monic)
    (hs : q.natDegree = s) :
    (coeffMatrix (fun i => (degreeIndex s t i : ℕ))
      (divisionBasisColumns (s := s) (t := t) q)).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self (e := (degreeIndex s t).symm)]
  have he : (coeffMatrix (fun i => (degreeIndex s t i : ℕ))
      (divisionBasisColumns (s := s) (t := t) q)).submatrix
        (degreeIndex s t).symm (degreeIndex s t).symm =
      Matrix.of (fun i j : Fin (s+t) =>
        (divisionBasisColumns q ((degreeIndex s t).symm j)).coeff i) := by
    ext i j
    simp [Matrix.submatrix, coeffMatrix]
  rw [he]
  apply Matrix.det_matrixOfPolynomials
  · intro i
    obtain ⟨i, rfl⟩ := (degreeIndex s t).surjective i
    cases i with
    | inl i => simp [divisionBasisColumns, degreeIndex]
    | inr i => simp [divisionBasisColumns, degreeIndex, natDegree_mul_X_pow _ hq.ne_zero, hs]
  · intro i
    cases (degreeIndex s t).symm i with
    | inl i => simp [divisionBasisColumns]
    | inr i => exact hq.mul (monic_X_pow _)

/-- For arbitrary columns of bounded degree, remainder and quotient rows preserve
their determinant when the divisor is monic. -/
theorem det_coeffMatrix_division {s t : ℕ} {q : R[X]} (hq : q.Monic)
    (hs : q.natDegree = s) (p : Fin s ⊕ Fin t → R[X])
    (hp : ∀ j, (p j).degree < (↑(s+t) : WithBot ℕ)) :
    (coeffMatrix (fun i => (degreeIndex s t i : ℕ)) p).det =
    (Matrix.of fun (i j : Fin s ⊕ Fin t) => match i with
      | .inl a => ((p j) %ₘ q).coeff a
      | .inr b => ((p j) /ₘ q).coeff b).det := by
  let D := coeffMatrix (fun i => (degreeIndex s t i : ℕ))
    (divisionBasisColumns (s := s) (t := t) q)
  let E := Matrix.of fun (i j : Fin s ⊕ Fin t) => match i with
    | .inl a => ((p j) %ₘ q).coeff a
    | .inr b => ((p j) /ₘ q).coeff b
  suffices h : coeffMatrix (fun i => (degreeIndex s t i : ℕ)) p = D * E by
    rw [h, Matrix.det_mul, det_divisionBasisColumns hq hs, one_mul]
  ext i j
  let k := (degreeIndex s t i : ℕ)
  have hr : ((p j) %ₘ q).degree < (↑s : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hq.ne_zero, hs] using degree_modByMonic_lt (p j) hq
  have hv := degree_divByMonic_lt_of_degree_lt_add hq hs (hp j)
  have expansion (u : R[X]) (b : ℕ) (h : u.degree < (↑b : WithBot ℕ)) :
      (∑ a : Fin b, X ^ (a : ℕ) * C (u.coeff a)) = u := by
    simp_rw [mul_comm (X ^ _) (C _), C_mul_X_pow_eq_monomial]
    exact (sum_fin (monomial ·) (by simp) h).trans (sum_monomial_eq u)
  change (p j).coeff k = ∑ a, D i a * E a j
  rw [Fintype.sum_sum_type]
  change (p j).coeff k =
    (∑ a : Fin s, (X ^ (a : ℕ) : R[X]).coeff k * ((p j) %ₘ q).coeff a) +
    ∑ b : Fin t, (q * X ^ (b : ℕ)).coeff k * ((p j) /ₘ q).coeff b
  have h₁ := congrArg (fun w : R[X] => w.coeff k) (expansion _ s hr)
  have h₂ := congrArg (fun w : R[X] => (q*w).coeff k) (expansion _ t hv)
  simp only [finsetSum_coeff, coeff_mul_C] at h₁
  simp only [Finset.mul_sum, finsetSum_coeff, ← mul_assoc, coeff_mul_C] at h₂
  rw [h₁, h₂, ← coeff_add, modByMonic_add_div]

/-- Evaluation at any indexed family of roots of the monic divisor transforms the
remainder block by left multiplication with the ordinary Vandermonde matrix.
Repeated roots are allowed in the cross-multiplied identity. -/
private theorem evalMatrix_eq_vandermonde_mul_remainders {s : ℕ} {κ : Type*} {q : R[X]}
    (hq : q.Monic) (hs : q.natDegree = s) (z : Fin s → R)
    (hz : ∀ i, q.eval (z i) = 0) (p : κ → R[X]) :
    (Matrix.of fun i j => (p j).eval (z i)) =
      Matrix.vandermonde z * coeffMatrix (fun i : Fin s => (i : ℕ)) (fun j => p j %ₘ q) := by
  ext i j
  have hr : ((p j) %ₘ q).degree < (↑s : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hq.ne_zero, hs] using degree_modByMonic_lt (p j) hq
  have he : (p j %ₘ q).eval (z i) = (p j).eval (z i) := by
    rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, hz i, zero_mul, sub_zero]
  change (p j).eval (z i) = _
  rw [← he]
  have h := eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr hr) (z i)
  simpa [Matrix.mul_apply, Matrix.vandermonde, coeffMatrix, degreeLTEquiv, mul_comm] using h

/-- A balanced matrix of weighted root evaluations factors through coefficient
remainders. The columns may have any two widths adding to the divisor degree. -/
theorem det_weightedVandermonde_eq {s t : ℕ} {q u v : R[X]}
    (hq : q.Monic) (hs : q.natDegree = s + t) (z : Fin (s+t) → R)
    (hz : ∀ i, q.eval (z i) = 0) :
    (Matrix.of (fun (i j : Fin (s+t)) =>
      (degreeIndex s t).symm j |>.elim
        (fun a : Fin s => u.eval (z i) * z i ^ (a : ℕ))
        (fun b : Fin t => v.eval (z i) * z i ^ (b : ℕ)))).det =
    (Matrix.vandermonde z).det *
      (coeffMatrix (fun i : Fin (s+t) => (i : ℕ)) fun j =>
        ((degreeIndex s t).symm j |>.elim
          (fun a : Fin s => u * X ^ (a : ℕ)) (fun b : Fin t => v * X ^ (b : ℕ))) %ₘ q).det := by
  let p (j : Fin (s+t)) :=
    ((degreeIndex s t).symm j).elim
      (fun a : Fin s => u * X ^ (a : ℕ)) (fun b : Fin t => v * X ^ (b : ℕ))
  have h := evalMatrix_eq_vandermonde_mul_remainders hq hs z hz p
  have he : (Matrix.of fun i j => (p j).eval (z i)) =
      Matrix.of (fun (i j : Fin (s+t)) => ((degreeIndex s t).symm j).elim
        (fun a : Fin s => u.eval (z i) * z i ^ (a : ℕ))
        (fun b : Fin t => v.eval (z i) * z i ^ (b : ℕ))) := by
    ext i j
    cases hj : (degreeIndex s t).symm j <;> simp [p, hj]
  rw [← he, h, Matrix.det_mul]

/-- The numerator determinant in the order boundary columns, then middle
columns. Division makes the last block scalar and leaves the remainder
determinant in front. -/
theorem det_append_multiple_columns {s t : ℕ} {q : R[X]} (hq : q.Monic)
    (hs : q.natDegree = s) (w : Fin s → R[X]) (c : R)
    (hw : ∀ i, (w i).degree < (↑(s+t) : WithBot ℕ)) :
    (coeffMatrix (fun i => (degreeIndex s t i : ℕ))
      (Sum.elim w (fun j : Fin t => q * (C c * X ^ (j : ℕ))))).det =
    (coeffMatrix (fun i : Fin s => (i : ℕ)) (fun j => w j %ₘ q)).det * c ^ t := by
  let P : Fin s ⊕ Fin t → R[X] := Sum.elim w (fun j : Fin t => q * (C c * X ^ (j : ℕ)))
  have hP (i : Fin s ⊕ Fin t) : (P i).degree < (↑(s+t) : WithBot ℕ) := by
    cases i with
    | inl i => exact hw i
    | inr j =>
      by_cases hc : c = 0
      · simp [P, hc]
      have hh : (C c * X ^ (j : ℕ) : R[X]).natDegree = (j : ℕ) := natDegree_C_mul_X_pow _ _ hc
      have hz : (C c * X ^ (j : ℕ) : R[X]) ≠ 0 := by
        intro h
        have h' := congrArg (fun w : R[X] => w.coeff (j : ℕ)) h
        exact hc (by simpa [C_mul_X_pow_eq_monomial, coeff_monomial] using h')
      change (q * (C c * X ^ (j : ℕ))).degree < _
      exact degree_le_natDegree.trans_lt (by
        rw [hq.natDegree_mul' hz, hh, hs]
        exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_left j.isLt _))
  change (coeffMatrix (fun i => (degreeIndex s t i : ℕ)) P).det = _
  rw [det_coeffMatrix_division hq hs P hP]
  have hm : (Matrix.of fun (i j : Fin s ⊕ Fin t) => match i with
    | .inl a => ((P j) %ₘ q).coeff a
    | .inr b => ((P j) /ₘ q).coeff b) =
      fromBlocks
        (coeffMatrix (fun i : Fin s => (i : ℕ)) (fun j => w j %ₘ q)) 0
        (coeffMatrix (fun i : Fin t => (i : ℕ)) (fun j => w j /ₘ q))
        (Matrix.diagonal fun _ : Fin t => c) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change ((q * (C c * X ^ (j : ℕ))) %ₘ q).coeff i = 0
        rw [(modByMonic_eq_zero_iff_dvd hq).2 (dvd_mul_right _ _), coeff_zero]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change ((q * (C c * X ^ (j : ℕ))) /ₘ q).coeff i = Matrix.diagonal (fun _ => c) i j
        rw [mul_divByMonic_cancel_left _ hq, C_mul_X_pow_eq_monomial, coeff_monomial,
          Matrix.diagonal_apply]
        simp [Fin.ext_iff, eq_comm]
  rw [hm, det_fromBlocks_zero₁₂, det_diagonal]
  simp

end RationalToeplitz

end

section

/-! Algebraic coefficients of a two-sided rational expansion. -/

open Polynomial
open scoped Polynomial PowerSeries

namespace RationalToeplitz

variable {K : Type*} [Field K]

/-- Numerator of the part with a proper inner denominator. The parameter `b`
is an inverse of the outer denominator modulo the inner denominator. -/
noncomputable def innerPart (u b p : K[X]) : K[X] := (b * p) %ₘ u

/-- Numerator of the remaining part, with only the outer denominator. -/
noncomputable def outerPart (u v b p : K[X]) : K[X] :=
  (p - v * innerPart u b p) /ₘ u

private theorem innerPart_degree (u b p : K[X]) (hu : u.Monic) :
    (innerPart u b p).degree < u.degree :=
  degree_modByMonic_lt _ hu

private theorem innerPart_add_outerPart (u v b p : K[X]) (hu : u.Monic)
    (hb : u ∣ b * v - 1) :
    v * innerPart u b p + u * outerPart u v b p = p := by
  have hdiv : u ∣ p - v * innerPart u b p := by
    rw [show p - v * innerPart u b p =
      v * (b * p - innerPart u b p) - p * (b * v - 1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (by
      rw [innerPart, ← neg_sub, dvd_neg]
      exact dvd_modByMonic_sub _ _) _) (dvd_mul_of_dvd_right hb _)
  have h := modByMonic_add_div (p - v * innerPart u b p) u
  rw [(modByMonic_eq_zero_iff_dvd hu).2 hdiv, zero_add] at h
  rw [outerPart, h, add_sub_cancel]

/-- A proper inner numerator and an arbitrary outer numerator are recovered
from their common polynomial numerator. -/
private theorem parts_of_split {u v b a h : K[X]} (hu : u.Monic)
    (hb : u ∣ b * v - 1) (ha : a.degree < u.degree) :
    innerPart u b (v * a + u * h) = a ∧
    outerPart u v b (v * a + u * h) = h := by
  have hinner : innerPart u b (v * a + u * h) = a := by
    unfold innerPart
    refine (modByMonic_eq_of_dvd_sub hu ?_).trans ((modByMonic_eq_self_iff hu).2 ha)
    rw [show b * (v * a + u * h) - a = (b * v - 1) * a + u * (b * h) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_right _ _)
  refine ⟨hinner, ?_⟩
  rw [outerPart, hinner, add_sub_cancel_left, mul_divByMonic_cancel_left _ hu]

/-- The outer power series of the two-sided rational expansion. -/
noncomputable def positiveSeries (u v b p : K[X]) : K⟦X⟧ :=
  (outerPart u v b p : K⟦X⟧) * (v : K⟦X⟧)⁻¹

theorem positiveSeries_of_split {u v b a h : K[X]} (hu : u.Monic)
    (hb : u ∣ b * v - 1) (ha : a.degree < u.degree) :
    positiveSeries u v b (v * a + u * h) = (h : K⟦X⟧) * (v : K⟦X⟧)⁻¹ := by
  rw [positiveSeries, (parts_of_split hu hb ha).2]

/-- Multiplying by `X` moves at most one coefficient from the proper inner
fraction to the outer power series. -/
private theorem positiveSeries_X_mul (u v b p : K[X]) (hu : u.Monic)
    (hb : u ∣ b * v - 1) (hv : v.coeff 0 ≠ 0) :
    positiveSeries u v b (X * p) =
      PowerSeries.X * positiveSeries u v b p +
      PowerSeries.C (((X * innerPart u b p) /ₘ u).coeff 0) := by
  let a := innerPart u b p
  let g := outerPart u v b p
  let w := (X * a) /ₘ u
  let r := (X * a) %ₘ u
  have hw : w.degree < (1 : WithBot ℕ) := by
    change w.degree < (↑(1 : ℕ) : WithBot ℕ)
    apply degree_divByMonic_lt_of_degree_lt_add hu rfl
    calc
      (X * a).degree ≤ X.degree + a.degree := degree_mul_le _ _
      _ < (↑(u.natDegree + 1) : WithBot ℕ) := by
        rw [degree_X, add_comm, Nat.cast_add, ← degree_eq_natDegree hu.ne_zero]
        exact WithBot.add_lt_add_right (by simp) (innerPart_degree u b p hu)
  have hconst : w = Polynomial.C (w.coeff 0) := by
    ext i
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_C_succ]
      exact coeff_eq_zero_of_degree_lt (hw.trans_le (by exact_mod_cast Nat.succ_pos i))
  have hp : X * p = v * r + u * (X * g + v * w) := by
    conv_lhs => rw [← innerPart_add_outerPart u v b p hu hb]
    have h := modByMonic_add_div (X * a) u
    change r + u * w = X * a at h
    change X * (v * a + u * g) = v * r + u * (X * g + v * w)
    linear_combination v * h.symm
  rw [hp, positiveSeries_of_split hu hb (degree_modByMonic_lt _ hu),
    Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_X, add_mul]
  simp only [mul_assoc]
  rw [mul_left_comm (v : K⟦X⟧) (w : K⟦X⟧),
    PowerSeries.mul_inv_cancel _ (by simpa only [Polynomial.constantCoeff_coe] using hv), mul_one]
  change _ + (w : K⟦X⟧) = _
  conv_lhs => rw [hconst, Polynomial.coe_C]
  rfl

/-- An indexing-independent coefficient sequence for the two-sided expansion.
The coefficient at `-j-1` is the constant term after shifting by `j+1`;
the shift theorem identifies it with the corresponding proper-fraction term. -/
noncomputable def rationalCoeff (u v b p : K[X]) : ℤ → K
  | .ofNat i => PowerSeries.coeff i (positiveSeries u v b p)
  | .negSucc j => PowerSeries.coeff 0 (positiveSeries u v b (X ^ (j + 1) * p))

/-- The truncation of any monomial shift is a column of the same two-sided
Toeplitz matrix. There is no restriction on the size of either finite block. -/
private theorem coeff_positiveSeries_X_pow_mul (u v b p : K[X]) (hu : u.Monic)
    (hb : u ∣ b * v - 1) (hv : v.coeff 0 ≠ 0) (i j : ℕ) :
    PowerSeries.coeff i (positiveSeries u v b (X ^ j * p)) =
      rationalCoeff u v b p ((i : ℤ) - (j : ℤ)) := by
  induction j generalizing i with
  | zero => simp [rationalCoeff]
  | succ j ih =>
    cases i with
    | zero =>
      rw [Nat.cast_zero, zero_sub]
      change _ = rationalCoeff u v b p (Int.negSucc j)
      rfl
    | succ i =>
      rw [pow_succ', mul_assoc, positiveSeries_X_mul u v b _ hu hb hv,
        map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero _), add_zero,
        ← pow_one (PowerSeries.X : K⟦X⟧), PowerSeries.coeff_X_pow_mul, ih]
      congr 1
      omega

end RationalToeplitz

end

section

open Polynomial
open scoped Polynomial PowerSeries

namespace RationalToeplitz

variable {K : Type*} [Field K]

private theorem reflect_add_width {p : K[X]} {r : ℕ} (hp : p.natDegree ≤ r) (j : ℕ) :
    reflect (r + j) p = X ^ j * reflect r p := by
  simpa [reflect_C, mul_comm] using
    (reflect_mul p (1 : K[X]) hp (by simp : (1 : K[X]).natDegree ≤ j))

private theorem coeff_reflected_fraction {u a : K[X]} (hu : u.Monic)
    (ha : a.natDegree ≤ u.natDegree) (j : ℕ) :
    PowerSeries.coeff j
      ((reflect u.natDegree a : K⟦X⟧) * (u.reverse : K⟦X⟧)⁻¹) =
      ((X ^ j * a) /ₘ u).coeff 0 := by
  let q := (X ^ j * a) /ₘ u
  let s := (X ^ j * a) %ₘ u
  have hs : s.natDegree ≤ u.natDegree := by
    by_cases hzero : s = 0
    · simp [hzero]
    · have h := degree_modByMonic_lt (X ^ j * a) hu
      change s.degree < u.degree at h
      rw [degree_eq_natDegree hzero, degree_eq_natDegree hu.ne_zero, Nat.cast_lt] at h
      exact h.le
  have hq : q.natDegree ≤ j := by
    rw [natDegree_divByMonic _ hu]
    have h : (X ^ j * a).natDegree ≤ j + u.natDegree :=
      natDegree_mul_le.trans (by simpa using Nat.add_le_add_left ha j)
    omega
  have h := congrArg (reflect (u.natDegree + j)) (modByMonic_add_div (X ^ j * a) u)
  change reflect (u.natDegree + j) (s + u * q) = reflect (u.natDegree + j) (X ^ j * a) at h
  rw [reflect_add, reflect_add_width hs j, reflect_mul u q le_rfl hq,
    add_comm u.natDegree j, reflect_mul (X ^ j) a (by simp) ha,
    reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero, one_mul] at h
  change X ^ j * reflect u.natDegree s + u.reverse * reflect j q =
    reflect u.natDegree a at h
  have hv : PowerSeries.constantCoeff (u.reverse : K⟦X⟧) ≠ 0 := by simp [hu.leadingCoeff]
  have hseries : (reflect u.natDegree a : K⟦X⟧) * (u.reverse : K⟦X⟧)⁻¹ =
      PowerSeries.X ^ j * ((reflect u.natDegree s : K⟦X⟧) * (u.reverse : K⟦X⟧)⁻¹) +
        (reflect j q : K⟦X⟧) := by
    rw [← h, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_mul, add_mul, mul_assoc, mul_assoc,
      mul_left_comm (u.reverse : K⟦X⟧), PowerSeries.mul_inv_cancel _ hv, mul_one]
  rw [hseries, map_add, PowerSeries.coeff_X_pow_mul' _ _ _, Nat.sub_self,
    ite_eq_left le_rfl, Polynomial.coeff_coe,
    coeff_reflect, revAt_le (le_refl j), Nat.sub_self]
  have hs0 : (reflect u.natDegree s).coeff 0 = 0 := by
    rw [coeff_reflect, revAt_zero]
    exact coeff_eq_zero_of_degree_lt (by
      rw [← degree_eq_natDegree hu.ne_zero]
      exact degree_modByMonic_lt (X ^ j * a) hu)
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hs0, q]

/-- The negative side of the split symbol is the power series at infinity,
using the same reflection width for the proper numerator and monic denominator. -/
theorem rationalCoeff_negSucc_of_split {u v b a h : K[X]} (hu : u.Monic)
    (hb : u ∣ b * v - 1) (hv : v.coeff 0 ≠ 0) (ha : a.degree < u.degree) (j : ℕ) :
    rationalCoeff u v b (v * a + u * h) (.negSucc j) =
      PowerSeries.coeff (j + 1)
        ((reflect u.natDegree a : K⟦X⟧) * (u.reverse : K⟦X⟧)⁻¹) := by
  have hav : a.natDegree ≤ u.natDegree :=
    natDegree_le_of_degree_le (ha.le.trans_eq (degree_eq_natDegree hu.ne_zero))
  rw [coeff_reflected_fraction hu hav]
  let q := (X ^ (j + 1) * a) /ₘ u
  let s := (X ^ (j + 1) * a) %ₘ u
  have hsplit : X ^ (j + 1) * (v * a + u * h) = v * s + u * (X ^ (j + 1) * h + v * q) := by
    have hs := modByMonic_add_div (X ^ (j + 1) * a) u
    change s + u * q = X ^ (j + 1) * a at hs
    linear_combination -v * hs
  have hv' : PowerSeries.constantCoeff (v : K⟦X⟧) ≠ 0 := hv
  rw [rationalCoeff, hsplit, positiveSeries_of_split hu hb (degree_modByMonic_lt _ hu),
    Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_mul, add_mul, mul_assoc, mul_assoc,
    mul_left_comm (v : K⟦X⟧), PowerSeries.mul_inv_cancel _ hv', mul_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, q]

end RationalToeplitz

end

section

/-! The middle block of the polynomial change of coordinates is Toeplitz. -/

open Polynomial Matrix
open scoped Polynomial PowerSeries BigOperators

namespace RationalToeplitz

variable {K : Type*} [Field K]

/-- Truncation of the outer part gives a polynomial numerator decomposition
into the proper inner block, the finite coefficient block and a tail. -/
private theorem exists_truncated_split {u v b p : K[X]} (hu : u.Monic)
    (hb : u ∣ b * v - 1) (hv : v.coeff 0 ≠ 0)
    {n t : ℕ} (hvdeg : v.natDegree ≤ t)
    (hp : p.degree < (↑(u.natDegree + (n+t)) : WithBot ℕ)) :
    ∃ a c : K[X], a.degree < u.degree ∧ c.degree < (↑t : WithBot ℕ) ∧
    p = v * a + u * (v * PowerSeries.trunc n (positiveSeries u v b p) + X ^ n * c) := by
  let a := innerPart u b p
  let g := PowerSeries.trunc n (positiveSeries u v b p)
  let q := outerPart u v b p
  have hsplit := innerPart_add_outerPart u v b p hu hb
  change v * a + u * q = p at hsplit
  have ha : a.degree < u.degree := innerPart_degree u b p hu
  have mul_bound {f h : K[X]} {i j : ℕ}
      (hf : f.degree ≤ (↑i : WithBot ℕ)) (hh : h.degree < (↑j : WithBot ℕ)) :
      (f * h).degree < (↑(i+j) : WithBot ℕ) := by
    by_cases hf0 : f = 0
    · simp [hf0]
    exact (degree_mul_le _ _).trans_lt (by
      rw [Nat.cast_add]
      exact WithBot.add_lt_add_of_le_of_lt (by simp [degree_eq_natDegree hf0]) hf hh)
  have ha' : a.degree < (u.natDegree : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hu.ne_zero] using ha
  have hv' : v.degree ≤ (t : WithBot ℕ) := degree_le_of_natDegree_le hvdeg
  have hqdeg : q.degree < (↑(n+t) : WithBot ℕ) := by
    apply degree_divByMonic_lt_of_degree_lt_add hu rfl
    refine (degree_sub_le _ _).trans_lt (max_lt hp ?_)
    exact (mul_bound hv' ha').trans_le (by exact_mod_cast (show t + u.natDegree ≤
      u.natDegree + (n+t) by omega))
  have hgdeg : g.degree < (n : WithBot ℕ) := PowerSeries.degree_trunc_lt _ _
  have hvgn : (v * g).degree < (↑(n+t) : WithBot ℕ) := by
    simpa only [add_comm n t] using mul_bound hv' hgdeg
  have hdeg : (q - v*g).degree < (↑(n+t) : WithBot ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt hqdeg hvgn)
  have hseries : (q : K⟦X⟧) = (v : K⟦X⟧) * positiveSeries u v b p := by
    change (q : K⟦X⟧) = (v : K⟦X⟧) * ((q : K⟦X⟧) * (v : K⟦X⟧)⁻¹)
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by
      simpa only [Polynomial.constantCoeff_coe] using hv), mul_one]
  have hlow : (X : K[X]) ^ n ∣ q - v*g := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub, sub_eq_zero, ← Polynomial.coeff_coe, hseries, ← Polynomial.coeff_coe,
      Polynomial.coe_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hj : ij.2 < n := by have := Finset.mem_antidiagonal.mp hij; omega
    rw [show g = PowerSeries.trunc n (positiveSeries u v b p) from rfl]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hj]
  let c := (q - v*g) /ₘ X ^ n
  have hc : c.degree < (↑t : WithBot ℕ) :=
    degree_divByMonic_lt_of_degree_lt_add (monic_X_pow _) (natDegree_X_pow _) hdeg
  have htail := modByMonic_add_div (q - v*g) (X ^ n)
  rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 hlow, zero_add] at htail
  refine ⟨a, c, ha, hc, ?_⟩
  change X ^ n * c = q - v*g at htail
  rw [htail, add_sub_cancel, hsplit]

/-- Polynomial columns in the order left boundary, middle, right boundary. -/
noncomputable def toeplitzColumns {s n t : ℕ} (u v p : K[X]) :
    Fin s ⊕ (Fin n ⊕ Fin t) → K[X]
  | .inl a => v * X ^ (a : ℕ)
  | .inr (.inl j) => p * X ^ (j : ℕ)
  | .inr (.inr c) => u * X ^ (n + (c : ℕ))

/-- The finite coefficient degree in the order left boundary, middle, right boundary. -/
def toeplitzDegree {s n t : ℕ} : Fin s ⊕ (Fin n ⊕ Fin t) → ℕ
  | .inl a => a
  | .inr (.inl i) => s + (i : ℕ)
  | .inr (.inr c) => s + (n + (c : ℕ))

private theorem sum_coeff_monomial {d : ℕ} (h : K[X])
    (hd : h.degree < (↑d : WithBot ℕ)) :
    (∑ i : Fin d, C (h.coeff i) * X ^ (i : ℕ)) = h := by
  simp_rw [C_mul_X_pow_eq_monomial]
  exact (sum_fin (monomial ·) (by simp) hd).trans (sum_monomial_eq h)

/-- The determinant of the numerator polynomial map is the determinant of
the denominator polynomial map times the Toeplitz determinant. It holds
for all widths and over any field with a proper inner split. -/
theorem det_toeplitzColumns {s n t : ℕ} {u v p b : K[X]} (hu : u.Monic)
    (hs : u.natDegree = s) (hv : v.coeff 0 ≠ 0) (hb : u ∣ b * v - 1)
    (hvd : v.natDegree ≤ t) (hpd : p.natDegree ≤ s + t) :
    (coeffMatrix toeplitzDegree (toeplitzColumns (s := s) (n := n) (t := t) u v p)).det =
      (coeffMatrix toeplitzDegree
        (toeplitzColumns (s := s) (n := n) (t := t) u v (u*v))).det *
      (Matrix.of fun i j : Fin n => rationalCoeff u v b p ((i : ℤ) - (j : ℤ))).det := by
  classical
  let P : Fin n → K[X] := fun j => X ^ (j : ℕ) * p
  have hp (j : Fin n) : (P j).degree < (↑(u.natDegree + (n+t)) : WithBot ℕ) := by
    apply (degree_le_natDegree.trans_lt ?_)
    apply WithBot.coe_lt_coe.mpr
    have hh := natDegree_mul_le (p := X ^ (j : ℕ)) (q := p)
    rw [natDegree_X_pow] at hh
    change (X ^ (j : ℕ) * p).natDegree < u.natDegree + (n+t)
    have hj := j.isLt
    omega
  choose a c ha hc hsplit using fun j => exists_truncated_split hu hb hv hvd (hp j)
  let g (j : Fin n) := PowerSeries.trunc n (positiveSeries u v b (P j))
  let L : Matrix (Fin s) (Fin n ⊕ Fin t) K :=
    Matrix.of fun i j => j.elim (fun k => (a k).coeff i) (fun _ => 0)
  let T : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => rationalCoeff u v b p ((i : ℤ) - (j : ℤ))
  let C₀ : Matrix (Fin t) (Fin n) K := Matrix.of fun i j => (c j).coeff i
  let E : Matrix (Fin s ⊕ (Fin n ⊕ Fin t)) (Fin s ⊕ (Fin n ⊕ Fin t)) K := fromBlocks 1 L 0 (fromBlocks T 0 C₀ 1)
  have hE : E.det = T.det := by
    dsimp only [E]
    rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, one_mul, mul_one]
  let F : Matrix (Fin s ⊕ (Fin n ⊕ Fin t)) (Fin s ⊕ (Fin n ⊕ Fin t)) K := coeffMatrix toeplitzDegree (toeplitzColumns u v (u*v))
  have hfactor : coeffMatrix toeplitzDegree (toeplitzColumns u v p) = F * E := by
    ext i j
    cases j with
    | inl j =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, E, F, coeffMatrix,
        toeplitzColumns, Matrix.one_apply, mul_ite]
    | inr j =>
      cases j with
      | inr j =>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, E, F, L, coeffMatrix,
          toeplitzColumns, Matrix.one_apply, mul_ite]
      | inl j =>
        have hg : ∀ i : Fin n, T i j = (g j).coeff i := by
          intro i
          rw [show T i j = rationalCoeff u v b p ((i : ℤ) - (j : ℤ)) from rfl,
            show g j = PowerSeries.trunc n (positiveSeries u v b (P j)) from rfl, PowerSeries.coeff_trunc, ite_eq_left i.isLt]
          exact (coeff_positiveSeries_X_pow_mul u v b p hu hb hv i j).symm
        have heq : toeplitzColumns u v p (Sum.inr (Sum.inl j) : Fin s ⊕ (Fin n ⊕ Fin t)) =
            v * a j + (u*v) * g j + (u * X ^ n) * c j := by
          change p * X ^ (j : ℕ) = _
          rw [mul_comm p, show X ^ (j : ℕ) * p = P j from rfl, hsplit j]
          change v * a j + u * (v * g j + X ^ n * c j) = _
          ring
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, E, fromBlocks_apply₁₂,
          fromBlocks_apply₂₂, fromBlocks_apply₁₁, fromBlocks_apply₂₁, F, L, C₀, coeffMatrix,
          toeplitzColumns, Matrix.of_apply, Sum.elim_inl, hg]
        change (p * X ^ (j : ℕ)).coeff (toeplitzDegree i) =
          (∑ k : Fin s, (v * X ^ (k : ℕ)).coeff (toeplitzDegree i) * (a j).coeff k) +
          ((∑ k : Fin n, ((u*v) * X ^ (k : ℕ)).coeff (toeplitzDegree i) * (g j).coeff k) +
           (∑ k : Fin t, (u * X ^ (n + (k : ℕ))).coeff (toeplitzDegree i) * (c j).coeff k))
        have hsum {d : ℕ} (w h : K[X]) (hh : h.degree < (↑d : WithBot ℕ)) :
            (∑ k : Fin d, (w * X ^ (k : ℕ)).coeff (toeplitzDegree i) * h.coeff k) =
            (w * h).coeff (toeplitzDegree i) := by
          have h₀ := congrArg (fun q : K[X] => (w*q).coeff (toeplitzDegree i))
            (sum_coeff_monomial h hh)
          simp only [Finset.mul_sum, finsetSum_coeff] at h₀
          rw [← h₀]
          apply Finset.sum_congr rfl
          intro k _
          rw [show w * (C (h.coeff k) * X ^ (k : ℕ)) =
            (w * X ^ (k : ℕ)) * C (h.coeff k) by ac_rfl, coeff_mul_C]
        have hsa := hsum v (a j) (by simpa only [degree_eq_natDegree hu.ne_zero, hs] using ha j)
        have hsg := hsum (u*v) (g j) (PowerSeries.degree_trunc_lt _ _ :
          (g j).degree < (↑n : WithBot ℕ))
        have hsc := hsum (u * X ^ n) (c j) (hc j)
        simp only [mul_assoc, ← pow_add] at hsc
        rw [← mul_assoc u] at hsc
        rw [hsa, hsg, hsc, ← coeff_add, ← coeff_add]
        simpa only [toeplitzColumns, add_assoc] using congrArg (fun q : K[X] => q.coeff (toeplitzDegree i)) heq

  rw [hfactor, Matrix.det_mul, hE]

end RationalToeplitz

end

section

/-! Sign of moving the middle block past the last block. -/

open scoped BigOperators

namespace RationalToeplitz

/-- Preserve each block's order while moving the middle block to the end. -/
def reorderBlocks (α β γ : Type*) : α ⊕ (β ⊕ γ) ≃ (α ⊕ γ) ⊕ β where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (.inl b) => .inr b
    | .inr (.inr c) => .inl (.inr c)
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr c) => .inr (.inr c)
    | .inr b => .inr (.inl b)
  left_inv := by rintro (a | b | c) <;> rfl
  right_inv := by rintro ((a | c) | b) <;> rfl

/-- Increasing degree coordinates for three consecutive blocks. -/
def orderedTriple (s n t : ℕ) : Fin s ⊕ (Fin n ⊕ Fin t) ≃ Fin (s+(n+t)) :=
  (Equiv.sumCongr (Equiv.refl _) (degreeIndex n t)).trans (degreeIndex s (n+t))

/-- Degree coordinates after moving the middle block to the end. -/
def reorderedTriple (s n t : ℕ) : ((Fin s ⊕ Fin t) ⊕ Fin n) ≃ Fin (s+(n+t)) :=
  ((Equiv.sumCongr (degreeIndex s t) (Equiv.refl _)).trans
    (degreeIndex (s+t) n)).trans (finCongr (by omega))

/-- Column permutation specified on ordinary coefficient indices. -/
def swapMiddleLast (s n t : ℕ) : Equiv.Perm (Fin (s+(n+t))) :=
  (orderedTriple s n t).symm.trans
    ((reorderBlocks (Fin s) (Fin n) (Fin t)).trans (reorderedTriple s n t))

/-- Each crossing of a middle and last column contributes one sign. -/
theorem sign_swapMiddleLast (s n t : ℕ) :
    (swapMiddleLast s n t).sign = (-1 : ℤˣ) ^ (n*t) := by
  classical
  let e := orderedTriple s n t
  let σ := swapMiddleLast s n t
  let crossing (i j : (Fin s ⊕ (Fin n ⊕ Fin t))) : Bool :=
    match i, j with
    | .inr (.inl _), .inr (.inr _) => true
    | _, _ => false
  have hσ (x : Fin s ⊕ (Fin n ⊕ Fin t)) :
      σ (e x) = reorderedTriple s n t (reorderBlocks (Fin s) (Fin n) (Fin t) x) := by
    change reorderedTriple s n t (reorderBlocks _ _ _ (e.symm (e x))) = _
    rw [Equiv.symm_apply_apply]
  have he (x : Fin s ⊕ (Fin n ⊕ Fin t)) : (e x : ℕ) = toeplitzDegree x := by
    rcases x with x | (x | x) <;> rfl
  have hr (x : Fin s ⊕ (Fin n ⊕ Fin t)) :
      (σ (e x) : ℕ) = (match x with
      | .inl a => (a : ℕ)
      | .inr (.inl b) => s+t+(b : ℕ)
      | .inr (.inr c) => s+(c : ℕ)) := by
    rw [hσ]
    rcases x with x | (x | x) <;> rfl
  have hpair (i j : Fin s ⊕ (Fin n ⊕ Fin t)) :
      (if e i < e j then if σ (e i) < σ (e j) then 1 else (-1 : ℤˣ) else 1) =
      if crossing i j then -1 else 1 := by
    by_cases h : e i < e j <;> by_cases h' : σ (e i) < σ (e j)
    all_goals
      simp only [h, h', ite_true, ite_false]
      simp only [Fin.lt_def, he, hr] at h h'
      rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
        simp [crossing, toeplitzDegree] at h h' ⊢ <;> omega
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  calc
    _ = ∏ j : Fin (s+(n+t)), ∏ i : Fin (s+(n+t)),
          if i < j then if σ i < σ j then 1 else (-1 : ℤˣ) else 1 := by
        apply Finset.prod_congr rfl
        intro j _
        rw [← Finset.prod_filter]
        congr 1
        ext i
        simp
    _ = ∏ j : (Fin s ⊕ (Fin n ⊕ Fin t)), ∏ i : (Fin s ⊕ (Fin n ⊕ Fin t)), if crossing i j then (-1 : ℤˣ) else 1 := by
        apply Fintype.prod_equiv e.symm
        intro j
        apply Fintype.prod_equiv e.symm
        intro i
        simpa only [Equiv.apply_symm_apply] using hpair (e.symm i) (e.symm j)
    _ = _ := by
        simp [crossing, Fintype.prod_sum_type, pow_mul]

end RationalToeplitz

end
