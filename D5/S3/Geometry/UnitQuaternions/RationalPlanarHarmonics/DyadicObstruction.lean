/- GID: D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/DyadicObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/DyadicObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A mod-two annihilator coefficient forces twice as many rational phases as dyadic harmonics. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Polynomial.BigOperators

set_option autoImplicit false

open Complex Polynomial
open scoped BigOperators ComplexConjugate
open Polynomial GaussianInt
open scoped BigOperators
open GaussianInt
open Polynomial Complex

namespace D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics

variable {A : Type*} [Fintype A]

def moment (z : A → ℂ) (w : A → ℝ) (k : ℕ) : ℂ :=
  ∑ i : A, (w i : ℂ) * z i ^ k

private theorem centered_term (z : ℂ) (unit : conj z * z = 1) (m k : ℕ) :
    conj z ^ m * z ^ k =
      if k ≤ m then conj z ^ (m-k) else z ^ (k-m) := by
  have pair (j : ℕ) : conj z ^ j * z ^ j = 1 := by rw [← mul_pow, unit, one_pow]
  by_cases h : k ≤ m
  · rw [ite_eq_left h]
    have exponents : m - k + k = m := Nat.sub_add_cancel h
    calc
      _ = (conj z ^ (m-k) * conj z ^ k) * z ^ k := by rw [← pow_add, exponents]
      _ = conj z ^ (m-k) := by rw [mul_assoc, pair, mul_one]
  · rw [ite_eq_right h]
    have exponents : k - m + m = k := Nat.sub_add_cancel (le_of_lt (lt_of_not_ge h))
    calc
      _ = conj z ^ m * (z ^ (k-m) * z ^ m) := by rw [← pow_add, exponents]
      _ = (conj z ^ m * z ^ m) * z ^ (k-m) := by ring
      _ = z ^ (k-m) := by rw [pair, one_mul]

private theorem centered_moment (z : A → ℂ) (w : A → ℝ) (m k : ℕ)
    (unit : ∀ i, conj (z i) * z i = 1) (mass : moment z w 0 = 1)
    (vanish : ∀ a, 0 < a → a ≤ m → moment z w a = 0) (bound : k < 2*m) :
    (∑ i : A, (w i : ℂ) * (conj (z i) ^ m * z i ^ k)) =
      if k = m then 1 else 0 := by
  simp only [centered_term _ (unit _) m k]
  rcases lt_trichotomy k m with h | h | h
  · rw [ite_eq_right h.ne]
    simp only [ite_eq_left h.le]
    have zero := congrArg (conj : ℂ → ℂ)
      (vanish (m-k) (Nat.sub_pos_of_lt h) (Nat.sub_le _ _))
    simpa only [moment, map_sum, map_mul, map_pow, conj_ofReal, map_zero] using zero
  · subst k
    simpa [moment] using mass
  · rw [ite_eq_right h.ne']
    simp only [ite_eq_right (not_le_of_gt h)]
    exact vanish (k-m) (Nat.sub_pos_of_lt h) (by omega)

private theorem coeff_zero_of_moments (z : A → ℂ) (w : A → ℝ) (m : ℕ) (mpos : 0 < m)
    (unit : ∀ i, conj (z i) * z i = 1) (mass : moment z w 0 = 1)
    (vanish : ∀ a, 0 < a → a ≤ m → moment z w a = 0)
    (P : ℂ[X]) (degree : P.natDegree < 2*m) (roots : ∀ i, P.eval (z i) = 0) :
    P.coeff m = 0 := by
  have expand (i : A) :
      P.eval (z i) = ∑ k ∈ Finset.range (2*m), P.coeff k * z i ^ k :=
    P.eval_eq_sum_range' degree (z i)
  have centered :
      (∑ i : A, (w i : ℂ) * conj (z i)^m * P.eval (z i)) = P.coeff m := by
    simp only [expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ k ∈ Finset.range (2*m), P.coeff k *
          ∑ i : A, (w i : ℂ) * (conj (z i)^m * z i^k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ k ∈ Finset.range (2*m), P.coeff k * (if k = m then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [centered_moment z w m k unit mass vanish (Finset.mem_range.mp hk)]
      _ = P.coeff m := by
        simp [mul_ite, show m < 2*m by omega]
  rw [← centered]
  simp [roots]

private def parity : GaussianInt →+* ZMod 2 :=
  Zsqrtd.lift ⟨1, by decide⟩

private theorem parity_pair (a b : ℤ) : parity ⟨a,b⟩ = (a+b : ℤ) := by
  simp [parity]

private theorem add_one_degree (r : ℕ) : ((X+1 : (ZMod 2)[X])^r).natDegree ≤ r := by
  have degree : (X+1 : (ZMod 2)[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  simpa only [mul_one] using natDegree_pow_le_of_le r degree

private theorem parity_middle_coefficient (a : ℕ) :
    (((X+1 : (ZMod 2)[X])^(2*(2^a)-1)).coeff (2^a)) = 1 := by
  let m := (2 : ℕ)^a
  have positive : 0 < m := by positivity
  let rest : (ZMod 2)[X] := (X+1)^(m-1)
  have degree : rest.natDegree < m := (add_one_degree (m-1)).trans_lt (by omega)
  have frobenius : (X+1 : (ZMod 2)[X])^m = X^m + 1 := by
    simpa only [m, one_pow] using add_pow_char_pow (X : (ZMod 2)[X]) 1 2 a
  change ((X+1 : (ZMod 2)[X])^(2*m-1)).coeff m = 1
  rw [show 2*m-1 = m+(m-1) by omega, pow_add, frobenius, add_mul, one_mul, coeff_add,
    coeff_eq_zero_of_natDegree_lt degree, add_zero, coeff_X_pow_mul',
    ite_eq_left (Nat.le_refl m), Nat.sub_self]
  simp [coeff_zero_eq_eval_zero]

private theorem parity_X_sub_one : (X - 1 : (ZMod 2)[X]) = X + 1 := by
  have neg_one : -(1 : ZMod 2) = 1 := by decide
  have polynomial_neg_one : -(1 : (ZMod 2)[X]) = 1 := by
    rw [← C_1, ← map_neg, neg_one]
  rw [sub_eq_add_neg, polynomial_neg_one]

private theorem common_coordinates (x y : ℚ) :
    ∃ a b d : ℤ, 0 < d ∧ x = (a : ℚ)/d ∧ y = (b : ℚ)/d := by
  let a : ℤ := x.num * y.den
  let b : ℤ := y.num * x.den
  let d : ℤ := (x.den : ℤ) * y.den
  have dx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have dy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  refine ⟨a,b,d,by dsimp [d]; positivity, ?_, ?_⟩
  · calc
      x = (x.num : ℚ)/x.den := (Rat.num_div_den x).symm
      _ = (a : ℚ)/d := by dsimp [a,d]; push_cast; field_simp
  · calc
      y = (y.num : ℚ)/y.den := (Rat.num_div_den y).symm
      _ = (b : ℚ)/d := by dsimp [b,d]; push_cast; field_simp

theorem primitive_coordinates (x y : ℚ) (unit : x^2+y^2=1) :
    ∃ a b d : ℤ, 0 < d ∧ a.gcd b = 1 ∧ PythagoreanTriple a b d ∧
      x = (a : ℚ)/d ∧ y = (b : ℚ)/d := by
  obtain ⟨a,b,d,hd,hx,hy⟩ := common_coordinates x y
  have dh : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have triple : PythagoreanTriple a b d := by
    rw [hx,hy,div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 dh),one_mul] at unit
    rw [PythagoreanTriple, ← sq, ← sq, ← sq]
    exact_mod_cast unit
  have gcd_nonzero : a.gcd b ≠ 0 := by
    intro h
    obtain ⟨az,bz⟩ := Int.gcd_eq_zero_iff.mp h
    rw [az] at hx
    rw [bz] at hy
    simp [hx,hy] at unit
  let g : ℤ := (a.gcd b : ℕ)
  let a' := a/g
  let b' := b/g
  let d' := d/g
  have gpos : 0 < g := by
    dsimp [g]
    exact_mod_cast Nat.pos_of_ne_zero gcd_nonzero
  have aa : a' * g = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have bb : b' * g = b := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  have dd : d' * g = d := Int.ediv_mul_cancel triple.gcd_dvd
  have dpos : 0 < d' := by
    by_contra! h
    have not_pos := mul_nonpos_of_nonpos_of_nonneg h gpos.le
    rw [dd] at not_pos
    exact (not_lt_of_ge not_pos hd)
  have gq : (g : ℚ) ≠ 0 := by exact_mod_cast gpos.ne'
  refine ⟨a',b',d',dpos,Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero gcd_nonzero),
    triple.normalize, ?_, ?_⟩
  · rw [hx,← aa,← dd]
    push_cast
    exact mul_div_mul_right _ _ gq
  · rw [hy,← bb,← dd]
    push_cast
    exact mul_div_mul_right _ _ gq

private theorem residue (a : ℤ) : (a : ZMod 2) = ((a%2 : ℤ) : ZMod 2) :=
  (ZMod.intCast_mod a 2).symm

theorem primitive_parity {a b d : ℤ} (triple : PythagoreanTriple a b d)
    (coprime : a.gcd b = 1) :
    (d : ZMod 2) = 1 ∧ ((a+b : ℤ) : ZMod 2) = 1 := by
  have arithmetic := congrArg (fun i : ℤ => (i : ZMod 2)) triple.eq
  simp only [Int.cast_add,Int.cast_mul] at arithmetic ⊢
  rcases triple.even_odd_of_coprime coprime with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have a0 : (a : ZMod 2) = 0 := by rw [residue a,ha]; norm_num
    have b1 : (b : ZMod 2) = 1 := by rw [residue b,hb]; norm_num
    rw [a0,b1] at arithmetic ⊢
    have nd : (d : ZMod 2) ≠ 0 := by intro zero; simp [zero] at arithmetic
    refine ⟨?_, by simp⟩
    rcases Int.emod_two_eq_zero_or_one d with zero | one
    · exact (nd (by rw [residue d,zero]; norm_num)).elim
    · rw [residue d,one]; norm_num
  · have a1 : (a : ZMod 2) = 1 := by rw [residue a,ha]; norm_num
    have b0 : (b : ZMod 2) = 0 := by rw [residue b,hb]; norm_num
    rw [a1,b0] at arithmetic ⊢
    have nd : (d : ZMod 2) ≠ 0 := by intro zero; simp [zero] at arithmetic
    refine ⟨?_, by simp⟩
    rcases Int.emod_two_eq_zero_or_one d with zero | one
    · exact (nd (by rw [residue d,zero]; norm_num)).elim
    · rw [residue d,one]; norm_num

def rationalUnit (z : ℂ) : Prop :=
  ∃ x y : ℚ, x^2+y^2=1 ∧ z = Complex.mk x y

private theorem norm_product {z : ℂ} (h : rationalUnit z) : conj z * z = 1 := by
  obtain ⟨x,y,hxy,rfl⟩ := h
  have hx : (x : ℝ)^2 + (y : ℝ)^2 = 1 := by exact_mod_cast hxy
  apply Complex.ext
  · simpa only [mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add, one_re, pow_two] using hx
  · simp only [mul_im, conj_re, conj_im, one_im]
    ring

private theorem homogeneous_node {z : ℂ} (h : rationalUnit z) :
    ∃ num : GaussianInt, ∃ d : ℤ, parity num = 1 ∧ (d : ZMod 2) = 1 ∧
      (d : ℂ)*z = GaussianInt.toComplex num := by
  obtain ⟨x,y,hxy,rfl⟩ := h
  obtain ⟨a,b,d,positive,coprime,triple,hx,hy⟩ := primitive_coordinates x y hxy
  have parts := primitive_parity triple coprime
  have dn : (d : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have hxr : (x : ℝ) = (a : ℝ)/(d : ℝ) := by exact_mod_cast hx
  have hyr : (y : ℝ) = (b : ℝ)/(d : ℝ) := by exact_mod_cast hy
  refine ⟨⟨a,b⟩,d,by simpa only [parity_pair] using parts.2,parts.1,?_⟩
  apply Complex.ext
  · simp only [mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, GaussianInt.re_toComplex]
    rw [hxr]
    field_simp
  · simp only [mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, GaussianInt.im_toComplex]
    rw [hyr]
    field_simp

private theorem linear_degree {R : Type*} [Ring R] (c d : R) :
    (C c * X - C d).natDegree ≤ 1 := by
  have left : (C c * X).natDegree ≤ 1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le c 1
  have right : (C d).natDegree ≤ 1 := by rw [natDegree_C]; omega
  exact natDegree_sub_le_of_le left right

/-- Vanishing first dyadic-many harmonics requires at least twice as many rational unit phases. -/
theorem lower {A : Type*} [Fintype A] (z : A → ℂ) (w : A → ℝ) (a : ℕ)
    (rational : ∀ i, rationalUnit (z i)) (mass : moment z w 0 = 1)
    (vanish : ∀ k, 0 < k → k ≤ 2^a → moment z w k = 0) :
    2 * 2^a ≤ Fintype.card A := by
  classical
  let m := (2 : ℕ)^a
  have hpos : 0 < m := by positivity
  by_contra! small
  have hcount : Fintype.card A ≤ 2*m-1 := by omega
  let extra := 2*m-1-Fintype.card A
  have exact_degree : Fintype.card A + extra = 2*m-1 := by omega
  choose num d pn pd eqn using fun i => homogeneous_node (rational i)
  let factor (i : A) := (C (d i : GaussianInt) * X - C (num i))
  let P := (∏ i : A, factor i) * ((X : GaussianInt[X])-1)^extra
  have fact_deg : (∏ i : A, factor i).natDegree ≤ Fintype.card A := by
    calc
      _ ≤ ∑ i : A, (factor i).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _ : A, 1 := Finset.sum_le_sum fun i _ => linear_degree (d i : GaussianInt) (num i)
      _ = _ := by simp
  have extra_deg : (((X : GaussianInt[X])-1)^extra).natDegree ≤ extra := by
    have left : (X : GaussianInt[X]).natDegree ≤ 1 := by simp
    have right : (1 : GaussianInt[X]).natDegree ≤ 1 := by rw [natDegree_one]; omega
    have linear : ((X : GaussianInt[X])-1).natDegree ≤ 1 := natDegree_sub_le_of_le left right
    simpa only [mul_one] using natDegree_pow_le_of_le extra linear
  have degree : (P.map GaussianInt.toComplex).natDegree < 2*m := by
    refine natDegree_map_le.trans_lt ?_
    have hP : P.natDegree ≤ Fintype.card A + extra := natDegree_mul_le.trans (Nat.add_le_add fact_deg extra_deg)
    rw [exact_degree] at hP
    omega
  have roots (i : A) : (P.map GaussianInt.toComplex).eval (z i) = 0 := by
    simp only [P, Polynomial.map_mul, eval_mul, Polynomial.map_prod, eval_prod]
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [factor, eqn i]
  have complexZero := coeff_zero_of_moments z w m hpos
    (fun i => norm_product (rational i)) mass vanish _ degree roots
  have integerZero : P.coeff m = 0 := by
    rw [coeff_map, ← map_zero GaussianInt.toComplex] at complexZero
    exact GaussianInt.toComplex_injective complexZero
  have parityFactor (i : A) : (factor i).map parity = X+1 := by
    simp only [factor, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    have denImage : parity (d i : GaussianInt) = 1 := by
      rw [map_intCast]
      exact pd i
    rw [denImage, pn i, C_1, one_mul, parity_X_sub_one]
  have parityProduct : P.map parity = ((X+1 : (ZMod 2)[X])^(2*m-1)) := by
    simp only [P, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one, parityFactor, parity_X_sub_one, Finset.prod_const,
      Finset.card_univ, ← pow_add, exact_degree]
  have parityZero : (P.map parity).coeff m = 0 := by rw [coeff_map, integerZero, map_zero]
  rw [parityProduct, parity_middle_coefficient a] at parityZero
  exact one_ne_zero parityZero

end D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics
