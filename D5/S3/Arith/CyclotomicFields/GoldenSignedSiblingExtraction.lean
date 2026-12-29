/- GID: D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction
   mirror-E: none(waiver:finite-signed-cyclotomic-coefficient-and-evaluation)
   anchors: []
   utility: none
   digest: Exact signed mod-five sibling refinement, prime-power coefficient and first-order coarse evaluation extraction. -/

import D5.S3.Arith.CyclotomicFields.GoldenAnalyticMoment
import D5.S3.Arith.CyclotomicFields.GoldenMonogenicTower
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators
open Polynomial
namespace D5.S3.Arith.CyclotomicFields.GoldenSignedSiblingExtraction

open D5.S3.Arith.CyclotomicFields.GoldenAnalyticMoment

/-- Actual signed refinement even when the fine cells are given in
their permuted sibling order. -/
theorem permuted_weight_refinement (p : ℕ) (m b : ZMod 5)
    (hp : (p : ZMod 5) ≠ 0) (hm : m ≠ 0) (k : Equiv.Perm (Fin p)) :
    (∑ j : Fin p, weight ((p : ZMod 5)*m) (b+m*((k j).val : ZMod 5))) =
      weight m b := by
  calc
    _ = ∑ j : Fin p, weight ((p : ZMod 5)*m) (b+m*(j.val : ZMod 5)) :=
      Equiv.sum_comp k (fun j : Fin p => weight ((p : ZMod 5)*m) (b+m*(j.val : ZMod 5)))
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => weight ((p : ZMod 5)*m) (b+m*(j : ZMod 5)))]
      exact weight_full_distribution p m b hp hm

/-- The literal fine signed coefficient, using the protected mod-five
weight and supplied cell residues and sibling permutation; the actual
Teichmüller orbit is the written supplier of these finite inputs. -/
def fineSignedCoefficient {R : Type*} [Ring R] {N p n : ℕ}
    (m : ZMod 5) (b : Fin N → Fin n → ZMod 5)
    (k : Fin N → Fin n → Equiv.Perm (Fin p))
    (tau : Fin n → R) (a : Fin N) (j : Fin p) : R :=
  ∑ t : Fin n, (weight ((p : ZMod 5)*m) (b a t + m*((k a t j).val : ZMod 5)) : R) * tau t

def coarseSignedCoefficient {R : Type*} [Ring R] {N n : ℕ}
    (m : ZMod 5) (b : Fin N → Fin n → ZMod 5)
    (tau : Fin n → R) (a : Fin N) : R :=
  ∑ t : Fin n, (weight m (b a t) : R) * tau t

/-- Coarse signed coefficients are exactly the sums of their actual
permuted fine sibling coefficients, not an unconstrained surrogate. -/
theorem signed_coefficient_refinement {R : Type*} [Ring R] {N p n : ℕ}
    (m : ZMod 5) (hp : (p : ZMod 5) ≠ 0) (hm : m ≠ 0)
    (b : Fin N → Fin n → ZMod 5)
    (k : Fin N → Fin n → Equiv.Perm (Fin p))
    (tau : Fin n → R) (a : Fin N) :
    (∑ j : Fin p, fineSignedCoefficient m b k tau a j) =
      coarseSignedCoefficient m b tau a := by
  unfold fineSignedCoefficient coarseSignedCoefficient
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_mul, ← Int.cast_sum, permuted_weight_refinement p m (b a t) hp hm (k a t)]

private theorem constant_pow_gap {K : Type*} [Field K] (N j : ℕ) (hN : 0<N) :
    ((1+(X:K[X])^N)^j).coeff 0 = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero, ih, Polynomial.coeff_add]
    simp [hN.ne]

private theorem first_gap_coeff {K : Type*} [Field K] (a N j : ℕ) (ha : a<N) :
    (((1+(X:K[X]))^a) * (1+X^N)^j).coeff N = (j : K) := by
  induction j with
  | zero =>
    simp [Polynomial.coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt ha]
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_add, mul_one, Polynomial.coeff_add, ih]
    rw [Polynomial.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.mul_coeff_zero, Polynomial.coeff_one_add_X_pow,
      constant_pow_gap N j (by omega)]
    simp

/-- Exact Lucas sibling coefficient using the protected prime-power
cyclotomic polynomial identity; proved directly in characteristic p. -/
theorem sibling_monomial_coeff {K : Type*} [Field K] (p r a j : ℕ)
    [Fact p.Prime] [CharP K p] (ha : a<p^r) :
    ((1+(X:K[X]))^(a+j*p^r)).coeff (p^r) = (j : K) := by
  rw [pow_add, mul_comm j (p^r), pow_mul,
    GoldenMonogenicTower.cyclotomic_power_char p r]
  exact first_gap_coeff a (p^r) j ha

noncomputable def signedSiblingPoly {K : Type*} [Field K] (N p n : ℕ)
    (m : ZMod 5) (b : Fin N → Fin n → ZMod 5)
    (k : Fin N → Fin n → Equiv.Perm (Fin p)) (tau : Fin n → K) : K[X] :=
  ∑ a : Fin N, ∑ j : Fin p,
    C (fineSignedCoefficient m b k tau a j) * (1+X)^(a.val+j.val*N)

def signedSiblingMoment {R : Type*} [Ring R] {N p n : ℕ}
    (m : ZMod 5) (b : Fin N → Fin n → ZMod 5)
    (k : Fin N → Fin n → Equiv.Perm (Fin p)) (tau : Fin n → R) : R :=
  ∑ a : Fin N, ∑ j : Fin p, (j.val : R)*fineSignedCoefficient m b k tau a j

/-- The actual signed sibling polynomial's first coefficient beyond
the coarse horizon equals its literal weighted sibling moment. -/
theorem signed_sibling_lucas {K : Type*} [Field K] (p r n : ℕ)
    [Fact p.Prime] [CharP K p]
    (m : ZMod 5) (b : Fin (p^r) → Fin n → ZMod 5)
    (k : Fin (p^r) → Fin n → Equiv.Perm (Fin p)) (tau : Fin n → K) :
    (signedSiblingPoly (p^r) p n m b k tau).coeff (p^r) =
      signedSiblingMoment m b k tau := by
  unfold signedSiblingPoly signedSiblingMoment
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  rw [sibling_monomial_coeff p r a.val j.val a.isLt, mul_comm]

private theorem square_zero_power {R : Type*} [CommRing R] (e : R)
    (he : e*e=0) (j : ℕ) : (1+e)^j = 1+(j:R)*e := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1+(j:R)*e)*(1+e) = 1+((j:R)+1)*e+(j:R)*(e*e) := by ring
      _ = _ := by rw [he]; ring

private theorem killed_power {R : Type*} [CommRing R] (e u : R)
    (h : e*(u-1)=0) (a : ℕ) : e*u^a=e := by
  have heu : e*u=e := by
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, ← mul_assoc, ih, heu]

def fineSignedEval {R : Type*} [CommRing R] {N p n : ℕ}
    (u : R) (m : ZMod 5) (b : Fin N → Fin n → ZMod 5)
    (k : Fin N → Fin n → Equiv.Perm (Fin p)) (tau : Fin n → R) : R :=
  ∑ a : Fin N, ∑ j : Fin p,
    fineSignedCoefficient m b k tau a j * u^(a.val+j.val*N)

def coarseSignedEval {R : Type*} [CommRing R] {N n : ℕ}
    (u : R) (m : ZMod 5) (b : Fin N → Fin n → ZMod 5)
    (tau : Fin n → R) : R :=
  ∑ a : Fin N, coarseSignedCoefficient m b tau a * u^a.val

/-- Exact finite first-order evaluation of the actual signed row.
The actual normalized p-power increment is supplied by u^N=1+e;
the square-zero and annihilation identities eliminate all higher terms. -/
theorem signed_sibling_evaluation {R : Type*} [CommRing R] {N p n : ℕ}
    (u e : R) (hu : u^N=1+e) (he : e*e=0) (hk : e*(u-1)=0)
    (m : ZMod 5) (hp : (p:ZMod 5)≠0) (hm : m≠0)
    (b : Fin N → Fin n → ZMod 5)
    (k : Fin N → Fin n → Equiv.Perm (Fin p)) (tau : Fin n → R) :
    fineSignedEval u m b k tau =
      coarseSignedEval u m b tau + e*signedSiblingMoment m b k tau := by
  unfold fineSignedEval coarseSignedEval signedSiblingMoment
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← signed_coefficient_refinement m hp hm b k tau a, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, mul_comm j.val N, pow_mul, hu, square_zero_power e he]
  have hkill := killed_power e u hk a.val
  calc
    _ = fineSignedCoefficient m b k tau a j*u^a.val +
        (e*u^a.val)*((j.val:R)*fineSignedCoefficient m b k tau a j) := by ring
    _ = _ := by rw [hkill]

/-- Exact finite normalized evaluation at modulus p^(r+2), under the
literal normalized prime-power unit increment. The actual p-adic
Fibonacci value and coarse factor preparation are separate written inputs. -/
theorem signed_sibling_normalized_eval (p r n : ℕ)
    (m : ZMod 5) (hp : (p:ZMod 5)≠0) (hm : m≠0)
    (b : Fin (p^r) → Fin n → ZMod 5)
    (k : Fin (p^r) → Fin n → Equiv.Perm (Fin p))
    (tau : Fin n → ZMod (p^(r+2)))
    (hu : ((1+(p:ZMod (p^(r+2))))^(p^r)) =
      1+(p:ZMod (p^(r+2)))^(r+1)) :
    fineSignedEval (1+(p:ZMod (p^(r+2)))) m b k tau =
      coarseSignedEval (1+(p:ZMod (p^(r+2)))) m b tau +
        (p:ZMod (p^(r+2)))^(r+1)*signedSiblingMoment m b k tau := by
  have hz : (p:ZMod (p^(r+2)))^(r+2)=0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have he : (p:ZMod (p^(r+2)))^(r+1)*(p:ZMod (p^(r+2)))^(r+1)=0 := by
    rw [← pow_add, show r+1+(r+1)=r+2+r by omega, pow_add (p:ZMod (p^(r+2))) (r+2) r, hz, zero_mul]
  have hk : (p:ZMod (p^(r+2)))^(r+1)*(1+(p:ZMod (p^(r+2)))-1)=0 := by
    calc
      _ = (p:ZMod (p^(r+2)))^(r+1)*p := by ring
      _ = _ := by rw [← pow_succ, hz]
  exact signed_sibling_evaluation _ _ hu he hk m hp hm b k tau

end D5.S3.Arith.CyclotomicFields.GoldenSignedSiblingExtraction
