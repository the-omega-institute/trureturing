/- GID: D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.Resultant.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.claim; result=D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.result; claim=D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.claim
   digest: The order-five binary GCD tensor on (5, 7) has resultant 91408 below totient bound 331776. -/

import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
Choudhury–Panigrahy, arXiv:2506.24053v2, Definitions 1.1 and 1.7 and
Conjecture 1. The order-five binary contractions have homogeneous degree
four, so the resultant uses degree parameters 4 and 4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.GCDTensor.ChoudhuryPanigrahyGCDTensorRefutation

open scoped BigOperators
open Polynomial

noncomputable section

/-- The five successive indices are the actual order-five GCD tensor indices. -/
private def entry (s : Fin 2 → ℕ) (i j k l h : Fin 2) : ℕ :=
  Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (s i) (s j)) (s k)) (s l)) (s h)

/-- Definition 1.7: all four trailing indices are ordered and independent. -/
def contraction {R : Type*} [CommRing R] (s : Fin 2 → ℕ) (i : Fin 2) :
    MvPolynomial (Fin 2) R :=
  ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2, ∑ h : Fin 2,
    MvPolynomial.C (entry s i j k l h : R) *
      MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l * MvPolynomial.X h

/-- Number of occurrences of the first variable in an ordered four-index term. -/
private def firstCount (j k l h : Fin 2) : ℕ :=
  (if j = 0 then 1 else 0) + (if k = 0 then 1 else 0) +
  (if l = 0 then 1 else 0) + (if h = 0 then 1 else 0)

/-- Coefficients of x^r y^(4-r), grouped from the actual ordered contraction. -/
private def coefficients (s : Fin 2 → ℕ) (i : Fin 2) (r : Fin 5) : ℕ :=
  ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2, ∑ h : Fin 2,
    if firstCount j k l h = r.val then entry s i j k l h else 0

/-- Coefficient representation of a fixed homogeneous binary quartic. -/
private def homogeneous {R : Type*} [CommRing R] (a : Fin 5 → R) : MvPolynomial (Fin 2) R :=
  ∑ r : Fin 5, MvPolynomial.C (a r) *
    MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (4-r.val)

private def affine {R : Type*} [CommRing R] (a : Fin 5 → R) : R[X] :=
  ∑ r : Fin 5, C (a r) * X ^ r.val

private theorem contraction_eq_homogeneous {R : Type*} [CommRing R] (s : Fin 2 → ℕ) (i : Fin 2) :
    contraction (R := R) s i = homogeneous (fun r => (coefficients s i r : R)) := by
  simp [contraction, homogeneous, coefficients, firstCount, Fin.sum_univ_succ, Nat.cast_add]
  ring

/-- Dehomogenization is exactly substitution (x,y) = (X,1). -/
private theorem dehomogenize_homogeneous {R : Type*} [CommRing R] (a : Fin 5 → R) :
    MvPolynomial.eval₂Hom (C : R →+* R[X]) ![X, 1] (homogeneous a) = affine a := by
  simp [homogeneous, affine]

private theorem affine_coeff {R : Type*} [CommRing R] (a : Fin 5 → R) (k : Fin 5) :
    (affine a).coeff k.val = a k := by
  fin_cases k <;> simp [affine, Fin.sum_univ_succ, coeff_X_pow, coeff_C_mul]

private theorem affine_coeff_0 {R : Type*} [CommRing R] (a : Fin 5 → R) :
    (affine a).coeff 0 = a 0 := affine_coeff a 0

private theorem affine_coeff_1 {R : Type*} [CommRing R] (a : Fin 5 → R) :
    (affine a).coeff 1 = a 1 := affine_coeff a 1

private theorem affine_coeff_2 {R : Type*} [CommRing R] (a : Fin 5 → R) :
    (affine a).coeff 2 = a 2 := affine_coeff a 2

private theorem affine_coeff_3 {R : Type*} [CommRing R] (a : Fin 5 → R) :
    (affine a).coeff 3 = a 3 := affine_coeff a 3

private theorem affine_coeff_4 {R : Type*} [CommRing R] (a : Fin 5 → R) :
    (affine a).coeff 4 = a 4 := affine_coeff a 4

/-- Fixed-degree 4,4 resultant, including the case of a dropped affine degree. -/
private def binaryResultant {R : Type*} [CommRing R] (a b : Fin 5 → R) : R :=
  (affine a).resultant (affine b) 4 4

/-- The fixed-degree resultant computed from the grouped contraction coefficients. -/
private def tensorDet {R : Type*} [CommRing R] (s : Fin 2 → ℕ) : R :=
  binaryResultant (fun r => (coefficients s 0 r : R))
    (fun r => (coefficients s 1 r : R))

private theorem tensorDet_is_contraction_resultant {R : Type*} [CommRing R] (s : Fin 2 → ℕ) :
    tensorDet (R := R) s =
      (MvPolynomial.eval₂Hom (C : R →+* R[X]) ![X,1] (contraction s 0)).resultant
        (MvPolynomial.eval₂Hom (C : R →+* R[X]) ![X,1] (contraction s 1)) 4 4 := by
  rw [contraction_eq_homogeneous, contraction_eq_homogeneous,
    dehomogenize_homogeneous, dehomogenize_homogeneous]
  rfl

/-- The fixed-degree resultant of the two ordered homogeneous contractions.
    Dehomogenization substitutes (x,y) = (X,1). -/
def orderedTensorDet {R : Type*} [CommRing R] (s : Fin 2 → ℕ) : R :=
  (MvPolynomial.eval₂Hom (C : R →+* R[X]) ![X,1] (contraction s 0)).resultant
    (MvPolynomial.eval₂Hom (C : R →+* R[X]) ![X,1] (contraction s 1)) 4 4

private def witness : Fin 2 → ℕ := ![5, 7]

private theorem witness_positive : ∀ i, 0 < witness i := by decide
private theorem witness_distinct : Function.Injective witness := by decide

private theorem witness_coefficients :
    coefficients witness 0 = ![1,4,6,4,5] ∧ coefficients witness 1 = ![7,4,6,4,1] := by
  constructor <;> funext r <;> fin_cases r <;> decide

private abbrev M4 := Matrix (Fin 4) (Fin 4) ℤ

private def flow : M4 := !![1,0,0,0; 4,1,0,0; 6,4,1,0; 4,6,4,1]
private def glow : M4 := !![7,0,0,0; 4,7,0,0; 6,4,7,0; 4,6,4,7]
private def fhigh : M4 := !![5,4,6,4; 0,5,4,6; 0,0,5,4; 0,0,0,5]
private def ghigh : M4 := !![1,4,6,4; 0,1,4,6; 0,0,1,4; 0,0,0,1]
private def reduction : M4 := !![-5,16,-40,80; 0,-5,16,-40; 0,0,-5,16; 0,0,0,-5]
private def remainder : M4 :=
  !![-34,112,-280,560; -16,30,-48,40; -24,80,-210,432; -16,40,-80,110]

private theorem high_cancel : fhigh + ghigh * reduction = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fhigh, ghigh, reduction, Matrix.mul_apply, Fin.sum_univ_four]

private theorem low_reduce : flow + glow * reduction = remainder := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flow, glow, reduction, remainder, Matrix.mul_apply, Fin.sum_univ_four]

private theorem ghigh_det : ghigh.det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [ghigh, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private theorem remainder_det : remainder.det = 91408 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [remainder, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private theorem block_determinant :
    (Matrix.fromBlocks flow glow fhigh ghigh).det = 91408 := by
  let Q : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ :=
    Matrix.fromBlocks 1 0 reduction 1
  have hQ : Q.det = 1 := by simp [Q]
  have hmul :
      Matrix.fromBlocks flow glow fhigh ghigh * Q =
        Matrix.fromBlocks remainder glow 0 ghigh := by
    simp [Q, Matrix.fromBlocks_multiply, high_cancel, low_reduce]
  calc
    _ = (Matrix.fromBlocks flow glow fhigh ghigh * Q).det := by
      rw [Matrix.det_mul, hQ, mul_one]
    _ = 91408 := by rw [hmul, Matrix.det_fromBlocks_zero₂₁, remainder_det, ghigh_det, mul_one]

set_option maxHeartbeats 2500000 in
private theorem witness_sylvester_blocks :
    Matrix.reindex (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm
      finSumFinEquiv.symm
      ((affine (![7,4,6,4,1] : Fin 5 → ℤ)).sylvester
        (affine ![1,4,6,4,5]) 4 4) =
      Matrix.fromBlocks flow glow fhigh ghigh := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply, Polynomial.sylvester,
      affine_coeff_0, affine_coeff_1, affine_coeff_2, affine_coeff_3, affine_coeff_4,
      flow, glow, fhigh, ghigh, Set.mem_Icc, Fin.addCases, finSumFinEquiv]

private theorem witness_det_int : tensorDet (R := ℤ) witness = 91408 := by
  have h0 : (fun r => (coefficients witness 0 r : ℤ)) = ![1,4,6,4,5] := by
    rw [witness_coefficients.1]
    funext r; fin_cases r <;> rfl
  have h1 : (fun r => (coefficients witness 1 r : ℤ)) = ![7,4,6,4,1] := by
    rw [witness_coefficients.2]
    funext r; fin_cases r <;> rfl
  rw [tensorDet, h0, h1, binaryResultant, resultant_comm]
  norm_num
  rw [resultant, ← Matrix.det_reindex_self
    (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm, witness_sylvester_blocks, block_determinant]

private theorem affine_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : Fin 5 → R) :
    (affine a).map φ = affine (fun r => φ (a r)) := by
  simp [affine, Polynomial.map_sum]

private theorem tensorDet_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Fin 2 → ℕ) : φ (tensorDet (R := R) s) = tensorDet (R := S) s := by
  have h (i : Fin 2) :
      (affine (fun r => (coefficients s i r : R))).map φ =
        affine (fun r => (coefficients s i r : S)) := by
    rw [affine_map]
    apply congrArg affine
    funext r
    exact map_natCast φ _
  unfold tensorDet binaryResultant
  rw [← resultant_map_map, h 0, h 1]

private theorem witness_det_real : tensorDet (R := ℝ) witness = 91408 := by
  rw [← tensorDet_map (Int.castRingHom ℝ), witness_det_int]
  norm_num

/-- The original ordinary Euler totient bound at (m,n)=(5,2). -/
def totientBound (s : Fin 2 → ℕ) : ℝ :=
  ∏ i : Fin 2, (Nat.totient (s i) : ℝ) ^ ((5-1)^(2-1) : ℕ)

private theorem witness_totient_bound : totientBound witness = 331776 := by
  have h5 : Nat.totient 5 = 4 := by decide
  have h7 : Nat.totient 7 = 6 := by decide
  norm_num [totientBound, witness, Fin.prod_univ_two, h5, h7]

/-- The exact order-five, dimension-two restriction of the lower-bound clause.
    The hypotheses are precisely distinctness and positivity of the ordered set. -/
def claim : Prop :=
  ∀ s : Fin 2 → ℕ, Function.Injective s → (∀ i, 0 < s i) →
    orderedTensorDet (R := ℝ) s ≥ totientBound s

private theorem witness_grouped_strict_reverse : tensorDet (R := ℝ) witness < totientBound witness := by
  rw [witness_det_real, witness_totient_bound]
  norm_num

private theorem witness_strict_reverse : orderedTensorDet (R := ℝ) witness < totientBound witness := by
  rw [orderedTensorDet, ← tensorDet_is_contraction_resultant]
  exact witness_grouped_strict_reverse

/-- The lower bound in Conjecture 1 fails at order five and dimension two. -/
theorem result : ¬ claim := by
  intro h
  exact (not_le_of_gt witness_strict_reverse) (h witness witness_distinct witness_positive)

end
end D5.S3.Arith.GCDTensor.ChoudhuryPanigrahyGCDTensorRefutation
