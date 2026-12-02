/- GID: D5/S3/QuantumContext/HossainTwoSquares
   generality: I
   mirror-B: D5/B/S3/QuantumContext/HossainTwoSquares
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The seven-context arrangement of two squares at a vertex has exact quantum value one plus three times the square root of three. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum value of Hossain's two squares at one vertex

Proposition S11(c) of arXiv:2612.00315v1 constructs the two-qubit strategy.
A sum of squares bounds all realizations and all odd signings from above.
-/

namespace D5.S3.QuantumContext.HossainTwoSquares

open Matrix
open scoped BigOperators Kronecker InnerProductSpace

noncomputable section

/-- An edge observable is a self-adjoint involution. -/
structure Observable (A : Type*) [Ring A] [StarRing A] where
  val : A
  self_adjoint : star val = val
  involution : val * val = 1

/-- The edges in cyclic order are `a, b, c, d`. Edges `a` and `d` meet at vertex 0. -/
structure Square (A : Type*) [Ring A] [StarRing A] where
  a : Observable A
  b : Observable A
  c : Observable A
  d : Observable A
  ab : Commute a.val b.val
  bc : Commute b.val c.val
  cd : Commute c.val d.val
  ad : Commute a.val d.val

/-- The two squares share vertex 0. These are all the cross-square commutations at 0. -/
structure Realization (A : Type*) [Ring A] [StarRing A] where
  left : Square A
  right : Square A
  aa : Commute left.a.val right.a.val
  ad : Commute left.a.val right.d.val
  da : Commute left.d.val right.a.val
  dd : Commute left.d.val right.d.val

section UpperBound

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- The seven context products, with the shared vertex first. -/
def Realization.context (H : Realization A) : Fin 7 → A :=
  ![(H.left.a.val * H.left.d.val) * (H.right.a.val * H.right.d.val),
    H.left.a.val * H.left.b.val, H.left.b.val * H.left.c.val,
    H.left.c.val * H.left.d.val, H.right.a.val * H.right.b.val,
    H.right.b.val * H.right.c.val, H.right.c.val * H.right.d.val]

private theorem square_bound (S : Square A) (ω : A →ₗ[ℝ] ℝ)
    (hω : ω 1 = 1) (hpos : ∀ x, 0 ≤ ω (star x * x)) :
    ω (S.a.val * S.b.val) + ω (S.b.val * S.c.val) + ω (S.c.val * S.d.val)
        - ω (S.a.val * S.d.val) / 2 ≤ 3 * Real.sqrt 3 / 2 := by
  let t : ℝ := Real.sqrt 3
  have ht : t * t = 3 := Real.mul_self_sqrt (by norm_num)
  have htpos : 0 < t := Real.sqrt_pos.2 (by norm_num)
  let X := S.a.val + S.c.val - t • S.b.val
  let Y := (2 : ℝ) • S.c.val - S.a.val - t • S.d.val
  have hX : star X = X := by
    simp [X, star_smul, S.a.self_adjoint, S.b.self_adjoint, S.c.self_adjoint]
  have hY : star Y = Y := by
    simp [Y, star_smul, S.a.self_adjoint, S.c.self_adjoint, S.d.self_adjoint]
  have hcert :
      (2 : ℝ) • (X * X) + Y * Y =
        (18 : ℝ) • (1 : A) -
          (4 * t) • (S.a.val * S.b.val + S.b.val * S.c.val + S.c.val * S.d.val) +
          (2 * t) • (S.a.val * S.d.val) := by
    calc
      _ = (3 * (t * t) + 9) • (1 : A) -
          (4 * t) • (S.a.val * S.b.val + S.b.val * S.c.val + S.c.val * S.d.val) +
          (2 * t) • (S.a.val * S.d.val) := by
        simp only [X, Y, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
          mul_smul_comm, S.a.involution, S.b.involution, S.c.involution,
          S.d.involution, ← S.ab.eq, ← S.bc.eq, ← S.cd.eq, ← S.ad.eq]
        module
      _ = _ := by rw [ht]; norm_num
  have hnonneg :
      0 ≤ ω ((18 : ℝ) • (1 : A) -
          (4 * t) • (S.a.val * S.b.val + S.b.val * S.c.val + S.c.val * S.d.val) +
          (2 * t) • (S.a.val * S.d.val)) := by
    rw [← hcert, map_add, map_smul]
    have hx := hpos X
    have hy := hpos Y
    rw [hX] at hx
    rw [hY] at hy
    simp only [smul_eq_mul]
    linarith
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hω] at hnonneg
  change _ ≤ 3 * t / 2
  apply le_of_mul_le_mul_left _ (show 0 < 4 * t by positivity)
  nlinarith only [ht, hnonneg]

omit [Algebra ℝ A] [StarModule ℝ A] in
private theorem central_product (a d : Observable A) (had : Commute a.val d.val) :
    star (a.val * d.val) = a.val * d.val ∧
      (a.val * d.val) * (a.val * d.val) = 1 := by
  constructor
  · rw [star_mul, a.self_adjoint, d.self_adjoint, had.eq]
  · calc
      (a.val * d.val) * (a.val * d.val) = (a.val * a.val) * (d.val * d.val) := by
        rw [mul_assoc, ← mul_assoc d.val, ← had.eq, mul_assoc a.val, ← mul_assoc]
      _ = 1 := by rw [a.involution, d.involution, one_mul]

omit [StarModule ℝ A] in
private theorem joint_nonneg (ω : A →ₗ[ℝ] ℝ) (hpos : ∀ z, 0 ≤ ω (star z * z))
    (x y : A) (hx : star x = x) (hy : star y = y)
    (hxx : x * x = 1) (hyy : y * y = 1) (hxy : Commute x y) :
    0 ≤ ω ((1 + x) * (1 + y)) := by
  let U := 1 + x
  let V := 1 + y
  have hxv : Commute x V := (Commute.one_right x).add_right hxy
  have huv : Commute U V := (Commute.one_left V).add_left hxv
  have hU : star U = U := by simp [U, hx]
  have hV : star V = V := by simp [V, hy]
  have hUU : U * U = (2 : ℝ) • U := by
    simp only [U, add_mul, mul_add, one_mul, mul_one, hxx]
    module
  have hVV : V * V = (2 : ℝ) • V := by
    simp only [V, add_mul, mul_add, one_mul, mul_one, hyy]
    module
  have hcert : star (U * V) * (U * V) = (4 : ℝ) • (U * V) := by
    calc
      _ = (U * U) * (V * V) := by
        rw [star_mul, hU, hV, ← huv.eq, mul_assoc, ← mul_assoc V, ← huv.eq,
          mul_assoc U, ← mul_assoc]
      _ = _ := by rw [hUU, hVV, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
  have h := hpos (U * V)
  rw [hcert, map_smul, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

omit [StarModule ℝ A] in
private theorem center_bound (ω : A →ₗ[ℝ] ℝ) (hω : ω 1 = 1)
    (hpos : ∀ z, 0 ≤ ω (star z * z)) (x y : A)
    (hx : star x = x) (hy : star y = y)
    (hxx : x * x = 1) (hyy : y * y = 1) (hxy : Commute x y) :
    (ω x + ω y) / 2 - ω (x * y) ≤ 1 := by
  have hp := joint_nonneg ω hpos x y hx hy hxx hyy hxy
  have hm := joint_nonneg ω hpos (-x) (-y) (by simp [hx]) (by simp [hy])
    (by rw [neg_mul_neg, hxx]) (by rw [neg_mul_neg, hyy]) hxy.neg_left.neg_right
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul_neg, map_add, map_neg, hω] at hp hm
  linarith only [hp, hm]

private theorem normalized_bound (H : Realization A) (ω : A →ₗ[ℝ] ℝ)
    (hω : ω 1 = 1) (hpos : ∀ z, 0 ≤ ω (star z * z)) :
    ω (H.left.a.val * H.left.b.val) + ω (H.left.b.val * H.left.c.val) +
      ω (H.left.c.val * H.left.d.val) + ω (H.right.a.val * H.right.b.val) +
      ω (H.right.b.val * H.right.c.val) + ω (H.right.c.val * H.right.d.val) -
      ω ((H.left.a.val * H.left.d.val) * (H.right.a.val * H.right.d.val)) ≤
        1 + 3 * Real.sqrt 3 := by
  obtain ⟨hx, hxx⟩ := central_product H.left.a H.left.d H.left.ad
  obtain ⟨hy, hyy⟩ := central_product H.right.a H.right.d H.right.ad
  have hc := center_bound ω hω hpos _ _ hx hy hxx hyy
    ((H.aa.mul_left H.da).mul_right (H.ad.mul_left H.dd))
  linarith only [square_bound H.left ω hω hpos, square_bound H.right ω hω hpos, hc]

omit [StarModule ℝ A] [StarRing A] in
private theorem smul_mul_smul (x y : A) (u v : ℝ) :
    (u • x) * (v • y) = (u * v) • (x * y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private def Observable.resign (x : Observable A) (u : ℝ) (hu : u * u = 1) : Observable A where
  val := u • x.val
  self_adjoint := by simp [star_smul, x.self_adjoint]
  involution := by rw [smul_mul_smul, hu, x.involution, one_smul]

omit [StarModule ℝ A] [StarRing A] in
private theorem commute_resigned {x y : A} (h : Commute x y) (u v : ℝ) :
    Commute (u • x) (v • y) := by
  change _ * _ = _ * _
  rw [smul_mul_smul, smul_mul_smul, h.eq, mul_comm u v]

/-- Transfer the three peripheral signs to edges, leaving the last edge fixed. -/
private def Square.resign (S : Square A) (u v w : ℝ)
    (hu : u * u = 1) (hv : v * v = 1) (hw : w * w = 1) : Square A where
  a := S.a.resign (u * (v * w)) (by
    calc
      _ = (u * u) * ((v * v) * (w * w)) := by ring
      _ = 1 := by simp [hu, hv, hw])
  b := S.b.resign (v * w) (by
    calc
      _ = (v * v) * (w * w) := by ring
      _ = 1 := by simp [hv, hw])
  c := S.c.resign w hw
  d := S.d
  ab := commute_resigned S.ab _ _
  bc := commute_resigned S.bc _ _
  cd := by
    change Commute (w • S.c.val) S.d.val
    simpa only [one_smul] using commute_resigned S.cd w 1
  ad := by
    change Commute ((u * (v * w)) • S.a.val) S.d.val
    simpa only [one_smul] using commute_resigned S.ad (u * (v * w)) 1

private theorem Square.resigned_products (S : Square A) (u v w : ℝ)
    (hu : u * u = 1) (hv : v * v = 1) (hw : w * w = 1) :
    let T := S.resign u v w hu hv hw
    T.a.val * T.b.val = u • (S.a.val * S.b.val) ∧
    T.b.val * T.c.val = v • (S.b.val * S.c.val) ∧
    T.c.val * T.d.val = w • (S.c.val * S.d.val) ∧
    T.a.val * T.d.val = (u * (v * w)) • (S.a.val * S.d.val) := by
  have hab : (u * (v * w)) * (v * w) = u := by
    calc
      _ = u * ((v * v) * (w * w)) := by ring
      _ = u := by simp [hv, hw]
  have hbc : (v * w) * w = v := by rw [mul_assoc, hw, mul_one]
  dsimp only [Square.resign, Observable.resign]
  rw [smul_mul_smul, smul_mul_smul, hab, hbc, smul_mul_assoc, smul_mul_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- For every odd sign pattern and every positive unital real linear functional, the
seven-context H₈ score is at most `1 + 3 * √3`. The star algebra has no dimension,
topology, or norm hypotheses. -/
private theorem upper_bound (H : Realization A) (ω : A →ₗ[ℝ] ℝ)
    (hω : ω 1 = 1) (hpos : ∀ z, 0 ≤ ω (star z * z))
    (ε : Fin 7 → ℝ) (hsign : ∀ v, ε v = 1 ∨ ε v = -1)
    (hodd : ∏ v, ε v = -1) :
    ∑ v, ε v * ω (H.context v) ≤ 1 + 3 * Real.sqrt 3 := by
  have hsq (v : Fin 7) : ε v * ε v = 1 := by
    rcases hsign v with h | h <;> simp [h]
  let leftSign := ε 1 * (ε 2 * ε 3)
  let rightSign := ε 4 * (ε 5 * ε 6)
  have hparity : ε 0 * (leftSign * rightSign) = -1 := by
    simpa [Fin.prod_univ_succ, mul_assoc, leftSign, rightSign] using hodd
  have hcenter : leftSign * rightSign = -ε 0 := by
    calc
      _ = (ε 0 * ε 0) * (leftSign * rightSign) := by rw [hsq, one_mul]
      _ = ε 0 * (ε 0 * (leftSign * rightSign)) := by rw [mul_assoc]
      _ = _ := by rw [hparity, mul_neg_one]
  let left := H.left.resign (ε 1) (ε 2) (ε 3) (hsq 1) (hsq 2) (hsq 3)
  let right := H.right.resign (ε 4) (ε 5) (ε 6) (hsq 4) (hsq 5) (hsq 6)
  let signed : Realization A :=
    { left := left
      right := right
      aa := commute_resigned H.aa leftSign rightSign
      ad := by
        change Commute (leftSign • H.left.a.val) H.right.d.val
        simpa only [one_smul] using commute_resigned H.ad leftSign 1
      da := by
        change Commute H.left.d.val (rightSign • H.right.a.val)
        simpa only [one_smul] using commute_resigned H.da 1 rightSign
      dd := H.dd }
  obtain ⟨hab, hbc, hcd, had⟩ :=
    H.left.resigned_products (ε 1) (ε 2) (ε 3) (hsq 1) (hsq 2) (hsq 3)
  obtain ⟨hpq, hqr, hrs, hps⟩ :=
    H.right.resigned_products (ε 4) (ε 5) (ε 6) (hsq 4) (hsq 5) (hsq 6)
  change left.a.val * left.b.val = _ at hab
  change left.b.val * left.c.val = _ at hbc
  change left.c.val * left.d.val = _ at hcd
  change left.a.val * left.d.val = leftSign • _ at had
  change right.a.val * right.b.val = _ at hpq
  change right.b.val * right.c.val = _ at hqr
  change right.c.val * right.d.val = _ at hrs
  change right.a.val * right.d.val = rightSign • _ at hps
  have hbound := normalized_bound signed ω hω hpos
  simp only [signed, hab, hbc, hcd, had, hpq, hqr, hrs, hps, smul_mul_smul,
    hcenter, map_smul, smul_eq_mul, neg_mul, sub_neg_eq_add] at hbound
  simp [Fin.sum_univ_succ, Realization.context]
  linarith only [hbound]

end UpperBound

/-- Context signs are all ±1 and their product is −1. -/
def OddSigning (sign : Fin 7 → ℝ) : Prop :=
  (∀ vertex, sign vertex = 1 ∨ sign vertex = -1) ∧ ∏ vertex, sign vertex = -1

/-- The edges in Proposition S11(c), in the paper's naming. -/
private inductive Edge
  | a | b | c | d | p | q | r | s

/-- The incident edges at each vertex of the cycles 01230 and 04560. -/
private def contextEdges (vertex : Fin 7) : List Edge :=
  ![[.a, .d, .p, .s], [.a, .b], [.b, .c], [.c, .d], [.p, .q], [.q, .r], [.r, .s]] vertex

private def Compatible {R : Type*} [Mul R] (observable : Edge → R) : Prop :=
  ∀ vertex, ((contextEdges vertex).map observable).Pairwise Commute

private def contextProduct {R : Type*} [Monoid R] (observable : Edge → R) (vertex : Fin 7) : R :=
  ((contextEdges vertex).map observable).prod

/-- The paper's only negative sign is on the context consisting of r and s. -/
private def paperSign (vertex : Fin 7) : ℝ :=
  if vertex = 6 then -1 else 1

private abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev BasisIndex := Fin 2 × Fin 2
private abbrev TwoQubitMatrix := Matrix BasisIndex BasisIndex ℂ

private def left (A : QubitMatrix) : TwoQubitMatrix :=
  A ⊗ₖ (1 : QubitMatrix)

private def right (A : QubitMatrix) : TwoQubitMatrix :=
  (1 : QubitMatrix) ⊗ₖ A

private lemma left_mul_right (A B : QubitMatrix) :
    left A * right B = A ⊗ₖ B := by
  simp [left, right, ← Matrix.mul_kronecker_mul]

private lemma right_mul_left (A B : QubitMatrix) :
    right B * left A = A ⊗ₖ B := by
  simp [left, right, ← Matrix.mul_kronecker_mul]

private lemma commute_left_right (A B : QubitMatrix) : Commute (left A) (right B) :=
  (left_mul_right A B).trans (right_mul_left A B).symm

private lemma left_sq (A : QubitMatrix) (hA : A * A = 1) :
    left A * left A = 1 := by
  simp [left, ← Matrix.mul_kronecker_mul, hA]

private lemma right_sq (A : QubitMatrix) (hA : A * A = 1) :
    right A * right A = 1 := by
  simp [right, ← Matrix.mul_kronecker_mul, hA]

/-- The real Pauli direction cos(theta) Z + sin(theta) X from (S5). -/
private def direction (theta : ℝ) : QubitMatrix :=
  !![(Real.cos theta : ℂ), (Real.sin theta : ℂ);
     (Real.sin theta : ℂ), -(Real.cos theta : ℂ)]

private lemma direction_hermitian (theta : ℝ) : (direction theta)ᴴ = direction theta := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [direction, Matrix.conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma direction_sq (theta : ℝ) : direction theta * direction theta = 1 := by
  have h : (Real.cos theta : ℂ) * (Real.cos theta : ℂ) +
      (Real.sin theta : ℂ) * (Real.sin theta : ℂ) = 1 := by
    exact_mod_cast (show Real.cos theta * Real.cos theta + Real.sin theta * Real.sin theta = 1 by
      simpa only [pow_two] using Real.cos_sq_add_sin_sq theta)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [direction, Matrix.mul_apply, Fin.sum_univ_two, h, add_comm,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

/-- The angles kπ/6 for k = 0 through 5. -/
private def angle (k : Fin 6) : ℝ := (k.val : ℝ) * Real.pi / 6

/-- Equation (S5) alternates the qubit with the parity of k. -/
private def chainObservable (k : Fin 6) : TwoQubitMatrix :=
  if k.val % 2 = 0 then left (direction (angle k)) else right (direction (angle k))

/-- The paper assigns e0 through e5 to a, b, c, d, q, r, and repeats d at p and a at s. -/
private def paperObservable : Edge → TwoQubitMatrix
  | .a | .s => chainObservable 0
  | .b => chainObservable 1
  | .c => chainObservable 2
  | .d | .p => chainObservable 3
  | .q => chainObservable 4
  | .r => chainObservable 5

/-- The normalized Bell vector (|00⟩ + |11⟩) / √2 in the product basis. -/
private def bellVector (index : BasisIndex) : ℂ :=
  if index.1 = index.2 then (Real.sqrt 2 : ℂ)⁻¹ else 0

private def expectation (vector : BasisIndex → ℂ) (observable : TwoQubitMatrix) : ℂ :=
  star vector ⬝ᵥ (observable *ᵥ vector)

private def score (observable : Edge → TwoQubitMatrix) (vector : BasisIndex → ℂ)
    (sign : Fin 7 → ℝ) : ℝ :=
  ∑ vertex, sign vertex * (expectation vector (contextProduct observable vertex)).re

private lemma bellCoefficient_sq :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← mul_inv, h, one_div]

private lemma bell_normalized : star bellVector ⬝ᵥ bellVector = 1 := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, bellVector, bellCoefficient_sq]

private lemma bell_tensor_expectation (A B : QubitMatrix) :
    expectation bellVector (A ⊗ₖ B) =
      (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) / 2 := by
  simp [expectation, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, bellVector]
  linear_combination
    (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) * bellCoefficient_sq

private lemma bell_direction_expectation (theta phi : ℝ) :
    expectation bellVector (direction theta ⊗ₖ direction phi) =
      (Real.cos theta : ℂ) * (Real.cos phi : ℂ) +
        (Real.sin theta : ℂ) * (Real.sin phi : ℂ) := by
  rw [bell_tensor_expectation]
  simp [direction]
  ring

private lemma chain_involution (k : Fin 6) :
    chainObservable k * chainObservable k = 1 := by
  unfold chainObservable
  split
  · exact left_sq _ (direction_sq _)
  · exact right_sq _ (direction_sq _)

private lemma paper_hermitian (edge : Edge) : (paperObservable edge)ᴴ = paperObservable edge := by
  cases edge <;>
    norm_num [paperObservable, chainObservable, left, right, Matrix.conjTranspose_kronecker,
      direction_hermitian]

private lemma paper_involution (edge : Edge) : paperObservable edge * paperObservable edge = 1 := by
  cases edge <;> exact chain_involution _

private lemma paper_compatible : Compatible paperObservable := by
  intro vertex
  fin_cases vertex <;>
    norm_num [contextEdges, paperObservable, chainObservable, List.pairwise_cons,
      commute_left_right, (commute_left_right _ _).symm, Commute.refl]

private lemma paper_oddSigning : OddSigning paperSign := by
  constructor
  · intro vertex
    by_cases h : vertex = 6 <;> simp [paperSign, h]
  · simp [paperSign]

private lemma center_product : contextProduct paperObservable 0 = 1 := by
  change left (direction (angle 0)) *
      (right (direction (angle 3)) * (right (direction (angle 3)) *
        (left (direction (angle 0)) * 1))) = 1
  rw [mul_one, ← mul_assoc (right _) (right _), right_sq _ (direction_sq _), one_mul,
    left_sq _ (direction_sq _)]

/-- The seven unsigned expectations in vertex order. -/
private def paperExpectations (vertex : Fin 7) : ℝ :=
  ![1, Real.sqrt 3 / 2, Real.sqrt 3 / 2, Real.sqrt 3 / 2,
    Real.sqrt 3 / 2, Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)] vertex

private lemma angle_values :
    angle 0 = 0 ∧ angle 1 = Real.pi / 6 ∧ angle 2 = Real.pi / 3 ∧
    angle 3 = Real.pi / 2 ∧ angle 4 = Real.pi - Real.pi / 3 ∧
    angle 5 = Real.pi - Real.pi / 6 := by
  repeat' constructor <;> norm_num [angle]
  all_goals ring

private lemma paper_context_expectation (vertex : Fin 7) :
    expectation bellVector (contextProduct paperObservable vertex) =
      (paperExpectations vertex : ℂ) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := angle_values
  fin_cases vertex
  · rw [show (⟨0, by decide⟩ : Fin 7) = 0 from rfl, center_product]
    simpa [expectation, paperExpectations] using bell_normalized
  all_goals
    norm_num [contextProduct, contextEdges, paperObservable, chainObservable, paperExpectations,
      left_mul_right, right_mul_left, bell_direction_expectation, h0, h1, h2, h3, h4, h5,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.cos_pi_div_three,
      Real.sin_pi_div_six, Real.sin_pi_div_three]
  all_goals ring

/-- The paper's two-qubit witness attains 1 + 3√3 with an odd context signing. -/
private theorem propositionS11c_attainment :
    (∀ edge, (paperObservable edge)ᴴ = paperObservable edge ∧
      paperObservable edge * paperObservable edge = 1) ∧
    Compatible paperObservable ∧
    star bellVector ⬝ᵥ bellVector = 1 ∧
    OddSigning paperSign ∧
    contextProduct paperObservable 0 = 1 ∧
    (∀ vertex, expectation bellVector (contextProduct paperObservable vertex) =
      (paperExpectations vertex : ℂ)) ∧
    score paperObservable bellVector paperSign = 1 + 3 * Real.sqrt 3 := by
  refine ⟨fun edge => ⟨paper_hermitian edge, paper_involution edge⟩, paper_compatible,
    bell_normalized, paper_oddSigning, center_product, paper_context_expectation, ?_⟩
  simp only [score, paper_context_expectation, Complex.ofReal_re]
  norm_num [Fin.sum_univ_succ, paperSign, paperExpectations]
  ring

section Quantum

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The seven-term signed expectation in a normalized positive state. -/
def quantumScore (H : Realization (E →L[ℂ] E)) (ω : (E →L[ℂ] E) →ₗ[ℂ] ℂ)
    (ε : Fin 7 → ℝ) : ℝ :=
  ∑ v, ε v * (ω (H.context v)).re

/-- Scores over complex Hilbert spaces in universe `u`, with every realization,
positive unital state and odd signing allowed. -/
def quantumScores : Set ℝ :=
  {x | ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (H : Realization (E →L[ℂ] E))
      (ω : (E →L[ℂ] E) →ₗ[ℂ] ℂ) (ε : Fin 7 → ℝ),
      ω 1 = 1 ∧ (∀ T, 0 ≤ (ω (star T * T)).re) ∧ OddSigning ε ∧
      quantumScore H ω ε = x}

private theorem upper_bound_hilbert (H : Realization (E →L[ℂ] E))
    (ω : (E →L[ℂ] E) →ₗ[ℂ] ℂ) (hω : ω 1 = 1)
    (hpos : ∀ T, 0 ≤ (ω (star T * T)).re)
    (ε : Fin 7 → ℝ) (hε : OddSigning ε) : quantumScore H ω ε ≤ 1 + 3 * Real.sqrt 3 := by
  let ωReal := Complex.reLm.comp (ω.restrictScalars ℝ)
  exact upper_bound H ωReal (by change (ω 1).re = 1; simp [hω]) hpos ε hε.1 hε.2

private def vectorFunctional (ψ : E) : (E →L[ℂ] E) →ₗ[ℂ] ℂ where
  toFun T := ⟪ψ, T ψ⟫_ℂ
  map_add' S T := by simp [inner_add_right]
  map_smul' c T := by simp [inner_smul_right]

private lemma vectorFunctional_positive (ψ : E) (T : E →L[ℂ] E) :
    0 ≤ (vectorFunctional ψ (star T * T)).re := by
  change 0 ≤ (⟪ψ, (star T) (T ψ)⟫_ℂ).re
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ) (x := T ψ)

private abbrev LiftedBasis := ULift.{u} BasisIndex

private def paperOperator :
    TwoQubitMatrix ≃⋆ₐ[ℂ] (EuclideanSpace ℂ LiftedBasis.{u} →L[ℂ] EuclideanSpace ℂ LiftedBasis.{u}) :=
  StarAlgEquiv.trans
    (StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ Equiv.ulift.symm) (fun _ => rfl))
    Matrix.toEuclideanCLM

private def bellState : EuclideanSpace ℂ LiftedBasis.{u} :=
  WithLp.toLp 2 (fun i => bellVector i.down)

private lemma bell_operator_expectation (M : TwoQubitMatrix) :
    vectorFunctional bellState.{u} (paperOperator.{u} M) = expectation bellVector M := by
  change ⟪bellState.{u}, paperOperator.{u} M bellState.{u}⟫_ℂ = _
  simp only [PiLp.inner_apply, RCLike.inner_apply']
  exact (Equiv.ulift.{u} : LiftedBasis.{u} ≃ BasisIndex).sum_comp
    (fun i => star (bellVector i) * (M *ᵥ bellVector) i)

private def liftedObservable (edge : Edge) :
    Observable (EuclideanSpace ℂ LiftedBasis.{u} →L[ℂ] EuclideanSpace ℂ LiftedBasis.{u}) where
  val := paperOperator (paperObservable edge)
  self_adjoint := (map_star paperOperator _).symm.trans
    (congrArg paperOperator (propositionS11c_attainment.1 edge).1)
  involution := (map_mul paperOperator _ _).symm.trans
    ((congrArg paperOperator (propositionS11c_attainment.1 edge).2).trans (map_one paperOperator))

private lemma lifted_commute {e f : Edge} (h : Commute (paperObservable e) (paperObservable f)) :
    Commute (liftedObservable.{u} e).val (liftedObservable.{u} f).val :=
  h.map paperOperator.{u}

private lemma paper_incident (v : Fin 7) :
    ((contextEdges v).map fun edge => (liftedObservable.{u} edge).val).Pairwise Commute := by
  rw [List.pairwise_map]
  exact ((List.pairwise_map.mp (propositionS11c_attainment.2.1 v))).imp
    (fun h => lifted_commute.{u} h)

private def paperRealization :
    Realization (EuclideanSpace ℂ LiftedBasis.{u} →L[ℂ] EuclideanSpace ℂ LiftedBasis.{u}) := by
  have center := paper_incident.{u} 0
  have leftFirst := paper_incident.{u} 1
  have leftSecond := paper_incident.{u} 2
  have leftThird := paper_incident.{u} 3
  have rightFirst := paper_incident.{u} 4
  have rightSecond := paper_incident.{u} 5
  have rightThird := paper_incident.{u} 6
  simp [contextEdges, List.pairwise_cons] at *
  exact
    { left := ⟨liftedObservable .a, liftedObservable .b, liftedObservable .c, liftedObservable .d,
        leftFirst, leftSecond, leftThird, center.1.1⟩
      right := ⟨liftedObservable .p, liftedObservable .q, liftedObservable .r, liftedObservable .s,
        rightFirst, rightSecond, rightThird, center.2.2⟩
      aa := center.1.2.1
      ad := center.1.2.2
      da := center.2.1.1
      dd := center.2.1.2 }

private lemma paper_context (v : Fin 7) :
    paperRealization.{u}.context v = paperOperator.{u} (contextProduct paperObservable v) := by
  fin_cases v <;>
    simp [Realization.context, paperRealization, liftedObservable, contextProduct, contextEdges,
      map_mul, mul_assoc]

private lemma paper_attains :
    quantumScore paperRealization.{u} (vectorFunctional bellState.{u}) paperSign =
      1 + 3 * Real.sqrt 3 := by
  simp only [quantumScore, paper_context, bell_operator_expectation]
  exact propositionS11c_attainment.2.2.2.2.2.2

/-- The H₈ score has an attained maximum over all Hilbert realizations,
normalized positive states and odd signings, in every universe. -/
theorem result : IsGreatest quantumScores.{u} (1 + 3 * Real.sqrt 3) := by
  constructor
  · refine ⟨EuclideanSpace ℂ LiftedBasis.{u}, inferInstance, inferInstance, inferInstance,
      paperRealization.{u}, vectorFunctional bellState.{u}, paperSign,
      ?_, vectorFunctional_positive _, propositionS11c_attainment.2.2.2.1, paper_attains⟩
    rw [← map_one paperOperator.{u}, bell_operator_expectation]
    simpa [expectation] using propositionS11c_attainment.2.2.1
  · rintro x ⟨E, _, _, _, H, ω, ε, hω, hpos, hε, rfl⟩
    exact upper_bound_hilbert H ω hω hpos ε hε

end Quantum

end

end D5.S3.QuantumContext.HossainTwoSquares
