/- GID: D5/S3/Combinatorics/BinomialBases/BacherChapman
   generality: I
   mirror-B: D5/B/S3/Combinatorics/BinomialBases/BacherChapman
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Charpoly.Basic, mathlib/module/Mathlib.Algebra.CharP.Lemmas]
   utility: kind=none
   digest: Characteristic polynomials of symmetric Pascal matrices at and above a prime power. -/

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Symmetric Pascal matrices modulo a prime

Roland Bacher and Robin Chapman, *Symmetric Pascal matrices modulo p*,
arXiv:math/0212144v2, Conjecture 1.6, printed page 4.
-/

open Matrix Polynomial

namespace BacherChapman

variable {R : Type*}

/-- The symmetric Pascal matrix of order `n`, with indices starting at zero. -/
def pascal (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j => ((i.val + j.val).choose i.val : R)

/-- The integral polynomial used as the same correction at every prime and prime power. -/
noncomputable def correction (k : ℕ) : Polynomial ℤ :=
  det (((X : Polynomial ℤ) ^ 4 - 2 * X) • (1 : Matrix (Fin k) (Fin k) (Polynomial ℤ)) +
    (1 - 2 * (X : Polynomial ℤ) ^ 3) • (C : ℤ →+* Polynomial ℤ).mapMatrix (pascal ℤ k))

private theorem frobenius {p : ℕ} [Fact p.Prime] (e : ℕ) :
    (1 + X : Polynomial (ZMod p)) ^ (p ^ e) = 1 + X ^ (p ^ e) := by
  simpa using add_pow_expChar_pow (1 : Polynomial (ZMod p)) X p e

private theorem pascal_period {p : ℕ} [Fact p.Prime] (e i j : ℕ) (hi : i < p ^ e) :
    ((i + (p ^ e + j)).choose i : ZMod p) = ((i + j).choose i : ZMod p) := by
  let q := p ^ e
  change ((i + (q + j)).choose i : ZMod p) = ((i + j).choose i : ZMod p)
  have hp : (1 + X : Polynomial (ZMod p)) ^ (i + (q + j)) =
      (1 + X ^ q) * (1 + X) ^ (i + j) := by
    rw [show i + (q + j) = q + (i + j) by omega, pow_add, frobenius]
  have hqi : ¬q ≤ i := by exact not_le_of_gt hi
  simpa [add_mul, coeff_X_pow_mul', hqi, coeff_one_add_X_pow] using
    congrArg (fun f : Polynomial (ZMod p) => f.coeff i) hp

private theorem pascal_double {p : ℕ} [Fact p.Prime] (e i j : ℕ) (hij : i + j < p ^ e) :
    (((p ^ e + i) + (p ^ e + j)).choose (p ^ e + i) : ZMod p) =
      2 * ((i + j).choose i : ZMod p) := by
  let q := p ^ e
  change (((q + i) + (q + j)).choose (q + i) : ZMod p) = 2 * ((i + j).choose i : ZMod p)
  have hp : (1 + X : Polynomial (ZMod p)) ^ ((q + i) + (q + j)) =
      (1 + 2 * X ^ q + X ^ (q + q)) * (1 + X) ^ (i + j) := by
    rw [show (q + i) + (q + j) = q + q + (i + j) by omega, pow_add, pow_add, frobenius,
      pow_add X]
    ring
  have h0 : i + j < q + i := by omega
  have h1 : ¬q + q ≤ q + i := by omega
  have h2 : q + i - q = i := by omega
  have h3 : q ≤ q + i := by omega
  simpa [add_mul, mul_assoc, coeff_X_pow_mul', h1, h2, h3, coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt h0] using
    congrArg (fun f : Polynomial (ZMod p) => f.coeff (q + i)) hp

private theorem pascal_symm [Semiring R] (n : ℕ) (i j : Fin n) :
    pascal R n i j = pascal R n j i := by
  unfold pascal
  simp only [of_apply]
  rw [Nat.add_comm i.val j.val, Nat.choose_symm_add]

private def inclusion (R : Type*) [Zero R] [One R] {q k : ℕ} (h : k ≤ q) :
    Matrix (Fin q) (Fin k) R :=
  of fun i j => if i = Fin.castLE h j then 1 else 0

private theorem mul_inclusion [Semiring R] {q k m : ℕ} (h : k ≤ q)
    (A : Matrix (Fin m) (Fin q) R) (i : Fin m) (j : Fin k) :
    (A * inclusion R h) i j = A i (Fin.castLE h j) := by
  classical
  simp [Matrix.mul_apply, inclusion, mul_ite]

private theorem inclusion_transpose_mul [Semiring R] {q k m : ℕ} (h : k ≤ q)
    (A : Matrix (Fin q) (Fin m) R) (i : Fin k) (j : Fin m) :
    ((inclusion R h)ᵀ * A) i j = A (Fin.castLE h i) j := by
  classical
  simp [Matrix.mul_apply, inclusion, ite_mul]

private theorem pascal_blocks {p : ℕ} [Fact p.Prime] (e k : ℕ) (h : 2 * k ≤ p ^ e) :
    reindex finSumFinEquiv.symm finSumFinEquiv.symm (pascal (ZMod p) (p ^ e + k)) =
      fromBlocks (pascal (ZMod p) (p ^ e))
        (pascal (ZMod p) (p ^ e) * inclusion (ZMod p) (by omega : k ≤ p ^ e))
        ((inclusion (ZMod p) (by omega : k ≤ p ^ e))ᵀ * pascal (ZMod p) (p ^ e))
        ((2 : ZMod p) • pascal (ZMod p) k) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rw [fromBlocks_apply₁₂, mul_inclusion]
    exact pascal_period e i.val j.val i.isLt
  · rw [fromBlocks_apply₂₁, inclusion_transpose_mul]
    change pascal (ZMod p) (p ^ e + k) (Fin.natAdd (p ^ e) i) (Fin.castAdd k j) = _
    rw [pascal_symm _ (Fin.natAdd (p ^ e) i) _,
      pascal_symm _ (Fin.castLE _ i) _]
    exact pascal_period e j.val i.val j.isLt
  · exact pascal_double e _ _ (by have := i.isLt; have := j.isLt; omega)

private theorem coeff_pascal_column {p : ℕ} [Fact p.Prime] (e j : ℕ) (hj : j < p ^ e)
    (i : ℕ) (hi : i < p ^ e) :
    ((1 - X : Polynomial (ZMod p)) ^ (p ^ e - 1 - j)).coeff i = ((i + j).choose i : ZMod p) := by
  let q := p ^ e
  change ((1 - X : Polynomial (ZMod p)) ^ (q - 1 - j)).coeff i = ((i + j).choose i : ZMod p)
  induction j generalizing i with
  | zero =>
    have hq : 0 < q := hj
    have hbase : (1 - X : Polynomial (ZMod p)) ^ (q - 1) =
        ∑ a ∈ Finset.range q, (X : Polynomial (ZMod p)) ^ a := by
      have hne : (1 - X : Polynomial (ZMod p)) ≠ 0 := by
        intro he
        have hh := congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) he
        simp at hh
      apply mul_right_cancel₀ hne
      rw [← pow_succ, show q - 1 + 1 = q by omega, geom_sum_mul_neg]
      simpa [q] using sub_pow_expChar_pow (1 : Polynomial (ZMod p)) X (p := p) (n := e)
    rw [Nat.sub_zero, hbase, finsetSum_coeff]
    simp [coeff_X_pow, show i < q from hi]
  | succ j ih =>
    let f := (1 - X : Polynomial (ZMod p)) ^ (q - 1 - (j + 1))
    have hf : (1 - X : Polynomial (ZMod p)) ^ (q - 1 - j) = f - X * f := by
      rw [show q - 1 - j = (q - 1 - (j + 1)) + 1 by omega, pow_succ', sub_mul, one_mul]
    have hj' : j < q := by omega
    change f.coeff i = _
    induction i with
    | zero =>
      simpa [hf, coeff_mul] using ih hj' 0 (by omega)
    | succ i ih' =>
      have hi' : i < q := by omega
      have hc := ih hj' (i + 1) hi
      rw [hf, coeff_sub, coeff_X_mul] at hc
      have hchoose := Nat.choose_succ_succ (i + 1 + j) i
      rw [show i + 1 + (j + 1) = i + 1 + j + 1 by omega, hchoose, Nat.cast_add,
        show i + 1 + j = i + (j + 1) by omega, ← ih' hi']
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)

private noncomputable def action [CommRing R] (d : ℕ) : Polynomial R →ₗ[R] Polynomial R :=
  (MvPolynomial.aeval ![1, 1 - X]).toLinearMap.comp (homogenizeLM d)

private theorem action_mul [CommRing R] {d e : ℕ} {f g : Polynomial R}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e) :
    action (d + e) (f * g) = action d f * action e g := by
  change MvPolynomial.aeval _ ((f * g).homogenize (d + e)) = _
  rw [homogenize_mul _ _ hf hg, map_mul]
  rfl

private theorem action_monomial [CommRing R] {d j : ℕ} (h : j ≤ d) :
    action d ((X : Polynomial R) ^ j) = (1 - X) ^ (d - j) := by
  change MvPolynomial.aeval ![1, 1 - X] ((X ^ j : Polynomial R).homogenize d) = _
  simp [homogenize_X_pow h]

private theorem action_one [CommRing R] (d : ℕ) :
    action d (1 : Polynomial R) = (1 - X) ^ d := by
  simpa using (action_monomial (R := R) (j := 0) (Nat.zero_le d))

private theorem one_sub_X_degree [CommRing R] : (1 - X : Polynomial R).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)

private theorem pow_degree [CommRing R] {f : Polynomial R} (hf : f.natDegree ≤ 1) (n : ℕ) :
    (f ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hf)

private theorem action_one_sub_X [CommRing R] (a : ℕ) :
    action a ((1 - X : Polynomial R) ^ a) = (-X) ^ a := by
  induction a with
  | zero => simp [action_one]
  | succ a ih =>
    rw [pow_succ, action_mul (pow_degree one_sub_X_degree a) one_sub_X_degree, ih, pow_succ]
    rw [map_sub, action_one, ← pow_one (X : Polynomial R), action_monomial le_rfl]
    ring

private theorem action_twice_column [CommRing R] (a b : ℕ) :
    action (a + b) ((1 - X : Polynomial R) ^ a * X ^ b) = (-X) ^ a := by
  rw [action_mul (pow_degree one_sub_X_degree a)
    (pow_degree natDegree_X_le b), action_one_sub_X, action_monomial le_rfl, Nat.sub_self, pow_zero,
    mul_one]

private theorem action_column_product {p : ℕ} [Fact p.Prime] (e : ℕ)
    (f : Polynomial (ZMod p)) (hf : f.natDegree < p ^ e) (i : Fin (p ^ e)) :
    (action (p ^ e - 1) f).coeff i.val =
      (pascal (ZMod p) (p ^ e) *ᵥ fun j => f.coeff j.val) i := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
  rw [map_sum, finsetSum_coeff, Matrix.mulVec, dotProduct]
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    (action (p ^ e - 1) (C (f.coeff j) * X ^ j)).coeff i.val) (p ^ e)]
  apply Finset.sum_congr rfl
  intro j _
  have hj' := j.isLt
  have hC (g : Polynomial (ZMod p)) (c : ZMod p) :
      action (p ^ e - 1) (C c * g) = C c * action (p ^ e - 1) g := by
    simp [C_mul']
  rw [hC, action_monomial (by omega), coeff_C_mul, coeff_pascal_column e j.val hj' i.val i.isLt]
  simp [pascal, mul_comm]

private theorem pascal_square_apply {p : ℕ} [Fact p.Prime] (e : ℕ)
    (i j : Fin (p ^ e)) :
    (pascal (ZMod p) (p ^ e) ^ 2) i j =
      (((-X : Polynomial (ZMod p)) ^ (p ^ e - 1 - j.val)) * (1 - X) ^ j.val).coeff i.val := by
  have hd : p ^ e - 1 - j.val + j.val = p ^ e - 1 := by have := j.isLt; omega
  have hf : (((1 - X : Polynomial (ZMod p)) ^ (p ^ e - 1 - j.val))).natDegree < p ^ e :=
    (pow_degree one_sub_X_degree _).trans_lt (by have := j.isLt; omega)
  have hm := action_column_product e _ hf i
  have ht : action (p ^ e - 1) ((1 - X : Polynomial (ZMod p)) ^ (p ^ e - 1 - j.val)) =
      (-X) ^ (p ^ e - 1 - j.val) * (1 - X) ^ j.val := by
    have ht := action_mul (R := ZMod p) (g := 1) (e := j.val)
      (pow_degree one_sub_X_degree (p ^ e - 1 - j.val)) (by simp)
    rw [hd, mul_one, action_one_sub_X, action_one] at ht
    exact ht
  rw [ht] at hm
  simpa [pow_two, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    coeff_pascal_column e j.val j.isLt, pascal, of_apply] using hm.symm

private theorem pascal_cube {p : ℕ} [Fact p.Prime] (e : ℕ) :
    pascal (ZMod p) (p ^ e) ^ 3 = 1 := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  have hsign : (-1 : ZMod p) ^ (p ^ e - 1) = 1 := by
    have hf := sub_pow_expChar_pow (0 : ZMod p) 1 (p := p) (n := e)
    simp only [zero_sub, zero_pow hq.ne', one_pow] at hf
    rw [← show p ^ e - 1 + 1 = p ^ e by omega, pow_succ] at hf
    exact mul_right_cancel₀ (neg_ne_zero.mpr one_ne_zero) (hf.trans (one_mul _).symm)
  ext i j
  let a := p ^ e - 1 - j.val
  let b := j.val
  have hd : a + b = p ^ e - 1 := by dsimp [a, b]; have := j.isLt; omega
  let f : Polynomial (ZMod p) := (-X) ^ a * (1 - X) ^ b
  have hf : f.natDegree < p ^ e := by
    apply (natDegree_mul_le.trans (Nat.add_le_add
      (pow_degree (by simpa only [natDegree_neg] using (natDegree_X_le (R := ZMod p))) _) (pow_degree one_sub_X_degree _))).trans_lt
    omega
  have ht : action (p ^ e - 1) f = X ^ b := by
    have hs : (-1 : ZMod p) ^ (a + b) = 1 := hd ▸ hsign
    have hC (g : Polynomial (ZMod p)) (c : ZMod p) :
        action (p ^ e - 1) (C c * g) = C c * action (p ^ e - 1) g := by simp [C_mul']
    dsimp [f]
    have hneg : (-1 : Polynomial (ZMod p)) = C (-1) := by simp
    rw [neg_pow, hneg, ← map_pow C, mul_assoc, hC]
    have he : action (p ^ e - 1) (X ^ a * (1 - X : Polynomial (ZMod p)) ^ b) = (-X) ^ b := by
      rw [mul_comm, ← show b + a = p ^ e - 1 by omega, action_twice_column]
    have hb : (-X : Polynomial (ZMod p)) ^ b = C ((-1) ^ b) * X ^ b := by
      rw [neg_pow, hneg, ← map_pow C]
    rw [he, hb, ← mul_assoc, ← map_mul, ← pow_add, hs, C_1, one_mul]
  have hm := action_column_product e f hf i
  rw [ht] at hm
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ', Matrix.mul_apply]
  simpa only [f, a, b, Matrix.mulVec, dotProduct, pascal_square_apply, coeff_X_pow,
    Matrix.one_apply, Fin.val_inj] using hm.symm

private theorem pascal_square_corner {p : ℕ} [Fact p.Prime] (e k : ℕ) (h : 2 * k ≤ p ^ e) :
    ((inclusion (ZMod p) (by omega : k ≤ p ^ e))ᵀ * pascal (ZMod p) (p ^ e) ^ 2) *
      inclusion (ZMod p) (by omega : k ≤ p ^ e) = 0 := by
  ext i j
  rw [mul_inclusion, inclusion_transpose_mul, pascal_square_apply, Matrix.zero_apply]
  have hneg : (-1 : Polynomial (ZMod p)) = C (-1) := by simp
  rw [neg_pow, hneg, ← map_pow C, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  have hlt : i.val < p ^ e - 1 - j.val := by
    have := i.isLt
    have := j.isLt
    omega
  simp [not_le_of_gt hlt]

-- A division-free block elimination, valid over the entire polynomial ring.
private theorem cleared_blocks [CommRing R] {q k : ℕ}
    (A : Matrix (Fin q) (Fin q) R) (B : Matrix (Fin k) (Fin k) R)
    (E : Matrix (Fin q) (Fin k) R)
    (hA : A ^ 3 = 1) (hE : Eᵀ * E = 1)
    (hB : Eᵀ * (A * E) = B) (h0 : Eᵀ * (A ^ 2 * E) = 0) :
    let C := (C : R →+* Polynomial R)
    (X ^ 3 - 1) ^ k * (fromBlocks A (A * E) (Eᵀ * A) ((2 : R) • B)).charpoly =
      A.charpoly * det (((X : Polynomial R) ^ 4 - 2 * X) •
        (1 : Matrix (Fin k) (Fin k) (Polynomial R)) +
        (1 - 2 * (X : Polynomial R) ^ 3) • C.mapMatrix B) := by
  dsimp
  let x : Polynomial R := X
  let c : R →+* Polynomial R := C
  let a := c.mapMatrix A
  let b := c.mapMatrix B
  let e := E.map c
  let f := Eᵀ.map c
  let d := x ^ 3 - 1
  have ha : a ^ 3 = 1 := by simp only [a, ← map_pow, hA, map_one]
  have he : f * e = 1 := by
    change Eᵀ.map c * E.map c = _
    rw [← Matrix.map_mul, hE, ← RingHom.mapMatrix_apply, map_one]
  have hb : f * (a * e) = b := by
    change Eᵀ.map c * (A.map c * E.map c) = B.map c
    rw [← Matrix.map_mul, ← Matrix.map_mul, hB]
  have hz : f * (a ^ 2 * e) = 0 := by
    change Eᵀ.map c * (c.mapMatrix A ^ 2 * E.map c) = _
    rw [← map_pow, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, h0]
    simp
  let S := x ^ 2 • (1 : Matrix (Fin q) (Fin q) (Polynomial R)) + x • a + a ^ 2
  let U := x • (1 : Matrix (Fin q) (Fin q) (Polynomial R)) - a
  let V := x • (1 : Matrix (Fin k) (Fin k) (Polynomial R)) - (2 : Polynomial R) • b
  let D := d • (1 : Matrix (Fin k) (Fin k) (Polynomial R))
  let N := (x ^ 4 - 2 * x) • (1 : Matrix (Fin k) (Fin k) (Polynomial R)) +
    (1 - 2 * x ^ 3) • b
  have hu : U * S = d • (1 : Matrix (Fin q) (Fin q) (Polynomial R)) := by
    dsimp [U, S, d]
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    have ha2 : a * a = a ^ 2 := (pow_two a).symm
    have ha3 : a * a ^ 2 = 1 := (pow_succ' a 2).symm.trans ha
    rw [ha2, ha3, ← pow_succ x 2, sub_smul, one_smul, ← pow_two x]
    abel
  have haS : a * S * a = x ^ 2 • a ^ 2 + x • (1 : Matrix (Fin q) (Fin q) (Polynomial R)) + a := by
    dsimp [S]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [← pow_two, ← pow_succ, ha, ← pow_succ', ha, Matrix.one_mul]
  have hf : (f * a) * (S * (a * e)) = x • (1 : Matrix (Fin k) (Fin k) (Polynomial R)) + b := by
    calc
      _ = f * ((a * S * a) * e) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [haS]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, he, hb, hz, smul_zero, zero_add]
  have hv : -(x • (1 : Matrix (Fin k) (Fin k) (Polynomial R)) + b) + V * D = N := by
    dsimp [V, D, N, d]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, neg_add]
    rw [← neg_one_smul (Polynomial R) b, ← neg_one_smul (Polynomial R) (x • (1 :
      Matrix (Fin k) (Fin k) (Polynomial R))), smul_smul]
    have hI : -(1 : Polynomial R) * x + (x ^ 3 - 1) * x = x ^ 4 - 2 * x := by ring
    have hB' : -(1 : Polynomial R) - (x ^ 3 - 1) * 2 = 1 - 2 * x ^ 3 := by ring
    rw [← hI, ← hB', add_smul, sub_smul]
    abel
  let M := fromBlocks U (-(a * e)) (-(f * a)) V
  let T := fromBlocks (1 : Matrix (Fin q) (Fin q) (Polynomial R)) (S * (a * e)) 0 D
  have hmt : M * T = fromBlocks U 0 (-(f * a)) N := by
    dsimp [M, T]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    congr 1
    · rw [← Matrix.mul_assoc, hu, Matrix.smul_mul, Matrix.one_mul]
      simp [D, Matrix.mul_smul]
    · rw [Matrix.neg_mul, hf, hv]
  have hU : U = A.charmatrix := by
    ext i j : 1
    by_cases hij : i = j <;> simp [U, a, x, c, hij]
  have hV : V = ((2 : R) • B).charmatrix := by
    ext i j : 1
    have htwo : C (2 : R) = 2 := map_ofNat C 2
    by_cases hij : i = j <;> simp [V, b, x, c, hij, Matrix.smul_apply, smul_eq_mul, htwo]
  have hm : M = (fromBlocks A (A * E) (Eᵀ * A) ((2 : R) • B)).charmatrix := by
    rw [charmatrix_fromBlocks]
    simp [M, hU, hV, a, e, f, c, RingHom.mapMatrix_apply]
  have hdet := congrArg Matrix.det hmt
  rw [det_mul, hm, show T.det = d ^ k by
    simp [T, D, det_fromBlocks_zero₂₁], det_fromBlocks_zero₁₂, hU, ← Matrix.charpoly,
    ← Matrix.charpoly, mul_comm _ (d ^ k)] at hdet
  exact hdet

/-- The identity after clearing the two possibly negative exponents in Conjecture 1.6. -/
theorem cleared_characteristic_polynomial {p : ℕ} [Fact p.Prime]
    (e k : ℕ) (h : 2 * k ≤ p ^ e) :
    (X ^ 3 - 1) ^ k * (pascal (ZMod p) (p ^ e + k)).charpoly =
      (pascal (ZMod p) (p ^ e)).charpoly * (correction k).map (Int.castRingHom (ZMod p)) := by
  let E := inclusion (ZMod p) (by omega : k ≤ p ^ e)
  have hE : Eᵀ * E = 1 := by
    ext i j
    rw [show Eᵀ * E = Eᵀ * inclusion (ZMod p) (by omega : k ≤ p ^ e) from rfl, mul_inclusion]
    simp [E, inclusion, Matrix.one_apply, eq_comm]
  have hB : Eᵀ * (pascal (ZMod p) (p ^ e) * E) = pascal (ZMod p) k := by
    ext i j
    rw [← Matrix.mul_assoc]
    change ((Eᵀ * pascal (ZMod p) (p ^ e)) * inclusion (ZMod p)
      (by omega : k ≤ p ^ e)) i j = _
    rw [mul_inclusion, inclusion_transpose_mul]
    rfl
  have hz : Eᵀ * (pascal (ZMod p) (p ^ e) ^ 2 * E) = 0 := by
    rw [← Matrix.mul_assoc]
    exact pascal_square_corner e k h
  have hb := cleared_blocks _ _ E (pascal_cube e) hE hB hz
  rw [← pascal_blocks e k h, Matrix.charpoly_reindex] at hb
  convert hb using 2
  simp only [correction, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j : 1
  by_cases hij : i = j <;> simp [pascal, RingHom.mapMatrix_apply, Matrix.smul_apply,
    smul_eq_mul, hij]

private noncomputable def shift [CommRing R] (n : ℕ) (r : R) : Matrix (Fin n) (Fin n) R :=
  (taylorLinearEquiv r n).toLinearMap.toMatrix (degreeLT.basis R n) (degreeLT.basis R n)

private theorem shift_apply [CommRing R] (n : ℕ) (r : R) (i j : Fin n) :
    shift n r i j = r ^ (j.val - i.val) * (j.val.choose i.val : R) := by
  rw [shift, LinearMap.toMatrix_apply, degreeLT.basis_repr]
  change (taylor r ((degreeLT.basis R n j : degreeLT R n) : Polynomial R)).coeff i.val = _
  rw [degreeLT.basis_val, taylor_X_pow, coeff_X_add_C_pow]

private theorem shift_det [CommRing R] (n : ℕ) (r : R) : (shift n r).det = 1 := by
  rw [shift, LinearMap.det_toMatrix, det_taylorLinearEquiv_toLinearMap]

private theorem shift_inverse [CommRing R] (n : ℕ) (r : R) :
    shift n (-r) * shift n r = 1 := by
  unfold shift
  rw [← LinearMap.toMatrix_comp, ← taylorLinearEquiv_symm]
  have he : ((taylorLinearEquiv r n).symm : degreeLT R n →ₗ[R] degreeLT R n).comp
      (taylorLinearEquiv r n : degreeLT R n →ₗ[R] degreeLT R n) = LinearMap.id := by
    ext1 f
    exact (taylorLinearEquiv r n).symm_apply_apply f
  rw [he, LinearMap.toMatrix_id]

private theorem pascal_factor [CommRing R] (n : ℕ) :
    pascal R n = (shift n (1 : R))ᵀ * shift n 1 := by
  ext i j : 1
  simp only [pascal, of_apply, Matrix.mul_apply, transpose_apply, shift_apply, one_pow, one_mul]
  norm_cast
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun a => i.val.choose a * j.val.choose a), Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
  refine (Finset.sum_congr rfl fun a ha => ?_).trans (Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) fun a _ ha => ?_)
  · have ha' := Finset.mem_range.mp ha
    rw [show i.val + 1 - 1 - a = i.val - a by omega,
      show i.val - (i.val - a) = a by omega, Nat.choose_symm (by omega : a ≤ i.val)]
  · simp [Nat.choose_eq_zero_of_lt (show i.val < a by simpa using ha)]

private theorem shift_sign [CommRing R] (n : ℕ) :
    shift n (-1 : R) = diagonal (fun i : Fin n => (-1 : R) ^ i.val) *
      shift n 1 * diagonal (fun i : Fin n => (-1 : R) ^ i.val) := by
  ext i j : 1
  rw [mul_diagonal, diagonal_mul, shift_apply, shift_apply, one_pow, one_mul]
  by_cases h : i.val ≤ j.val
  · have hs : (-1 : R) ^ (i.val + j.val) = (-1) ^ (j.val - i.val) := by
      rw [show i.val + j.val = j.val - i.val + 2 * i.val by omega, pow_add, pow_mul]
      simp
    calc
      _ = (-1 : R) ^ (i.val + j.val) * (j.val.choose i.val : R) := by rw [hs]
      _ = _ := by rw [pow_add]; ring
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

private theorem det_pascal_pencil_swap [CommRing R] (n : ℕ) (a b : R) :
    det (b • (1 : Matrix (Fin n) (Fin n) R) + a • pascal R n) =
      det (a • (1 : Matrix (Fin n) (Fin n) R) + b • pascal R n) := by
  let U := shift n (1 : R)
  let V := shift n (-1 : R)
  let D := diagonal (fun i : Fin n => (-1 : R) ^ i.val)
  have hV : V.det = 1 := shift_det n (-1)
  have hUV : U * V = 1 := by simpa only [neg_neg] using shift_inverse n (-1 : R)
  have hD : D * D = 1 := by
    rw [show D * D = diagonal (fun i : Fin n => (-1 : R) ^ i.val * (-1) ^ i.val) from
      Matrix.diagonal_mul_diagonal _ _]
    simp [← mul_pow]
  have hDU : V = D * U * D := shift_sign n
  have hDV : D * V * D = U := by
    rw [hDU, show D * (D * U * D) * D = (D * D) * U * (D * D) by simp only [Matrix.mul_assoc],
      hD, Matrix.one_mul, Matrix.mul_one]
  have h (r s : R) :
      det (r • (1 : Matrix (Fin n) (Fin n) R) + s • pascal R n) = det (r • V + s • Uᵀ) := by
    have hm : (r • (1 : Matrix (Fin n) (Fin n) R) + s • pascal R n) * V = r • V + s • Uᵀ := by
      rw [pascal_factor]
      simp only [← show U = shift n (1 : R) by rfl, Matrix.add_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_assoc, hUV, Matrix.mul_one]
    simpa only [det_mul, hV, mul_one] using congrArg Matrix.det hm
  rw [h, h]
  let M := a • V + b • Uᵀ
  have hM : D * Mᵀ * D = b • V + a • Uᵀ := by
    have hDt : Dᵀ = D := diagonal_transpose _
    have hU' : D * Vᵀ * D = Uᵀ := by
      simpa only [transpose_mul, hDt, Matrix.mul_assoc] using congrArg Matrix.transpose hDV
    simp only [M, transpose_add, transpose_smul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hU', ← hDU, add_comm]
  have hd : D.det * D.det = 1 := by simpa only [det_mul, det_one] using congrArg Matrix.det hD
  rw [← hM, det_mul, det_mul, det_transpose, mul_right_comm, hd, one_mul]

private noncomputable def a (R : Type*) [CommRing R] : Polynomial R := X ^ 4 - 2 * X
private noncomputable def b (R : Type*) [CommRing R] : Polynomial R := 1 - 2 * X ^ 3

private theorem a_degree [CommRing R] : (a R).natDegree ≤ 4 := by
  unfold a
  apply (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) _)
  exact natDegree_mul_le.trans (by simpa only [natDegree_ofNat, zero_add] using
    (natDegree_X_le (R := R)).trans (by decide : 1 ≤ 4))

private theorem b_degree [CommRing R] : (b R).natDegree ≤ 3 := by
  unfold b
  apply (natDegree_sub_le _ _).trans (max_le (by simp) _)
  apply natDegree_mul_le.trans
  have ht : (2 : Polynomial R).natDegree = 0 := natDegree_ofNat 2
  rw [ht, zero_add]
  exact natDegree_X_pow_le _

private theorem reflect_a [CommRing R] : (a R).reflect 4 = b R := by
  have htwo : (2 : Polynomial R) = C 2 := (map_ofNat C 2).symm
  have hx : reflect 4 (C (2 : R) * X) = C 2 * X ^ 3 := by
    have hh := reflect_C_mul_X_pow (R := R) 4 1 (c := (2 : R))
    simpa only [pow_one, revAt_le (by decide : 1 ≤ 4)] using hh
  rw [a, b, reflect_sub, htwo, hx, reflect_monomial]
  simp [revAt_le (by decide : 4 ≤ 4)]

private theorem det_reflect_four {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℤ))
    (hM : ∀ i j, (M i j).natDegree ≤ 4) :
    M.det.reflect (4 * n) = (M.map (reflect 4)).det := by
  classical
  rw [det_apply', det_apply']
  have hsum (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → Polynomial ℤ) :
      (∑ σ ∈ s, f σ).reflect (4 * n) = ∑ σ ∈ s, (f σ).reflect (4 * n) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s h ih => simp [h, ih]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro σ _
  have hp (s : Finset (Fin n)) :
      (∏ i ∈ s, M (σ i) i).reflect (4 * s.card) = ∏ i ∈ s, (M (σ i) i).reflect 4 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      have hbound : (∏ i ∈ s, M (σ i) i).natDegree ≤ 4 * s.card := by
        exact (natDegree_prod_le _ _).trans (by simpa [mul_comm] using
          (Finset.sum_le_sum fun i _ => hM (σ i) i : ∑ i ∈ s, _ ≤ ∑ _ ∈ s, 4))
      rw [Finset.card_insert_of_notMem hx, mul_add, mul_one, add_comm,
        Finset.prod_insert hx, Finset.prod_insert hx, reflect_mul _ _ (hM _ _) hbound, ih]
  change reflect (4 * n) (C (↑(Equiv.Perm.sign σ) : ℤ) * _) = C (↑(Equiv.Perm.sign σ) : ℤ) * _
  rw [reflect_C_mul]
  simpa using hp Finset.univ

private theorem correction_monic_degree (k : ℕ) :
    (correction k).Monic ∧ (correction k).natDegree = 4 * k := by
  classical
  let M := a ℤ • (1 : Matrix (Fin k) (Fin k) (Polynomial ℤ)) +
    b ℤ • (C : ℤ →+* Polynomial ℤ).mapMatrix (pascal ℤ k)
  have hdeg (i j : Fin k) : (M i j).natDegree ≤ 4 := by
    have hb : (b ℤ).natDegree ≤ 4 := (b_degree (R := ℤ)).trans (by decide)
    have ha := a_degree (R := ℤ)
    by_cases h : i = j <;> simp [M, Matrix.smul_apply, smul_eq_mul, h] <;>
      first
      | exact (natDegree_add_le _ _).trans (max_le ha ((natDegree_mul_le).trans (by simpa using hb)))
      | exact natDegree_mul_le.trans (by simpa using hb)
  have hcoeff (i j : Fin k) : (M i j).coeff 4 = (1 : Matrix (Fin k) (Fin k) ℤ) i j := by
    have hb : (b ℤ).coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (b_degree.trans_lt (by decide))
    have ha : (a ℤ).coeff 4 = 1 := by
      have ht : (2 : Polynomial ℤ) = C 2 := (map_ofNat C 2).symm
      simp only [a, ht, coeff_sub, coeff_X_pow_self, coeff_C_mul, coeff_X,
        ite_eq_right (by decide : (1 : ℕ) ≠ 4), mul_zero, sub_zero]
    by_cases h : i = j <;> simp [M, Matrix.smul_apply, smul_eq_mul, h, Matrix.one_apply, ha, hb]
  change M.det.Monic ∧ M.det.natDegree = 4 * k
  suffices hh : IsMonicOfDegree M.det (4 * k) from ⟨hh.monic, hh.natDegree_eq⟩
  apply (isMonicOfDegree_iff _ _).mpr
  constructor
  · rw [det_apply']
    apply natDegree_sum_le_of_forall_le
    intro σ _
    refine (natDegree_mul_le.trans ?_)
    rw [natDegree_intCast, zero_add]
    refine (natDegree_prod_le _ _).trans ?_
    simpa [mul_comm] using
      (Finset.sum_le_sum fun i _ => hdeg (σ i) i : ∑ i : Fin k, _ ≤ ∑ _ : Fin k, 4)
  · rw [det_apply', finsetSum_coeff, ← det_one (n := Fin k) (R := ℤ), det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    change (C (↑(Equiv.Perm.sign σ) : ℤ) * _).coeff _ = _
    rw [coeff_C_mul, show 4 * k = (Finset.univ : Finset (Fin k)).card * 4 by simp [mul_comm],
      coeff_prod_of_natDegree_le _ _ _ (fun i _ => hdeg (σ i) i)]
    simp only [hcoeff, Int.cast_id]

/-- The integral correction is monic, has degree `4 * k`, and equals its degree-`4 * k` reflection. -/
theorem correction_specification (k : ℕ) :
    (correction k).Monic ∧ (correction k).natDegree = 4 * k ∧
      (correction k).reflect (4 * k) = correction k := by
  obtain ⟨hm, hd⟩ := correction_monic_degree k
  refine ⟨hm, hd, ?_⟩
  let P := (C : ℤ →+* Polynomial ℤ).mapMatrix (pascal ℤ k)
  let M := a ℤ • (1 : Matrix (Fin k) (Fin k) (Polynomial ℤ)) + b ℤ • P
  change M.det.reflect (4 * k) = M.det
  have hP : P = pascal (Polynomial ℤ) k := by
    ext i j : 1
    simp [P, RingHom.mapMatrix_apply, pascal]
  have hdeg (i j : Fin k) : (M i j).natDegree ≤ 4 := by
    have hb : (b ℤ).natDegree ≤ 4 := (b_degree (R := ℤ)).trans (by decide)
    by_cases h : i = j <;> simp [M, P, Matrix.smul_apply, smul_eq_mul, h] <;>
      first
      | exact (natDegree_add_le _ _).trans (max_le a_degree (natDegree_mul_le.trans (by simpa using hb)))
      | exact natDegree_mul_le.trans (by simpa using hb)
  have hM : M.map (reflect 4) =
      b ℤ • (1 : Matrix (Fin k) (Fin k) (Polynomial ℤ)) + a ℤ • P := by
    have hb : (b ℤ).reflect 4 = a ℤ := by rw [← reflect_a, reflect_reflect]
    ext i j : 1
    have hreflect (z : ℤ) : reflect 4 (b ℤ * (z : Polynomial ℤ)) = a ℤ * z := by
      rw [← C_eq_intCast, mul_comm (b ℤ), reflect_C_mul, hb, mul_comm]
    by_cases h : i = j <;> simp [M, P, h, Matrix.smul_apply, smul_eq_mul, reflect_a, hreflect]
  rw [det_reflect_four M hdeg, hM]
  simpa only [M, hP] using det_pascal_pencil_swap k (a ℤ) (b ℤ)

private theorem action_pow [CommRing R] (f : Polynomial R) (hf : f.natDegree ≤ 1) (n : ℕ) :
    action n (f ^ n) = action 1 f ^ n := by
  induction n with
  | zero => simp [action_one]
  | succ n ih => rw [pow_succ, action_mul (pow_degree hf n) hf, ih, pow_succ]

private theorem action_degree [CommRing R] {d : ℕ} {f : Polynomial R} (hf : f.natDegree ≤ d) :
    (action d f).natDegree ≤ d := by
  have hs := f.as_sum_range_C_mul_X_pow' (show f.natDegree < d + 1 by omega)
  rw [hs, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [Finset.mem_range] at hj
  rw [C_mul', map_smul, ← C_mul', action_monomial (by omega)]
  exact (natDegree_C_mul_le _ _).trans ((pow_degree one_sub_X_degree _).trans (Nat.sub_le _ _))

private noncomputable def formAction (R : Type*) [CommRing R] (d : ℕ) :
    Module.End R (Polynomial.degreeLT R (d + 1)) :=
  (((-1 : R) ^ d • action d).comp (degreeLT R (d + 1)).subtype).codRestrict _ fun f => by
    change (-1 : R) ^ d • action d f.val ∈ degreeLT R (d + 1)
    have hf : f.val.natDegree ≤ d := by
      by_cases hz : f.val = 0
      · simp [hz]
      · have hh := mem_degreeLT.mp f.property
        rw [← natDegree_lt_iff_degree_lt hz] at hh
        omega
    have hdeg : ((-1 : R) ^ d • action d f.val).natDegree ≤ d := by
      rw [← C_mul']
      exact (natDegree_C_mul_le _ _).trans (action_degree hf)
    apply mem_degreeLT.mpr
    apply degree_le_natDegree.trans_lt
    exact_mod_cast (show ((-1 : R) ^ d • action d f.val).natDegree < d + 1 by omega)

private noncomputable def formMatrix (R : Type*) [CommRing R] (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  of fun i j => (-1 : R) ^ d * ((1 - X : Polynomial R) ^ (d - j.val)).coeff i.val

private theorem formMatrix_toMatrix [CommRing R] (d : ℕ) :
    (formAction R d).toMatrix (degreeLT.basis R (d + 1)) (degreeLT.basis R (d + 1)) =
      formMatrix R d := by
  ext i j : 1
  rw [LinearMap.toMatrix_apply, degreeLT.basis_repr]
  change (((-1 : R) ^ d) • action d ((degreeLT.basis R (d + 1) j).val)).coeff i.val = _
  rw [degreeLT.basis_val, action_monomial (Nat.le_of_lt_succ j.isLt), coeff_smul]
  rfl

private theorem formMatrix_map [CommRing R] {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) :
    (formMatrix R d).map f = formMatrix S d := by
  ext i j : 1
  simp only [formMatrix, Matrix.map_apply, of_apply, map_mul, map_pow, map_neg, map_one,
    ← coeff_map, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X]

private theorem formMatrix_charpoly_split [Field R] (α : R)
    (hα : α ^ 2 - α + 1 = 0) (d : ℕ) :
    (formMatrix R d).charpoly =
      ∏ j : Fin (d + 1), (X - C ((-α) ^ j.val * (α - 1) ^ (d - j.val))) := by
  let basis := degreeLT.basis R (d + 1)
  let translation := taylorLinearEquiv (-α) (d + 1)
  let N := (formAction R d).toMatrix (basis.map translation) (basis.map translation)
  have hN (i j : Fin (d + 1)) :
      N i j = ((-1 : R) ^ d •
        (C (α ^ j.val) * (X ^ j.val * (1 - (X + C α)) ^ (d - j.val)))).coeff i.val := by
    rw [show N i j =
      ((basis.map translation).repr (formAction R d ((basis.map translation) j))) i from
        LinearMap.toMatrix_apply _ _ _ _ _]
    change (basis.repr (translation.symm (formAction R d (translation (basis j))))) i = _
    rw [degreeLT.basis_repr, show translation.symm = taylorLinearEquiv α (d + 1) by
      dsimp only [translation]
      rw [taylorLinearEquiv_symm, neg_neg]]
    change (taylor α ((-1 : R) ^ d • action d (taylor (-α)
      ((degreeLT.basis R (d + 1) j).val)))).coeff i.val = _
    rw [degreeLT.basis_val, taylor_X_pow, C_neg, ← sub_eq_add_neg]
    have hj := Nat.le_of_lt_succ j.isLt
    have hdeg : (X - C α : Polynomial R).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
    have he : action 1 (X - C α) = C α * (X - C α) := by
      rw [map_sub, ← pow_one (X : Polynomial R), action_monomial le_rfl]
      have hc : action 1 (C α) = C α * (1 - X) := by
        have hc' : C α = α • (1 : Polynomial R) := by rw [← C_mul', mul_one]
        conv_lhs => rw [hc', map_smul, action_one, pow_one, ← C_mul']
      rw [hc, Nat.sub_self, pow_zero]
      have hsq : α * α = α - 1 := by linear_combination hα
      simp only [mul_sub, ← map_mul, hsq, map_sub, map_one]
      ring
    have ht : action d ((X - C α) ^ j.val) =
        C (α ^ j.val) * ((X - C α) ^ j.val * (1 - X) ^ (d - j.val)) := by
      have hh := action_mul (R := R) (g := 1) (e := d - j.val) (pow_degree hdeg j.val)
        (by simp)
      rw [Nat.add_sub_of_le hj, mul_one, action_pow _ hdeg, he, action_one, mul_pow, ← map_pow C,
        mul_assoc] at hh
      exact hh
    have htr : taylor α (X - C α) = X := by rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]
    rw [ht, map_smul, taylor_mul, taylor_C, taylor_mul, taylor_pow, htr,
      taylor_pow, map_sub, taylor_X, taylor_one, C_1]
  have hentry (i j : Fin (d + 1)) :
      N i j = (-1 : R) ^ d * (α ^ j.val *
        ((1 - (X + C α)) ^ (d - j.val)).coeff (i.val - j.val)) * (if j ≤ i then 1 else 0) := by
    rw [hN]
    simp only [coeff_smul, coeff_C_mul, coeff_X_pow_mul', smul_eq_mul]
    split_ifs <;> simp_all
  have hdiag (i : Fin (d + 1)) : N i i = (-α) ^ i.val * (α - 1) ^ (d - i.val) := by
    rw [hentry, ite_eq_left le_rfl, mul_one, Nat.sub_self, ← constantCoeff_apply, map_pow, map_sub,
      map_one, map_add, show constantCoeff (X : Polynomial R) = 0 by simp [constantCoeff_apply],
      zero_add, show constantCoeff (C α) = α by simp [constantCoeff_apply]]
    have hsign : (-1 : R) ^ d = (-1) ^ i.val * (-1) ^ (d - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    rw [hsign, show -α = (-1 : R) * α by simp,
      show (α - 1) = (-1 : R) * (1 - α) by ring, mul_pow, mul_pow]
    ring
  have htri : N.charmatrix.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    rw [charmatrix_apply_ne N i j hij.ne, hentry, ite_eq_right (not_le.mpr hij), mul_zero, map_zero, neg_zero]
  rw [← formMatrix_toMatrix, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix _ (basis.map translation)]
  change N.charmatrix.det = _
  rw [det_of_isLowerTriangular _ htri]
  simp only [charmatrix_apply_eq, hdiag]

private def linearMultiplicity (n : ℕ) : ℕ := n / 3 + if n % 3 = 1 then 1 else 0

private def quadraticMultiplicity (n : ℕ) : ℕ := n / 3 + if n % 3 = 2 then 1 else 0

private theorem root_product [CommRing R] (ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) (hc : ω ^ 3 = 1) (d : ℕ) :
    (∏ j ∈ Finset.range (d + 1), (X - C (ω ^ (2 * (d + j))))) =
      (X - 1) ^ linearMultiplicity (d + 1) *
      (X ^ 2 + X + 1) ^ quadraticMultiplicity (d + 1) := by
  let g : ℕ → Polynomial R := fun j => X - C (ω ^ (2 * j))
  have hg (j : ℕ) : g (j + 3) = g j := by
    dsimp [g]
    rw [show 2 * (j + 3) = 2 * j + 3 * 2 by omega, pow_add, pow_mul ω 3 2, hc, one_pow, mul_one]
  have hgmod (j : ℕ) : g j = g (j % 3) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < 3
      · rw [Nat.mod_eq_of_lt hj]
      · have he : j = j - 3 + 3 := by omega
        conv_lhs => rw [he, hg]
        rw [ih _ (by omega), show (j - 3) % 3 = j % 3 by omega]
  have hzero : g 0 = X - 1 := by simp [g]
  have hone : g 1 = X - C (ω ^ 2) := rfl
  have htwo : g 2 = X - C ω := by
    change X - C (ω ^ 4) = _
    rw [pow_succ, hc, one_mul]
  have hquad : g 1 * g 2 = X ^ 2 + X + 1 := by
    rw [hone, htwo]
    have hs : C (ω ^ 2) + C ω = (-1 : Polynomial R) := by
      rw [← map_add, show ω ^ 2 + ω = -1 by linear_combination hω, map_neg, map_one]
    have hp : C (ω ^ 2) * C ω = (1 : Polynomial R) := by rw [← map_mul, ← pow_succ, hc, map_one]
    linear_combination -X * hs + hp
  have htriple (j : ℕ) : g j * g (j + 1) * g (j + 2) =
      (X - 1) * (X ^ 2 + X + 1) := by
    rw [hgmod j, hgmod (j + 1), hgmod (j + 2)]
    have hj : j % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases hm : j % 3
    · rw [show (j + 1) % 3 = 1 by omega, show (j + 2) % 3 = 2 by omega, hzero, mul_assoc, hquad]
    · rw [show (j + 1) % 3 = 2 by omega, show (j + 2) % 3 = 0 by omega, hquad, hzero, mul_comm]
    · rw [show (j + 1) % 3 = 0 by omega, show (j + 2) % 3 = 1 by omega,
        mul_comm (g 2) (g 0), mul_assoc, mul_comm (g 2) (g 1), hquad, hzero]
  change (∏ j ∈ Finset.range (d + 1), g (d + j)) = _
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d < 3
    · interval_cases d
      · simpa [linearMultiplicity, quadraticMultiplicity, Finset.prod_range_succ] using hzero
      · simpa [linearMultiplicity, quadraticMultiplicity, Finset.prod_range_succ] using hquad
      · simpa [linearMultiplicity, quadraticMultiplicity, Finset.prod_range_succ] using htriple 2
    · rw [show d + 1 = 3 + (d - 3 + 1) by omega, Finset.prod_range_add]
      have hfirst : (∏ j ∈ Finset.range 3, g (d + j)) =
          (X - 1) * (X ^ 2 + X + 1) := by simpa [Finset.prod_range_succ] using htriple d
      have hrest : (∏ j ∈ Finset.range (d - 3 + 1), g (d + (3 + j))) =
          ∏ j ∈ Finset.range (d - 3 + 1), g (d - 3 + j) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [show d + (3 + j) = (d - 3 + j + 3) + 3 by omega, hg, hg]
      rw [hfirst, hrest, ih _ (by omega)]
      have hl : linearMultiplicity (d + 1) = linearMultiplicity (d - 3 + 1) + 1 := by
        unfold linearMultiplicity
        rw [show (d + 1) % 3 = (d - 3 + 1) % 3 by omega]
        omega
      have hq : quadraticMultiplicity (d + 1) = quadraticMultiplicity (d - 3 + 1) + 1 := by
        unfold quadraticMultiplicity
        rw [show (d + 1) % 3 = (d - 3 + 1) % 3 by omega]
        omega
      rw [show 3 + (d - 3 + 1) = d + 1 by omega, hl, hq, pow_succ, pow_succ]
      ring

private theorem formMatrix_charpoly (d : ℕ) :
    (formMatrix ℤ d).charpoly = (X - 1) ^ linearMultiplicity (d + 1) *
      (X ^ 2 + X + 1) ^ quadraticMultiplicity (d + 1) := by
  let p : Polynomial ℂ := X ^ 2 - X + 1
  have hmonic : IsMonicOfDegree p 2 := by
    apply (isMonicOfDegree_iff _ _).mpr
    refine ⟨?_, ?_⟩
    · exact (natDegree_add_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) (natDegree_X_le.trans (by decide))))
        (by simp))
    · simp [p, coeff_X, coeff_one]
  obtain ⟨α, hα⟩ := Complex.exists_root (show 0 < p.degree by
    rw [degree_eq_natDegree hmonic.monic.ne_zero, hmonic.natDegree_eq]; decide)
  have hα' : α ^ 2 - α + 1 = 0 := by simpa [p, IsRoot] using hα
  let ω := -α
  have hω : ω ^ 2 + ω + 1 = 0 := by dsimp [ω]; linear_combination hα'
  have hc : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hsq : α - 1 = ω ^ 2 := by dsimp [ω]; linear_combination -hα'
  let f := Int.castRingHom ℂ
  apply (Polynomial.map_injective f (Int.cast_injective (α := ℂ)))
  rw [← Matrix.charpoly_map, formMatrix_map, formMatrix_charpoly_split α hα']
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, hsq]
  rw [← root_product ω hω hc d, ← Fin.prod_univ_eq_prod_range
    (fun j : ℕ => X - C (ω ^ (2 * (d + j)))) (d + 1)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hpow : (-α) ^ j.val * (ω ^ 2) ^ (d - j.val) = ω ^ (2 * (d + j.val)) := by
    change ω ^ j.val * (ω ^ 2) ^ (d - j.val) = _
    rw [← pow_mul, ← pow_add, show 2 * (d + j.val) =
      j.val + 2 * (d - j.val) + 3 * j.val by have := j.isLt; omega,
      pow_add ω (j.val + 2 * (d - j.val)) (3 * j.val), pow_mul ω 3, hc,
      one_pow, mul_one]
  rw [hpow]

/-- The representative of the residue of `q` modulo three in `{-1, 0, 1}`. -/
def epsilon (q : ℕ) : ℤ :=
  if q % 3 = 0 then 0 else if q % 3 = 1 then 1 else -1

private theorem multiplicities (q : ℕ) :
    (linearMultiplicity q : ℤ) = (q + 2 * epsilon q) / 3 ∧
      (quadraticMultiplicity q : ℤ) = (q - epsilon q) / 3 := by
  unfold epsilon linearMultiplicity quadraticMultiplicity
  have hq : q % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hm : q % 3 <;> simp <;> omega

private theorem size_factorization {p : ℕ} [Fact p.Prime] (e : ℕ) :
    (pascal (ZMod p) (p ^ e)).charpoly =
      (X - 1) ^ linearMultiplicity (p ^ e) *
      (X ^ 2 + X + 1) ^ quadraticMultiplicity (p ^ e) := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  let d := p ^ e - 1
  have hd : d + 1 = p ^ e := by dsimp [d]; omega
  have hs : (-1 : ZMod p) ^ d = 1 := by
    have hf := sub_pow_expChar_pow (0 : ZMod p) 1 (p := p) (n := e)
    simp only [zero_sub, zero_pow hq.ne', one_pow] at hf
    rw [← hd, pow_succ] at hf
    exact mul_right_cancel₀ (neg_ne_zero.mpr one_ne_zero) (hf.trans (one_mul _).symm)
  have hm : Matrix.reindex (finCongr hd) (finCongr hd) (formMatrix (ZMod p) d) =
      pascal (ZMod p) (p ^ e) := by
    ext i j : 1
    have he := coeff_pascal_column e j.val j.isLt i.val i.isLt
    change (-1 : ZMod p) ^ d * ((1 - X : Polynomial (ZMod p)) ^ (d - j.val)).coeff i.val = _
    rw [hs, one_mul, he]
    rfl
  rw [← hm, Matrix.charpoly_reindex, ← formMatrix_map (Int.castRingHom (ZMod p)),
    Matrix.charpoly_map, formMatrix_charpoly]
  simp only [hd, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_X]

/-- Proposition 1.2 in polynomial form, with the exponents expressed by the source's residue. -/
theorem prime_power_characteristic_polynomial {p : ℕ} [Fact p.Prime] (e : ℕ) :
    (pascal (ZMod p) (p ^ e)).charpoly =
      (X ^ 2 + X + 1) ^ (((p ^ e : ℕ) - epsilon (p ^ e)) / 3).toNat *
      (X - 1) ^ (((p ^ e : ℕ) + 2 * epsilon (p ^ e)) / 3).toNat := by
  obtain ⟨hl, hq⟩ := multiplicities (p ^ e)
  rw [size_factorization, ← hl, ← hq]
  simp [mul_comm]

private theorem signed_exponents {p : ℕ} [Fact p.Prime] (e k : ℕ) (h : 2 * k ≤ p ^ e) :
    algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (pascal (ZMod p) (p ^ e + k)).charpoly =
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (X ^ 2 + X + 1) ^
        ((((p ^ e : ℕ) - epsilon (p ^ e)) / 3) - k) *
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (X - 1) ^
        ((((p ^ e : ℕ) + 2 * epsilon (p ^ e)) / 3) - k) *
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) ((correction k).map (Int.castRingHom (ZMod p))) := by
  let lift := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
  let a := lift (X ^ 2 + X + 1)
  let b := lift (X - 1)
  let w := lift ((correction k).map (Int.castRingHom (ZMod p)))
  obtain ⟨hl, hq⟩ := multiplicities (p ^ e)
  have ha : a ≠ 0 := by
    dsimp only [a, b, lift]
    rw [← map_zero (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))]
    apply (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))).ne
    have hc : (X ^ 2 + X + 1 : Polynomial (ZMod p)).coeff 2 = 1 := by simp [coeff_X, coeff_one]
    intro he
    rw [he, coeff_zero] at hc
    exact zero_ne_one hc
  have hb : b ≠ 0 := by
    dsimp only [a, b, lift]
    rw [← map_zero (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))]
    apply (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))).ne
    have hc : (X - 1 : Polynomial (ZMod p)).coeff 1 = 1 := by simp [coeff_one]
    intro he
    rw [he, coeff_zero] at hc
    exact zero_ne_one hc
  have hd : lift (X ^ 3 - 1) = a * b := by
    dsimp [a, b]
    rw [← map_mul]
    congr 1
    ring
  have heq := congrArg lift (cleared_characteristic_polynomial e k h)
  rw [prime_power_characteristic_polynomial e, ← hl, ← hq] at heq
  simp only [Int.toNat_natCast, map_mul, map_pow, hd] at heq
  change lift _ = a ^ _ * b ^ _ * w
  rw [← hl, ← hq]
  apply mul_left_cancel₀ (pow_ne_zero k (mul_ne_zero ha hb))
  refine heq.trans ?_
  change a ^ quadraticMultiplicity (p ^ e) * b ^ linearMultiplicity (p ^ e) * w =
    (a * b) ^ k * (a ^ ((quadraticMultiplicity (p ^ e) : ℤ) - k) *
    b ^ ((linearMultiplicity (p ^ e) : ℤ) - k) * w)
  rw [mul_pow, ← zpow_natCast a k, ← zpow_natCast b k,
    show a ^ (k : ℤ) * b ^ (k : ℤ) *
        (a ^ ((quadraticMultiplicity (p ^ e) : ℤ) - k) *
          b ^ ((linearMultiplicity (p ^ e) : ℤ) - k) * w) =
      (a ^ (k : ℤ) * a ^ ((quadraticMultiplicity (p ^ e) : ℤ) - k)) *
        (b ^ (k : ℤ) * b ^ ((linearMultiplicity (p ^ e) : ℤ) - k)) * w by ring,
    ← zpow_add₀ ha, ← zpow_add₀ hb]
  simp only [add_sub_cancel, zpow_natCast]

/-- Bacher–Chapman Conjecture 1.6 with the same integral witness at every prime.
    The exponents in the final equality are integers. -/
theorem result (k : ℕ) :
    ∃ c : Polynomial ℤ, c = correction k ∧ c.Monic ∧ c.natDegree = 4 * k ∧
      c.reflect (4 * k) = c ∧
      ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 2 * k ≤ p ^ e →
        (X ^ 3 - 1) ^ k * (pascal (ZMod p) (p ^ e + k)).charpoly =
          (pascal (ZMod p) (p ^ e)).charpoly * c.map (Int.castRingHom (ZMod p)) ∧
        algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (pascal (ZMod p) (p ^ e + k)).charpoly =
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (X ^ 2 + X + 1) ^
            ((((p ^ e : ℕ) - epsilon (p ^ e)) / 3) - k) *
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (X - 1) ^
            ((((p ^ e : ℕ) + 2 * epsilon (p ^ e)) / 3) - k) *
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (c.map (Int.castRingHom (ZMod p))) := by
  obtain ⟨hm, hd, hr⟩ := correction_specification k
  exact ⟨correction k, rfl, hm, hd, hr, fun _ _ e h =>
    ⟨cleared_characteristic_polynomial e k h, signed_exponents e k h⟩⟩

end BacherChapman
