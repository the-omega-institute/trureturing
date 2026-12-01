/- GID: D5/S3/Combinatorics/BinomialBases/BacherChapman
   generality: I
   mirror-B: D5/B/S3/Combinatorics/BinomialBases/BacherChapman
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Charpoly.Basic, mathlib/module/Mathlib.Algebra.CharP.Lemmas]
   utility: kind=none
   digest: Characteristic polynomials of symmetric Pascal matrices at and above a prime power. -/

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.NoncommRing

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

end BacherChapman
