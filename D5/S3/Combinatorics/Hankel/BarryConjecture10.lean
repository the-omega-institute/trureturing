/- GID: D5/S3/Combinatorics/Hankel/BarryConjecture10
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/BarryConjecture10
   mirror-E: none(waiver:exact-symbolic-determinant)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: Barry's inverse Rueppel Hankel transform has period four over the integers. -/

/- Formalization classification
   proof_shape: barry_conjecture_10: content
   escape_witness: none
   admission_basis: open-problem-resolution (#43278, Proved)
   Direct frozen dependencies: SunA006077Blocks.cross_block_det,
     SunA006077Binary.parityEquiv, SunA006077Binary.oddEquiv
-/

import D5.S3.Combinatorics.Hankel.SunA006077Binary
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Expand

/-! Barry's Conjecture 10 (arXiv:2107.00442v2, §3) over integer formal power series. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Hankel.BarryConjecture10

open Finset Matrix

section ReciprocalHankel

variable {R : Type*} [CommRing R]

private def hankel (a : ℕ → R) (s m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => a (i.val + j.val + s)

private def toeplitz (a : ℕ → R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => if j.val ≤ i.val then a (i.val - j.val) else 0

private abbrev coefficients (a : PowerSeries R) : ℕ → R := (PowerSeries.coeff · a)

private def convolution (a b : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), a k * b (n - k)

private def kernel (a b : ℕ → R) (s i j : ℕ) : R :=
  ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1), a p * a q * b (i + j + s - p - q)

private lemma kernel_symm (a b : ℕ → R) (s i j : ℕ) :
    kernel a b s i j = kernel a b s j i := by
  unfold kernel
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [show i + j + s - p - q = j + i + s - q - p by omega]
  ring

private lemma kernel_succ_right (a b : ℕ → R) (s i j : ℕ) :
    kernel a b s i (j + 1) = kernel a b (s + 1) i j +
      a (j + 1) * ∑ p ∈ range (i + 1), a p * b (i + s - p) := by
  unfold kernel
  simp only [sum_range_succ (n := j + 1), sum_add_distrib, mul_sum]
  congr 1
  · refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [show i + (j + 1) + s - p - q = i + j + (s + 1) - p - q by omega]
  · refine sum_congr rfl fun p _ => ?_
    rw [show i + (j + 1) + s - p - (j + 1) = i + s - p by omega]
    ring

private lemma convolution_one_truncated {a b : ℕ → R}
    (hb : b 0 = 1) (hc : ∀ n, convolution a b (n + 1) = 0) (n : ℕ) :
    (∑ p ∈ range (n + 1), a p * b (n + 1 - p)) = -a (n + 1) := by
  have h := hc n
  unfold convolution at h
  rw [sum_range_succ] at h
  simp only [Nat.sub_self, hb, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma kernel_one {a b : ℕ → R} (ha : a 0 = 1) (hb : b 0 = 1)
    (hc : ∀ n, convolution a b (n + 1) = 0) (i j : ℕ) :
    kernel a b 1 i j = -a (i + j + 1) := by
  induction j generalizing i with
  | zero =>
    simpa [kernel, ha] using convolution_one_truncated hb hc i
  | succ j ih =>
    have hr := kernel_succ_right a b 1 i j
    have hl := kernel_succ_right a b 1 j i
    rw [convolution_one_truncated hb hc i] at hr
    rw [convolution_one_truncated hb hc j] at hl
    rw [kernel_symm a b 1 j (i + 1), kernel_symm a b 2 j i] at hl
    rw [hr, show a (j + 1) * -a (i + 1) = a (i + 1) * -a (j + 1) by ring, ← hl, ih]
    congr 2
    omega

private lemma kernel_zero_boundary {a b : ℕ → R} (ha : a 0 = 1) (hb : b 0 = 1)
    (hc : ∀ n, convolution a b (n + 1) = 0) (i : ℕ) :
    kernel a b 0 i 0 = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp [kernel, ha, hb]
  | succ i => simpa [kernel, convolution, ha] using hc i

private lemma kernel_zero_interior {a b : ℕ → R} (ha : a 0 = 1) (hb : b 0 = 1)
    (hc : ∀ n, convolution a b (n + 1) = 0) (i j : ℕ) :
    kernel a b 0 (i + 1) (j + 1) = -a (i + j + 2) := by
  rw [kernel_succ_right, show (∑ p ∈ range (i + 1 + 1), a p * b (i + 1 + 0 - p)) =
    convolution a b (i + 1) by rfl, hc, mul_zero, add_zero, kernel_one ha hb hc]
  congr 2
  omega

private lemma sum_range_sub (f : ℕ → R) {n : ℕ} (i : Fin n) :
    (∑ k : Fin n, if k.val ≤ i.val then f k.val else 0) =
      ∑ k ∈ range (i.val + 1), f (i.val - k) := by
  let g : ℕ → R := fun k => if k ≤ i.val then f k else 0
  change (∑ k : Fin n, g k.val) = _
  rw [Fin.sum_univ_eq_sum_range g]
  calc
    (∑ k ∈ range n, g k) = ∑ k ∈ range (i.val + 1), g k := by
      symm
      apply sum_subset (range_mono (show i.val + 1 ≤ n by omega))
      intro k _ hk
      exact ite_eq_right (by simp only [mem_range] at hk; omega)
    _ = ∑ k ∈ range (i.val + 1), f k := by
      exact sum_congr rfl fun k hk => ite_eq_left (by simp only [mem_range] at hk; omega)
    _ = _ := by simpa only [Nat.add_sub_cancel] using (sum_range_reflect f (i.val + 1)).symm

private theorem toeplitz_hankel_toeplitz (a b : ℕ → R) (s n : ℕ) (i j : Fin n) :
    (toeplitz a n * hankel b s n * (toeplitz a n)ᵀ) i j =
      kernel a b s i.val j.val := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toeplitz, hankel, Matrix.of_apply]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero]
  rw [sum_range_sub (fun q => (∑ p : Fin n, if p.val ≤ i.val then
    a (i.val - p.val) * b (p.val + q + s) else 0) * a (j.val - q))]
  unfold kernel
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_range_sub (fun p => a (i.val - p) * b (p + (j.val - q) + s)), sum_mul]
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_range] at hp hq
  rw [show i.val - (i.val - p) = p by omega, show j.val - (j.val - q) = q by omega,
    show i.val - p + (j.val - q) + s = i.val + j.val + s - p - q by omega]
  ring

private lemma det_toeplitz (a : ℕ → R) (ha : a 0 = 1) (n : ℕ) :
    (toeplitz a n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [toeplitz, ha]
  · intro i j hij
    exact ite_eq_right (not_le.mpr hij)

private theorem convolution_coeff_mul (a b : PowerSeries R) (n : ℕ) :
    convolution (coefficients a) (coefficients b) n = (a * b).coeff n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

private lemma mul_hankel_det (a b : ℕ → R) (ha : a 0 = 1) (s n : ℕ) :
    (toeplitz a n * hankel b s n * (toeplitz a n)ᵀ).det = (hankel b s n).det := by
  simp [det_mul, det_transpose, det_toeplitz a ha]

private lemma inverse_data {a b : PowerSeries R} (ha : (coefficients a) 0 = 1) (h : a * b = 1) :
    (coefficients b) 0 = 1 ∧
      ∀ n, convolution (coefficients a) (coefficients b) (n + 1) = 0 := by
  constructor
  · have hh := congrArg (PowerSeries.constantCoeff (R := R)) h
    change PowerSeries.coeff 0 a = 1 at ha
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, ha, one_mul] at hh
    exact hh
  · intro n
    rw [convolution_coeff_mul, h]
    simp

private theorem det_hankel_inverse_shift_one {a b : PowerSeries R}
    (ha : (coefficients a) 0 = 1) (h : a * b = 1) (n : ℕ) :
    (hankel (coefficients b) 1 n).det = (-1 : R) ^ n * (hankel (coefficients a) 1 n).det := by
  obtain ⟨hb, hc⟩ := inverse_data ha h
  rw [← mul_hankel_det (coefficients a) (coefficients b) ha]
  have hm : toeplitz (coefficients a) n * hankel (coefficients b) 1 n *
      (toeplitz (coefficients a) n)ᵀ = -hankel (coefficients a) 1 n := by
    ext i j
    rw [toeplitz_hankel_toeplitz, kernel_one ha hb hc]
    rfl
  rw [hm, det_neg, Fintype.card_fin]

private theorem det_hankel_inverse_shift_zero {a b : PowerSeries R}
    (ha : (coefficients a) 0 = 1) (h : a * b = 1) (n : ℕ) :
    (hankel (coefficients b) 0 (n + 1)).det = (-1 : R) ^ n * (hankel (coefficients a) 2 n).det := by
  obtain ⟨hb, hc⟩ := inverse_data ha h
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  let M := toeplitz (coefficients a) (n + 1) * hankel (coefficients b) 0 (n + 1) *
    (toeplitz (coefficients a) (n + 1))ᵀ
  have hm : M.submatrix e e = fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0
      (-hankel (coefficients a) 2 n) := by
    ext i j
    rw [Matrix.submatrix_apply]
    change (toeplitz (coefficients a) (n + 1) * hankel (coefficients b) 0 (n + 1) *
      (toeplitz (coefficients a) (n + 1))ᵀ) (e i) (e j) = _
    rw [toeplitz_hankel_toeplitz]
    rcases i with i|i <;> rcases j with j|j
    · have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      change kernel (coefficients a) (coefficients b) 0 0 0 = _
      simp [kernel_zero_boundary ha hb hc]
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change kernel (coefficients a) (coefficients b) 0 0 (1 + j.val) = 0
      rw [kernel_symm, kernel_zero_boundary ha hb hc]
      simp
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change kernel (coefficients a) (coefficients b) 0 (1 + i.val) 0 = 0
      rw [kernel_zero_boundary ha hb hc]
      simp
    · change kernel (coefficients a) (coefficients b) 0 (1 + i.val) (1 + j.val) =
        -(coefficients a (i.val + j.val + 2))
      simp only [Nat.add_comm 1]
      exact kernel_zero_interior ha hb hc i.val j.val
  rw [← mul_hankel_det (coefficients a) (coefficients b) ha]
  change M.det = _
  rw [← det_submatrix_equiv_self e, hm, det_fromBlocks_zero₂₁, det_one, one_mul,
    det_neg, Fintype.card_fin]

end ReciprocalHankel

section ParityBlocks

variable {R : Type*} [CommRing R]

private def aerate (c : R) (a : ℕ → R) (n : ℕ) : R :=
  if n = 0 then c else if n % 2 = 1 then a (n / 2) else 0

@[simp] private theorem aerate_zero (c : R) (a : ℕ → R) : aerate c a 0 = c := by
  simp [aerate]

@[simp] private theorem aerate_odd (c : R) (a : ℕ → R) (n : ℕ) :
    aerate c a (2 * n + 1) = a n := by
  unfold aerate
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (2 * n + 1) / 2 = n by omega]

private theorem aerate_even (c : R) (a : ℕ → R) (n : ℕ) :
    aerate c a (2 * n) = if n = 0 then c else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · unfold aerate
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hn]

private theorem det_aerate_even (c : R) (a : ℕ → R) (k : ℕ) :
    (hankel (aerate c a) 0 (2 * k)).det = (-1 : R) ^ k * (hankel a 0 k).det ^ 2 := by
  let e := SunA006077.parityEquiv (2 * k) k k (by omega) (by omega)
  let A : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j => if i.val + j.val = 0 then c else 0
  have h : (hankel (aerate c a) 0 (2 * k)).submatrix e e =
      fromBlocks A (hankel a 0 k) (hankel a 0 k) 0 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change aerate c a (2 * i.val + 2 * j.val + 0) = if i.val + j.val = 0 then c else 0
      rw [show 2 * i.val + 2 * j.val + 0 = 2 * (i.val + j.val) by omega, aerate_even]
    · change aerate c a (2 * i.val + (2 * j.val + 1) + 0) = a (i.val + j.val)
      rw [show 2 * i.val + (2 * j.val + 1) + 0 = 2 * (i.val + j.val) + 1 by omega, aerate_odd]
    · change aerate c a ((2 * i.val + 1) + 2 * j.val + 0) = a (i.val + j.val)
      rw [show (2 * i.val + 1) + 2 * j.val + 0 = 2 * (i.val + j.val) + 1 by omega, aerate_odd]
    · change aerate c a ((2 * i.val + 1) + (2 * j.val + 1) + 0) = 0
      rw [show (2 * i.val + 1) + (2 * j.val + 1) + 0 = 2 * (i.val + j.val + 1) by omega,
        aerate_even]
      simp
  rw [← det_submatrix_equiv_self e, h, SunA006077.cross_block_det, pow_two, mul_assoc]

private theorem det_bordered_cross (c : R) (k : ℕ) (B : Matrix (Fin k) (Fin k) R)
    (u : Matrix (Fin 1) (Fin k) R) :
    (fromBlocks (c • (1 : Matrix (Fin 1) (Fin 1) R))
      (Matrix.of fun i => Sum.elim (fun _ => 0) (u i))
      (Matrix.of (Sum.elim (fun _ _ => 0) (fun i j => u j i)))
      (fromBlocks 0 B B 0)).det = c * ((-1 : R) ^ k * B.det ^ 2) := by
  let A : Matrix (Fin 1 ⊕ (Fin k ⊕ Fin k)) (Fin 1 ⊕ (Fin k ⊕ Fin k)) R :=
    fromBlocks (c • 1) (Matrix.of fun i => Sum.elim (fun _ => 0) (u i))
      (Matrix.of (Sum.elim (fun _ _ => 0) (fun i j => u j i))) (fromBlocks 0 B B 0)
  change A.det = _
  let Q : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := fromBlocks 0 1 1 0
  let Q' : Matrix (Fin 1 ⊕ (Fin k ⊕ Fin k)) (Fin 1 ⊕ (Fin k ⊕ Fin k)) R :=
    fromBlocks 1 0 0 Q
  have hQ : Q.det = (-1 : R) ^ k := by
    simpa only [Q, det_one, mul_one] using
      SunA006077.cross_block_det (R := R) k 0 1 1
  have hQ' : Q'.det = (-1 : R) ^ k := by
    simp [Q', hQ]
  have hp : (A * Q').submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) =
      fromBlocks (fromBlocks (c • 1) u 0 B)
        (0 : Matrix (Fin 1 ⊕ Fin k) (Fin k) R)
        (Matrix.of fun i => Sum.elim (fun j => u j i) (fun _ => 0)) B := by
    ext i j
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      simp [A, Q', Q, Matrix.fromBlocks, Matrix.mul_apply, Matrix.one_apply, Fin.fin_one_eq_zero]
  have hd := congrArg Matrix.det hp
  rw [det_submatrix_equiv_self, det_mul, hQ', det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁, det_smul, Fintype.card_fin, pow_one, det_one, mul_one] at hd
  have hs : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow]; simp
  calc
    A.det = (-1 : R) ^ k * (A.det * (-1) ^ k) := by rw [mul_left_comm, hs, mul_one]
    _ = _ := by rw [hd]; ring

private theorem det_aerate_odd (c : R) (a : ℕ → R) (k : ℕ) :
    (hankel (aerate c a) 0 (2 * k + 1)).det =
      c * ((-1 : R) ^ k * (hankel a 1 k).det ^ 2) := by
  let e := SunA006077.oddEquiv k
  let B := hankel a 1 k
  let u : Matrix (Fin 1) (Fin k) R := Matrix.of fun _ j => a j.val
  have hm : (hankel (aerate c a) 0 (2 * k + 1)).submatrix e e =
    fromBlocks (c • (1 : Matrix (Fin 1) (Fin 1) R))
      (Matrix.of fun i => Sum.elim (fun _ => 0) (u i))
      (Matrix.of (Sum.elim (fun _ _ => 0) (fun i j => u j i)))
      (fromBlocks 0 B B 0) := by
    ext i j
    rcases i with i|(i|i) <;> rcases j with j|(j|j)
    · change aerate c a 0 = (c • (1 : Matrix (Fin 1) (Fin 1) R)) i j
      simp [Subsingleton.elim i j]
    · change aerate c a (0 + (2 * j.val + 2) + 0) = 0
      rw [show 0 + (2 * j.val + 2) + 0 = 2 * (j.val + 1) by omega, aerate_even]
      simp
    · change aerate c a (0 + (2 * j.val + 1) + 0) = a j.val
      rw [show 0 + (2 * j.val + 1) + 0 = 2 * j.val + 1 by omega, aerate_odd]
    · change aerate c a ((2 * i.val + 2) + 0 + 0) = 0
      rw [show (2 * i.val + 2) + 0 + 0 = 2 * (i.val + 1) by omega, aerate_even]
      simp
    · change aerate c a ((2 * i.val + 2) + (2 * j.val + 2) + 0) = 0
      rw [show (2 * i.val + 2) + (2 * j.val + 2) + 0 = 2 * (i.val + j.val + 2) by omega,
        aerate_even]
      simp
    · change aerate c a ((2 * i.val + 2) + (2 * j.val + 1) + 0) = a (i.val + j.val + 1)
      rw [show (2 * i.val + 2) + (2 * j.val + 1) + 0 = 2 * (i.val + j.val + 1) + 1 by omega,
        aerate_odd]
    · change aerate c a ((2 * i.val + 1) + 0 + 0) = a i.val
      rw [show (2 * i.val + 1) + 0 + 0 = 2 * i.val + 1 by omega, aerate_odd]
    · change aerate c a ((2 * i.val + 1) + (2 * j.val + 2) + 0) = a (i.val + j.val + 1)
      rw [show (2 * i.val + 1) + (2 * j.val + 2) + 0 = 2 * (i.val + j.val + 1) + 1 by omega,
        aerate_odd]
    · change aerate c a ((2 * i.val + 1) + (2 * j.val + 1) + 0) = 0
      rw [show (2 * i.val + 1) + (2 * j.val + 1) + 0 = 2 * (i.val + j.val + 1) by omega,
        aerate_even]
      simp
  rw [← det_submatrix_equiv_self e, hm, det_bordered_cross]

private theorem det_aerate_shift_one (c : R) (a : ℕ → R) (N p q : ℕ)
    (hp : p = (N + 1) / 2) (hq : q = N / 2) :
    (hankel (aerate c a) 1 N).det = (hankel a 0 p).det * (hankel a 1 q).det := by
  let e := SunA006077.parityEquiv N p q hp hq
  have h : (hankel (aerate c a) 1 N).submatrix e e =
      fromBlocks (hankel a 0 p) 0 0 (hankel a 1 q) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change aerate c a (2 * i.val + 2 * j.val + 1) = a (i.val + j.val)
      rw [show 2 * i.val + 2 * j.val + 1 = 2 * (i.val + j.val) + 1 by omega, aerate_odd]
    · change aerate c a (2 * i.val + (2 * j.val + 1) + 1) = 0
      rw [show 2 * i.val + (2 * j.val + 1) + 1 = 2 * (i.val + j.val + 1) by omega, aerate_even]
      simp
    · change aerate c a ((2 * i.val + 1) + 2 * j.val + 1) = 0
      rw [show (2 * i.val + 1) + 2 * j.val + 1 = 2 * (i.val + j.val + 1) by omega, aerate_even]
      simp
    · change aerate c a ((2 * i.val + 1) + (2 * j.val + 1) + 1) = a (i.val + j.val + 1)
      rw [show (2 * i.val + 1) + (2 * j.val + 1) + 1 = 2 * (i.val + j.val + 1) + 1 by omega,
        aerate_odd]
  rw [← det_submatrix_equiv_self e, h, det_fromBlocks_zero₂₁]

end ParityBlocks

open scoped Classical in
/-- The Rueppel coefficient is the indicator that its index plus one is a power of two. -/
private def rueppelCoeff (n : ℕ) : ℤ :=
  if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0

@[simp] private theorem rueppelCoeff_zero : rueppelCoeff 0 = 1 := by
  unfold rueppelCoeff
  exact ite_eq_left ⟨0, rfl⟩

private theorem rueppelCoeff_odd (n : ℕ) : rueppelCoeff (2 * n + 1) = rueppelCoeff n := by
  classical
  have h : (∃ k : ℕ, 2 * n + 1 + 1 = 2 ^ k) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk
      | succ k => exact ⟨k, by rw [pow_succ'] at hk; omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rw [pow_succ']; omega⟩
  simp only [rueppelCoeff, h]

private theorem rueppelCoeff_even (n : ℕ) : rueppelCoeff (2 * n) = if n = 0 then 1 else 0 := by
  classical
  have h : (∃ k : ℕ, 2 * n + 1 = 2 ^ k) ↔ n = 0 := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k => rw [pow_succ'] at hk; omega
    · rintro rfl
      exact ⟨0, rfl⟩
  simp only [rueppelCoeff, h]

private theorem rueppelCoeff_aerate : rueppelCoeff = aerate 1 rueppelCoeff := by
  funext n
  by_cases he : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [rueppelCoeff_even, aerate_even]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [rueppelCoeff_odd, aerate_odd]

private theorem rueppelCoeff_shift_two :
    (fun n => rueppelCoeff (n + 2)) = aerate 0 (fun n => rueppelCoeff (n + 1)) := by
  funext n
  by_cases he : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, rueppelCoeff_even, aerate_even]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, rueppelCoeff_odd, aerate_odd]

private theorem neg_one_pow_square {R : Type*} [CommRing R] (k : ℕ) :
    ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [← pow_mul]
  exact Even.neg_one_pow ⟨k, by omega⟩

private theorem hankel_shift {R : Type*} [CommRing R] (a : ℕ → R) (s t m : ℕ) :
    hankel (fun n => a (n + t)) s m = hankel a (s + t) m := by
  ext i j
  simp [hankel, Nat.add_assoc]

private theorem rueppel_determinant_squares (n : ℕ) :
    (hankel rueppelCoeff 0 n).det ^ 2 = 1 ∧
      (hankel rueppelCoeff 1 n).det ^ 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simp [det_fin_zero]
    · by_cases h1 : n = 1
      · subst n
        have hR : rueppelCoeff 1 = 1 := rueppelCoeff_odd 0 |>.trans rueppelCoeff_zero
        simp [hankel, hR]
      · have hn : 2 ≤ n := by omega
        let k := n / 2
        have hk : k < n := by dsimp [k]; omega
        obtain ⟨hs, ht⟩ := ih k hk
        constructor
        · by_cases he : n % 2 = 0
          · have hN : n = 2 * k := by dsimp [k]; omega
            rw [hN, ordinary_even k, hs, mul_one, neg_one_pow_square]
          · have hN : n = 2 * k + 1 := by dsimp [k]; omega
            rw [hN, ordinary_odd k, ht, mul_one, neg_one_pow_square]
        · let p := (n + 1) / 2
          have hp : p < n := by dsimp [p]; omega
          have h := det_aerate_shift_one 1 rueppelCoeff n p k rfl rfl
          rw [← rueppelCoeff_aerate] at h
          rw [h, mul_pow, (ih p hp).1, ht, mul_one]
where
  ordinary_even (k : ℕ) :
      (hankel rueppelCoeff 0 (2 * k)).det = (-1 : ℤ) ^ k * (hankel rueppelCoeff 0 k).det ^ 2 := by
    conv_lhs => rw [rueppelCoeff_aerate]
    exact det_aerate_even 1 rueppelCoeff k
  ordinary_odd (k : ℕ) :
      (hankel rueppelCoeff 0 (2 * k + 1)).det =
        (-1 : ℤ) ^ k * (hankel rueppelCoeff 1 k).det ^ 2 := by
    conv_lhs => rw [rueppelCoeff_aerate]
    simpa only [one_mul] using det_aerate_odd 1 rueppelCoeff k

/- Cigler (arXiv:1803.05164v2, §3.2, (3.6), pp. 19–20) gives the signed
   size-indexed values d(2k,2) = (−1)^k and d(2k+1,2) = 0. -/
private theorem rueppel_shift_two_square (n : ℕ) :
    (hankel rueppelCoeff 2 n).det ^ 2 = if n % 2 = 0 then 1 else 0 := by
  rw [← hankel_shift rueppelCoeff 0 2 n, rueppelCoeff_shift_two]
  by_cases he : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [det_aerate_even, hankel_shift, Nat.zero_add, (rueppel_determinant_squares k).2,
      mul_one, neg_one_pow_square, ite_eq_left (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [det_aerate_odd, zero_mul, zero_pow (by decide), ite_eq_right he]

open scoped Classical in
/-- Barry's Rueppel series, with coefficient one at precisely the indices 2^k − 1. -/
def rueppel : PowerSeries ℤ :=
  PowerSeries.mk fun n => if ∃ k : ℕ, n = 2 ^ k - 1 then 1 else 0

open scoped Classical in
private theorem rueppelCoeff_support (n : ℕ) :
    rueppelCoeff n = (if ∃ k : ℕ, n = 2 ^ k - 1 then 1 else 0) := by
  have h : (∃ k : ℕ, n + 1 = 2 ^ k) ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
    · omega
    · have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
      omega
  simp only [rueppelCoeff, h]

private theorem rueppel_coefficients : coefficients rueppel = rueppelCoeff := by
  classical
  funext n
  rw [show coefficients rueppel n = _ from PowerSeries.coeff_mk n _,
    ← rueppelCoeff_support]

private def inverseRueppel : PowerSeries ℤ := PowerSeries.invOfUnit rueppel 1

private theorem rueppel_mul_inverse : rueppel * inverseRueppel = 1 := by
  apply PowerSeries.mul_invOfUnit
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  change coefficients rueppel 0 = 1
  rw [rueppel_coefficients, rueppelCoeff_zero]

private def barrySeries : PowerSeries ℤ :=
  1 - PowerSeries.X * PowerSeries.expand 2 (by decide) inverseRueppel

private theorem barrySeries_from_substitution :
    barrySeries = 1 - PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 2) inverseRueppel := by
  rw [barrySeries, PowerSeries.expand_apply]

private theorem barrySeries_coefficients :
    coefficients barrySeries = aerate 1 (fun n => -coefficients inverseRueppel n) := by
  funext n
  cases n with
  | zero =>
    simp [coefficients, barrySeries, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp only [coefficients, barrySeries, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero,
      ite_false, PowerSeries.coeff_succ_X_mul, zero_sub, PowerSeries.coeff_expand, aerate]
    by_cases h : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h
      rw [ite_eq_left (by omega : 2 ∣ 2 * k), ite_eq_left (by omega : (2 * k + 1) % 2 = 1)]
      rw [show (2 * k) / 2 = (2 * k + 1) / 2 by omega]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      simp

private theorem neg_hankel_square {R : Type*} [CommRing R] (a : ℕ → R) (s n : ℕ) :
    (hankel (fun i => -a i) s n).det ^ 2 = (hankel a s n).det ^ 2 := by
  have h : hankel (fun i => -a i) s n = -hankel a s n := by rfl
  rw [h, det_neg, mul_pow, neg_one_pow_square, one_mul]

private theorem inverse_shift_one_square (n : ℕ) :
    (hankel (coefficients inverseRueppel) 1 n).det ^ 2 = 1 := by
  have h0 : coefficients rueppel 0 = 1 := by rw [rueppel_coefficients, rueppelCoeff_zero]
  rw [det_hankel_inverse_shift_one h0 rueppel_mul_inverse, mul_pow,
    neg_one_pow_square, one_mul, rueppel_coefficients, (rueppel_determinant_squares n).2]

private theorem inverse_shift_zero_square (n : ℕ) :
    (hankel (coefficients inverseRueppel) 0 (n + 1)).det ^ 2 = if n % 2 = 0 then 1 else 0 := by
  have h0 : coefficients rueppel 0 = 1 := by rw [rueppel_coefficients, rueppelCoeff_zero]
  rw [det_hankel_inverse_shift_zero h0 rueppel_mul_inverse, mul_pow,
    neg_one_pow_square, one_mul, rueppel_coefficients, rueppel_shift_two_square]

private theorem barry_even_index (k : ℕ) :
    (hankel (coefficients barrySeries) 0 (2 * k + 1)).det = (-1 : ℤ) ^ k := by
  rw [barrySeries_coefficients, det_aerate_odd, neg_hankel_square, inverse_shift_one_square,
    one_mul, mul_one]

private theorem barry_odd_index (k : ℕ) :
    (hankel (coefficients barrySeries) 0 (2 * (k + 1))).det = if k % 2 = 0 then - 1 else 0 := by
  rw [barrySeries_coefficients, det_aerate_even, neg_hankel_square, inverse_shift_zero_square]
  by_cases he : k % 2 = 0
  · simp only [he, ite_true, mul_one]
    exact Odd.neg_one_pow (show Odd (k + 1) from ⟨k / 2, by omega⟩)
  · simp only [he, ite_false, mul_zero]

/-- Barry's Conjecture 10 for every zero-based Hankel transform index. -/
theorem barry_conjecture_10 (n : ℕ) :
    (Matrix.of (fun i j : Fin (n + 1) => PowerSeries.coeff (i.val + j.val)
      (1 - PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 2)
        (PowerSeries.invOfUnit rueppel 1)))).det =
      if n % 4 = 0 then 1 else if n % 4 = 3 then 0 else - 1 := by
  change (hankel (coefficients (1 - PowerSeries.X *
    PowerSeries.subst (PowerSeries.X ^ 2) inverseRueppel)) 0 (n + 1)).det = _
  rw [← barrySeries_from_substitution]
  by_cases he : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [barry_even_index]
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left (by omega : (2 * k) % 4 = 0)]
      exact Even.neg_one_pow (show Even k from ⟨k / 2, by omega⟩)
    · rw [ite_eq_right (by omega : ¬ (2 * k) % 4 = 0),
        ite_eq_right (by omega : ¬ (2 * k) % 4 = 3)]
      exact Odd.neg_one_pow (show Odd k from ⟨k / 2, by omega⟩)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, barry_odd_index,
      ite_eq_right (by omega : ¬ (2 * k + 1) % 4 = 0)]
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left hk, ite_eq_right (by omega : ¬ (2 * k + 1) % 4 = 3)]
    · rw [ite_eq_right hk, ite_eq_left (by omega : (2 * k + 1) % 4 = 3)]

end D5.S3.Combinatorics.Hankel.BarryConjecture10
