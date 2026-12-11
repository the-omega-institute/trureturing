/- GID: D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Energy
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GuptaSharpTwoPower/Energy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directed-edge additive energy and sparse Fourier support. -/

module

public import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Fourier
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-! The energy equality of Theorem 3.15 of Gupta et al. -/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace D5.S3.Combinatorics.Graph.GuptaSharpTwoPower

private theorem sq_sum_sub_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (∑ i, a i) ^ 2 - ∑ i, a i ^ 2 =
      ∑ i, ∑ j ∈ univ.filter (· ≠ i), a i * a j := by
  classical
  rw [pow_two, sum_mul]
  simp_rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [pow_two, ← sum_erase_add _ _ (mem_univ i)]
  have hi : (univ : Finset ι).erase i = univ.filter (· ≠ i) := by
    ext j
    simp
  rw [hi, add_sub_cancel_right]

private theorem sparseCols_fourth_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (B ^ 4).trace.re = (∑ i, ∑ j, Complex.normSq (B i j) ^ 2) ↔ SparseColumns B := by
  let C := B * B
  have hC : C.IsHermitian := by
    change (B * B).conjTranspose = _
    rw [Matrix.conjTranspose_mul, hB.eq]
  have herm (D : Matrix ι ι ℂ) (h : D.IsHermitian) (i j : ι) :
      D i j = conj (D j i) := (congrFun (congrFun h i) j).symm
  have hc (j : ι) : (C j j).re = ∑ i, Complex.normSq (B i j) := by
    change (∑ i, B j i * B i j).re = _
    change Complex.reAddGroupHom (∑ i, B j i * B i j) = _
    rw [map_sum Complex.reAddGroupHom]
    refine sum_congr rfl fun i _ ↦ ?_
    change (B j i * B i j).re = _
    rw [herm B hB j i, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hCim (j : ι) : (C j j).im = 0 :=
    Complex.conj_eq_iff_im.1 (herm C hC j j).symm
  have htr : (B ^ 4).trace.re = ∑ i, ∑ j, Complex.normSq (C i j) := by
    have hpow : B ^ 4 = C * C := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two B, pow_two]
    rw [hpow, Matrix.trace]
    change (∑ i, ∑ j, C i j * C j i).re = _
    simp_rw [show ∀ z : ℂ, z.re = Complex.reAddGroupHom z from fun _ ↦ rfl, map_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    change (C i j * C j i).re = _
    rw [herm C hC j i, Complex.mul_conj, Complex.ofReal_re]
  have hdiff :
      (B ^ 4).trace.re - (∑ i, ∑ j, Complex.normSq (B i j) ^ 2) =
        (∑ j, ∑ i, ∑ k ∈ univ.filter (· ≠ i),
          Complex.normSq (B i j) * Complex.normSq (B k j)) +
        ∑ i, ∑ j ∈ univ.filter (· ≠ i), Complex.normSq (C i j) := by
    rw [htr]
    have hrow (i : ι) : ∑ j, Complex.normSq (C i j) =
        (∑ j ∈ univ.filter (· ≠ i), Complex.normSq (C i j)) +
          (∑ j, Complex.normSq (B j i)) ^ 2 := by
      rw [← sum_erase_add _ _ (mem_univ i)]
      have hi : (univ : Finset ι).erase i = univ.filter (· ≠ i) := by
        ext j
        simp
      rw [hi, Complex.normSq_apply, hCim, mul_zero, add_zero, hc, pow_two]
    simp_rw [hrow, sum_add_distrib]
    rw [sum_comm (f := fun i j ↦ Complex.normSq (B i j) ^ 2)]
    rw [add_comm (∑ i, ∑ j ∈ univ.filter (· ≠ i), Complex.normSq (C i j)),
      add_comm, add_sub_assoc, ← sum_sub_distrib, add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    exact sq_sum_sub_sum_sq (fun i ↦ Complex.normSq (B i j))
  have hnon : ∀ j i k, 0 ≤ Complex.normSq (B i j) * Complex.normSq (B k j) :=
    fun _ _ _ ↦ mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  constructor
  · intro he i k j hi hk
    have hzero : (∑ j, ∑ i, ∑ k ∈ univ.filter (· ≠ i),
        Complex.normSq (B i j) * Complex.normSq (B k j)) = 0 := by
      rw [he, sub_self] at hdiff
      exact (add_eq_zero_iff_of_nonneg
        (sum_nonneg fun j _ ↦ sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦ hnon j i k)
        (sum_nonneg fun i _ ↦ sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)).1 hdiff.symm |>.1
    by_contra! hn
    have hj := (sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦ hnon j i k)).1 hzero j (mem_univ j)
    have hi' := (sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sum_nonneg fun k _ ↦ hnon j i k)).1 hj i (mem_univ i)
    have hz := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ hnon j i k)).1 hi' k
      (by simp [Ne.symm hn])
    exact (mul_ne_zero (mt Complex.normSq_eq_zero.mp hi) (mt Complex.normSq_eq_zero.mp hk)) hz
  · intro hs
    have hc₀ (i j : ι) (h : i ≠ j) : C i j = 0 := by
      change ∑ k, B i k * B k j = 0
      apply sum_eq_zero
      intro k _
      by_cases hz : B i k = 0
      · rw [hz, zero_mul]
      · rw [herm B hB k j]
        have h₂ : B j k = 0 := by by_contra! hne; exact h (hs i j k hz hne)
        rw [h₂, map_zero, mul_zero]
    have hx (j i k : ι) (h : k ≠ i) :
        Complex.normSq (B i j) * Complex.normSq (B k j) = 0 := by
      by_cases hz : B i j = 0
      · simp [hz]
      · have hz' : B k j = 0 := by by_contra! hne; exact h (hs k i j hne hz)
        simp [hz']
    apply sub_eq_zero.mp
    rw [hdiff]
    have hleft : (∑ j, ∑ i, ∑ k ∈ univ.filter (· ≠ i),
        Complex.normSq (B i j) * Complex.normSq (B k j)) = 0 := by
      exact sum_eq_zero fun j _ ↦ sum_eq_zero fun i _ ↦ sum_eq_zero fun k hk ↦
        hx j i k (mem_filter.mp hk).2
    have hright : (∑ i, ∑ j ∈ univ.filter (· ≠ i), Complex.normSq (C i j)) = 0 := by
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j hj
      rw [hc₀ _ _ (Ne.symm (mem_filter.mp hj).2), Complex.normSq_zero]
    rw [hleft, hright, add_zero]

section Cyclic

variable {N : ℕ} [NeZero N]

local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod N) ℂ)

private noncomputable def forwardCharacters : Matrix (ZMod N) (ZMod N) ℂ :=
  fun i x ↦ χ (-(i * x))

private noncomputable def inverseCharacters : Matrix (ZMod N) (ZMod N) ℂ :=
  fun x j ↦ (N : ℂ)⁻¹ * χ (j * x)

private theorem inverse_mul_forward :
    (inverseCharacters : Matrix (ZMod N) (ZMod N) ℂ) * forwardCharacters = 1 := by
  ext x y
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [Matrix.mul_apply, inverseCharacters, forwardCharacters, mul_assoc,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_sum]
  by_cases hxy : x = y
  · subst y
    simp [AddChar.map_zero_eq_one, ZMod.card, inv_mul_cancel₀ hN, Matrix.one_apply_eq]
  · have hs : ∑ j : ZMod N, χ (j * (x - y)) = 0 := by
      simpa only [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one
        (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr hxy))
    rw [hs, mul_zero, Matrix.one_apply_ne hxy]

/-- Entrywise complexification of the rational adjacency. -/
def complexMatrix (A : Matrix (ZMod N) (ZMod N) ℚ) : Matrix (ZMod N) (ZMod N) ℂ :=
  A.map (fun x : ℚ ↦ (x : ℂ))

private theorem fourierMatrix_similarity (A : Matrix (ZMod N) (ZMod N) ℚ) :
    fourierMatrix A = forwardCharacters * complexMatrix A * inverseCharacters := by
  ext i j
  simp only [Matrix.mul_apply, forwardCharacters, inverseCharacters, complexMatrix,
    Matrix.map_apply, sum_mul, fourierMatrix, mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  ring

private theorem trace_fourier_pow (A : Matrix (ZMod N) (ZMod N) ℚ) (n : ℕ) :
    (fourierMatrix A ^ (n + 1)).trace = (complexMatrix A ^ (n + 1)).trace := by
  let F : Matrix (ZMod N) (ZMod N) ℂ := forwardCharacters
  let G : Matrix (ZMod N) (ZMod N) ℂ := inverseCharacters
  let X := complexMatrix A
  have hGF : G * F = 1 := inverse_mul_forward
  have hB : fourierMatrix A = F * X * G := fourierMatrix_similarity _
  have hp (k : ℕ) : (fourierMatrix A) ^ (k + 1) = F * (X ^ (k + 1)) * G := by
    induction k with
    | zero => simpa only [zero_add, pow_one] using hB
    | succ k =>
      rw [pow_succ, ‹fourierMatrix A ^ (k + 1) = _›, hB, pow_succ]
      calc
        _ = F * X ^ (k + 1) * (G * F) * X * G := by noncomm_ring
        _ = _ := by rw [hGF, mul_one, Matrix.mul_assoc F, ← pow_succ]
  rw [hp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGF, one_mul]

/-- Cyclic convolution of the directed-edge indicator with itself. -/
def edgeConvolution (A : Matrix (ZMod N) (ZMod N) ℚ) :
    Matrix (ZMod N) (ZMod N) ℚ :=
  fun u v ↦ ∑ x : ZMod N, ∑ y : ZMod N, A x y * A (u - x) (v - y)

/-- Sum of the squares of the ordered directed-edge pair counts. -/
noncomputable def edgeAdditiveEnergy (A : Matrix (ZMod N) (ZMod N) ℚ) : ℝ :=
  ∑ u : ZMod N, ∑ v : ZMod N, ((edgeConvolution A u v : ℚ) : ℝ) ^ 2

private theorem convolution_isSymm (A : Matrix (ZMod N) (ZMod N) ℚ) (hA : A.IsSymm) :
    (edgeConvolution A).IsSymm := by
  ext u v
  change edgeConvolution A v u = edgeConvolution A u v
  have h (x y : ZMod N) : A x y = A y x := (congrFun (congrFun hA x) y).symm
  unfold edgeConvolution
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
    rw [h y x, h (v - y) (u - x)]

private theorem trace_mul_self_eq_normSq {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (B * B).trace.re = ∑ i, ∑ j, Complex.normSq (B i j) := by
  change Complex.reAddGroupHom (∑ i, ∑ j, B i j * B j i) = _
  simp only [map_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  change (B i j * B j i).re = _
  have h : B j i = conj (B i j) := (congrFun (congrFun hB j) i).symm
  rw [h, Complex.mul_conj, Complex.ofReal_re]

private theorem fourier_parseval_symm (A : Matrix (ZMod N) (ZMod N) ℚ) (hA : A.IsSymm) :
    (∑ i, ∑ j, Complex.normSq (fourierMatrix A i j)) =
      ∑ i, ∑ j, ((A i j : ℚ) : ℝ) ^ 2 := by
  have hAc : (complexMatrix A).IsHermitian := by
    ext i j
    change conj (A j i : ℂ) = (A i j : ℂ)
    rw [map_ratCast, show A j i = A i j from congrFun (congrFun hA i) j]
  rw [← trace_mul_self_eq_normSq _ (fourierMatrix_isHermitian A hA), ← pow_two,
    trace_fourier_pow A 1, pow_two, trace_mul_self_eq_normSq _ hAc]
  simp [complexMatrix, Complex.normSq_apply, pow_two]

private theorem fourier_convolution (A : Matrix (ZMod N) (ZMod N) ℚ) (i j : ZMod N) :
    fourierMatrix (edgeConvolution A) i j = (N : ℂ) * fourierMatrix A i j ^ 2 := by
  let K (t : ZMod N × ZMod N) := (A t.1 t.2 : ℂ)
  let ψ (t : ZMod N × ZMod N) := χ (j * t.2 - i * t.1)
  have hψ (p q : ZMod N × ZMod N) : ψ (p + q) = ψ p * ψ q := by
    change χ (j * (p.2 + q.2) - i * (p.1 + q.1)) = _
    rw [show j * (p.2 + q.2) - i * (p.1 + q.1) =
      (j * p.2 - i * p.1) + (j * q.2 - i * q.1) by ring, AddChar.map_add_eq_mul]
  have hconv (p : ZMod N × ZMod N) :
      (edgeConvolution A p.1 p.2 : ℂ) = ∑ q : ZMod N × ZMod N, K q * K (p - q) := by
    simp only [edgeConvolution, Rat.cast_sum, Rat.cast_mul, Fintype.sum_prod_type, K,
      Prod.fst_sub, Prod.snd_sub]
  have hb : fourierMatrix A i j = (N : ℂ)⁻¹ * ∑ p : ZMod N × ZMod N, K p * ψ p := by
    simp only [fourierMatrix, Fintype.sum_prod_type, K, ψ]
  have hc : fourierMatrix (edgeConvolution A) i j = (N : ℂ)⁻¹ *
      ∑ p : ZMod N × ZMod N, (∑ q : ZMod N × ZMod N, K q * K (p - q)) * ψ p := by
    rw [fourierMatrix, Fintype.sum_prod_type]
    apply congrArg ((N : ℂ)⁻¹ * ·)
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by
      simpa only [ψ] using congrArg (· * ψ (u, v)) (hconv (u, v))
  have hshift (q : ZMod N × ZMod N) :
      (∑ p : ZMod N × ZMod N, (K q * K (p - q)) * ψ p) =
        (K q * ψ q) * ∑ p : ZMod N × ZMod N, K p * ψ p := by
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.subRight q) _ _
    intro p
    change _ = (K q * ψ q) * (K (p - q) * ψ (p - q))
    have hp : ψ p = ψ q * ψ (p - q) := by
      rw [← hψ, add_comm q, sub_add_cancel]
    rw [hp]
    ring
  rw [hb, hc]
  simp_rw [sum_mul]
  rw [sum_comm]
  have hs : (∑ q : ZMod N × ZMod N, ∑ p : ZMod N × ZMod N, (K q * K (p - q)) * ψ p) =
      (∑ p : ZMod N × ZMod N, K p * ψ p) ^ 2 := by
    simp_rw [hshift, ← sum_mul, pow_two]
  rw [hs]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mul_pow, ← mul_assoc, pow_two ((N : ℂ)⁻¹), ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

private theorem edgeEnergy_fourier (A : Matrix (ZMod N) (ZMod N) ℚ) (hA : A.IsSymm) :
    edgeAdditiveEnergy A =
      (N : ℝ) ^ 2 * ∑ i, ∑ j, Complex.normSq (fourierMatrix A i j) ^ 2 := by
  unfold edgeAdditiveEnergy
  rw [← fourier_parseval_symm _ (convolution_isSymm A hA)]
  simp_rw [fourier_convolution, map_mul, map_pow]
  have hN : Complex.normSq (N : ℂ) = (N : ℝ) ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  simp only [hN, mul_sum]

/-- Literal spectral energy equality for a fixed cyclic labeling. -/
def SpectralSharp (A : Matrix (ZMod N) (ZMod N) ℚ) : Prop :=
  edgeAdditiveEnergy A = (N : ℝ) ^ 2 * (complexMatrix A ^ 4).trace.re

/-- In Theorem 3.15 the directed-edge energy equals the spectral bound exactly
for matrices with sparse columns in the normalized Fourier basis. -/
theorem spectralSharp_iff_sparseColumns (A : Matrix (ZMod N) (ZMod N) ℚ) (hA : A.IsSymm) :
    SpectralSharp A ↔ SparseColumns (fourierMatrix A) := by
  unfold SpectralSharp
  rw [edgeEnergy_fourier A hA, ← trace_fourier_pow A 3]
  have hN : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [mul_right_inj' hN, eq_comm, sparseCols_fourth_trace _ (fourierMatrix_isHermitian A hA)]

end Cyclic

end D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
