/- GID: D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unit equivariance of the sparse Fourier support of a rational graph matrix. -/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring

/-! The mixed-sign Fourier matrix in the positive character basis of Gupta et al. -/

@[expose] public section

open scoped BigOperators ComplexConjugate ZMod Polynomial
open Finset

namespace D5.S3.Combinatorics.Graph.GuptaSharpTwoPower

variable {N : ℕ} [NeZero N]

/-- The matrix in the positive normalized character basis. Its entry `(i,j)` has
the negative exponent at the row frequency and the positive exponent at the column frequency. -/
noncomputable def fourierMatrix (A : Matrix (ZMod N) (ZMod N) ℚ) :
    Matrix (ZMod N) (ZMod N) ℂ := fun i j ↦
  (N : ℂ)⁻¹ * ∑ x : ZMod N, ∑ y : ZMod N,
    (A x y : ℂ) * ZMod.stdAddChar (j * y - i * x)

/-- Every column of the matrix has at most one nonzero entry. -/
def SparseColumns {ι : Type*} (B : Matrix ι ι ℂ) : Prop :=
  ∀ i k j, B i j ≠ 0 → B k j ≠ 0 → i = k

private theorem stdAddChar_pow (x : ZMod N) (a : ℕ) :
    ZMod.stdAddChar ((a : ZMod N) * x) = ZMod.stdAddChar x ^ a := by
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

private theorem stdAddChar_primitive :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod N)) N := by
  constructor
  · rw [← stdAddChar_pow, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  · intro l hl
    rw [← stdAddChar_pow, mul_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N)),
      ZMod.injective_stdAddChar.eq_iff, ZMod.natCast_eq_zero_iff] at hl
    exact hl

/-- Simultaneous multiplication of the frequencies by a unit preserves support.
Both evaluations use the same rational cyclotomic minimal polynomial. -/
theorem fourierMatrix_mul_eq_zero_iff (A : Matrix (ZMod N) (ZMod N) ℚ)
    (u : (ZMod N)ˣ) (i j : ZMod N) :
    fourierMatrix A (↑u * i) (↑u * j) = 0 ↔ fourierMatrix A i j = 0 := by
  let P : ℚ[X] := ∑ x : ZMod N, ∑ y : ZMod N,
    Polynomial.C (A x y) * Polynomial.X ^ (j * y - i * x).val
  let ζ := ZMod.stdAddChar (1 : ZMod N)
  let a := (u : ZMod N).val
  have heval (b : ℕ) : Polynomial.aeval (ζ ^ b) P =
      ∑ x : ZMod N, ∑ y : ZMod N,
        (A x y : ℂ) * ZMod.stdAddChar ((b : ZMod N) * (j * y - i * x)) := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      stdAddChar_pow]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    have h := stdAddChar_pow (1 : ZMod N) (j * y - i * x).val
    rw [mul_one, ZMod.natCast_zmod_val] at h
    rw [h, ← pow_mul, ← pow_mul, Nat.mul_comm]
    have hrat (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℂ) q
    rw [hrat]
  have h₁ : fourierMatrix A i j = (N : ℂ)⁻¹ * Polynomial.aeval ζ P := by
    rw [← pow_one ζ, heval]
    simp [fourierMatrix]
  have h₂ : fourierMatrix A (↑u * i) (↑u * j) =
      (N : ℂ)⁻¹ * Polynomial.aeval (ζ ^ a) P := by
    rw [heval, ZMod.natCast_zmod_val]
    unfold fourierMatrix
    simp only [mul_sub, mul_assoc]
  have hζ : IsPrimitiveRoot ζ N := stdAddChar_primitive
  have hζa : IsPrimitiveRoot (ζ ^ a) N := hζ.pow_of_coprime a (ZMod.val_coe_unit_coprime u)
  have hmin : minpoly ℚ (ζ ^ a) = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζa (NeZero.pos N),
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ (NeZero.pos N)]
  rw [h₁, h₂]
  simp only [mul_eq_zero, inv_eq_zero, Nat.cast_ne_zero.mpr (NeZero.ne N), false_or,
    ← minpoly.dvd_iff, hmin]

private theorem conj_stdAddChar (t : ZMod N) :
    conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

/-- The mixed-sign Fourier matrix is Hermitian for real symmetric input. -/
theorem fourierMatrix_isHermitian (A : Matrix (ZMod N) (ZMod N) ℚ) (hA : A.IsSymm) :
    (fourierMatrix A).IsHermitian := by
  ext i j
  change conj (fourierMatrix A j i) = fourierMatrix A i j
  simp only [fourierMatrix, map_mul, map_inv₀, map_natCast, map_sum,
    map_ratCast, conj_stdAddChar, neg_sub]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [show A y x = A x y from congrFun (congrFun hA x) y]

/-- A sparse Fourier matrix with nonzero zero-frequency entry is supported by an
equivariant involution. On a zero column the involution fixes the frequency. -/
theorem exists_frequency_involution (A : Matrix (ZMod N) (ZMod N) ℚ)
    (hA : A.IsSymm) (hsparse : SparseColumns (fourierMatrix A))
    (h00 : fourierMatrix A 0 0 ≠ 0) :
    ∃ τ : ZMod N → ZMod N, Function.Involutive τ ∧ τ 0 = 0 ∧
      (∀ (u : (ZMod N)ˣ) p, τ (↑u * p) = ↑u * τ p) ∧
      (∀ (u : (ZMod N)ˣ) p, fourierMatrix A (τ p) p ≠ 0 →
        fourierMatrix A (τ (↑u * p)) (↑u * p) ≠ 0) ∧
      (∀ i j, fourierMatrix A i j ≠ 0 ↔ i = τ j ∧ fourierMatrix A (τ j) j ≠ 0) := by
  classical
  let B := fourierMatrix A
  let active (j : ZMod N) := ∃ i, B i j ≠ 0
  let τ (j : ZMod N) := if h : active j then h.choose else j
  have support (i j : ZMod N) (h : B i j ≠ 0) : i = τ j := by
    have hj : active j := ⟨i, h⟩
    simpa only [τ, dite_eq_left hj] using hsparse i hj.choose j h hj.choose_spec
  have nonzero_at (j : ZMod N) (h : active j) : B (τ j) j ≠ 0 := by
    simpa only [τ, dite_eq_left h] using h.choose_spec
  have hH := fourierMatrix_isHermitian A hA
  refine ⟨τ, ?_, (support 0 0 h00).symm, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : active j
    · apply Eq.symm
      apply support j (τ j)
      have h := congrFun (congrFun hH j) (τ j)
      change conj (B (τ j) j) = B j (τ j) at h
      rw [← h]
      intro hz
      apply nonzero_at j hj
      exact (starRingEnd ℂ).injective (by simpa only [map_zero] using hz)
    · have h : τ j = j := dite_eq_right hj
      rw [h, h]
  · intro u j
    by_cases hj : active j
    · exact (support _ _ ((fourierMatrix_mul_eq_zero_iff A u (τ j) j).not.2
        (nonzero_at j hj))).symm
    · have hu : ¬active (↑u * j) := by
        rintro ⟨i, hi⟩
        apply hj
        refine ⟨↑u⁻¹ * i, (fourierMatrix_mul_eq_zero_iff A u _ j).not.1 ?_⟩
        rwa [← mul_assoc, Units.mul_inv, one_mul]
      simp only [τ, dite_eq_right hj, dite_eq_right hu]
  · intro u j hj
    have hu := (fourierMatrix_mul_eq_zero_iff A u (τ j) j).not.2 hj
    rwa [← support _ _ hu]
  · intro i j
    constructor
    · intro h
      exact ⟨support i j h, nonzero_at j ⟨i, h⟩⟩
    · rintro ⟨rfl, h⟩
      exact h

private theorem sum_stdAddChar_dft (f : ZMod N → ℂ) (x : ZMod N) :
    ∑ i : ZMod N, ZMod.stdAddChar (i * x) * ZMod.dft f i = (N : ℂ) * f x := by
  have h := congrFun (ZMod.dft_dft f) (-x)
  simpa only [ZMod.dft_apply (ZMod.dft f), mul_neg, neg_neg, smul_eq_mul] using h

private theorem fourierMatrix_dft (A : Matrix (ZMod N) (ZMod N) ℚ)
    (i j : ZMod N) :
    fourierMatrix A i j = (N : ℂ)⁻¹ *
      ZMod.dft (fun y ↦ ZMod.dft (fun x ↦ (A x y : ℂ)) i) (-j) := by
  simp only [fourierMatrix, ZMod.dft_apply, smul_eq_mul,
    AddChar.map_add_eq_mul, sub_eq_add_neg, mul_neg, neg_neg]
  apply congrArg ((N : ℂ)⁻¹ * ·)
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_comm j y, mul_comm i x]
  ring

/-- Invert the mixed-sign Fourier transform using the opposite signs. -/
theorem fourierMatrix_inverse (A : Matrix (ZMod N) (ZMod N) ℚ) (x y : ZMod N) :
    (A x y : ℂ) = (N : ℂ)⁻¹ * ∑ j : ZMod N, ∑ i : ZMod N,
      fourierMatrix A i j * ZMod.stdAddChar (i * x - j * y) := by
  let f (i y : ZMod N) := ZMod.dft (fun x ↦ (A x y : ℂ)) i
  have h (i : ZMod N) :
      ∑ j : ZMod N, ZMod.stdAddChar (-(j * y)) * ZMod.dft (f i) (-j) =
        (N : ℂ) * f i y := by
    rw [← sum_stdAddChar_dft (f i) y]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun j ↦ by rw [Equiv.neg_apply, neg_mul])
  simp_rw [sub_eq_add_neg, AddChar.map_add_eq_mul, fourierMatrix_dft]
  change (A x y : ℂ) = (N : ℂ)⁻¹ * ∑ j : ZMod N, ∑ i : ZMod N,
    ((N : ℂ)⁻¹ * ZMod.dft (f i) (-j)) *
      (ZMod.stdAddChar (i * x) * ZMod.stdAddChar (-(j * y)))
  rw [sum_comm]
  have hsum : ∀ i j : ZMod N, ((N : ℂ)⁻¹ * ZMod.dft (f i) (-j)) *
      (ZMod.stdAddChar (i * x) * ZMod.stdAddChar (-(j * y))) =
        (N : ℂ)⁻¹ * ZMod.stdAddChar (i * x) *
          (ZMod.stdAddChar (-(j * y)) * ZMod.dft (f i) (-j)) := by
    intro i j
    ring
  simp_rw [hsum, ← mul_sum, h]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [mul_assoc, mul_left_comm (ZMod.stdAddChar _) (N : ℂ), ← mul_assoc (N : ℂ)⁻¹,
    inv_mul_cancel₀ hn, one_mul]
  rw [sum_stdAddChar_dft, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
