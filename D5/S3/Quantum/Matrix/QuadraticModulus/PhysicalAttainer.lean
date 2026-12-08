/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/PhysicalAttainer
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/PhysicalAttainer
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: The evaluated covariance attainer has the original modulus and the actual canonical supported tuple. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.FiberSupport
import D5.S3.Quantum.Matrix.QuadraticModulus.SupportedSource

/-!
# The physical canonical attainer

The same witness attains the explicit support radical, reconstructs the
actual Hermitian original and satisfies both supported source identities.
The modulus is its actual CFC quadratic modulus, not an independently
chosen positive matrix or Kraus covariance.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem blockSquareSum_nonneg (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (W : Matrix ι (Fin 2) ℂ) : 0 ≤ blockSquareSum h B W := by
  apply Finset.sum_nonneg
  intro a _
  have hh := hermitianBlock_isHermitian (h a) (hB a) (fun i => W i a)
  simpa only [hh.eq, pow_two] using
    (Matrix.posSemidef_conjTranspose_mul_self
      (hermitianBlock (h a) (B a) (fun i => W i a))).nonneg

theorem quadraticModulus_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : (quadraticModulus A).IsHermitian :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian

theorem blockOriginal_modulus_sq (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (W : Matrix ι (Fin 2) ℂ) :
    quadraticModulus (blockOriginal h B W) ^ 2 = blockSquareSum h B W := by
  rw [quadraticModulus_blockOriginal h hB,
    CFC.sq_sqrt _ (blockSquareSum_nonneg h hB W)]

private theorem positive_diagonal_block (μ : ℝ) (hμ : 0 ≤ μ)
    {T : Matrix ι ι ℂ} (hT : 0 ≤ T) :
    0 ≤ Matrix.fromBlocks (fun _ _ : Unit => (μ : ℂ)) 0 0 T := by
  let R := Matrix.fromBlocks (fun _ _ : Unit => (Real.sqrt μ : ℂ)) 0 0 (CFC.sqrt T)
  have he : Rᴴ * R = Matrix.fromBlocks (fun _ _ : Unit => (μ : ℂ)) 0 0 T := by
    simp only [R, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, (CFC.sqrt_nonneg T).posSemidef.isHermitian.eq,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, CFC.sqrt_mul_sqrt_self T hT]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hμ]
  rw [← he]
  exact (Matrix.posSemidef_conjTranspose_mul_self R).nonneg

/-- The three literal block equations characterize the actual prescribed
modulus in BOTH directions. All covariance ranks, both kernel crosses,
zero scalar modes and singular complementary matrices are allowed. -/
theorem actual_block_modulus_iff (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (W : Matrix ι (Fin 2) ℂ) (μ : ℝ) (hμ : 0 ≤ μ)
    (T : Matrix ι ι ℂ) (hT : 0 ≤ T) :
    quadraticModulus (blockOriginal h B W) =
        Matrix.fromBlocks (fun _ _ : Unit => (μ : ℂ)) 0 0 T ↔
      (∑ a : Fin 2, h a ^ 2) + (columnCovariance W).trace.re = μ ^ 2 ∧
      blockCancellation h B W = 0 ∧
      (∑ a : Fin 2, B a ^ 2) + columnCovariance W = T ^ 2 := by
  let P := Matrix.fromBlocks (fun _ _ : Unit => (μ : ℂ)) 0 0 T
  have hs : P ^ 2 = Matrix.fromBlocks (fun _ _ : Unit => ((μ ^ 2 : ℝ) : ℂ)) 0 0 (T ^ 2) := by
    simp only [P, pow_two, Matrix.fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, add_zero]
    congr 1
    ext i j
    simp [Matrix.mul_apply, pow_two]
  have hiff : quadraticModulus (blockOriginal h B W) = P ↔
      blockSquareSum h B W = P ^ 2 := by
    constructor
    · intro he
      rw [← blockOriginal_modulus_sq h hB, he]
    · intro he
      rw [quadraticModulus_blockOriginal h hB, he, pow_two]
      exact CFC.sqrt_mul_self P (positive_diagonal_block μ hμ hT)
  rw [hiff, hs]
  constructor
  · intro he
    refine ⟨?_, ?_, ?_⟩
    · have ht := congrArg (fun S => (S (Sum.inl ()) (Sum.inl ())).re) he
      simpa only [blockSquareSum_top, Complex.add_re, map_sum, ← Complex.ofReal_pow,
        Matrix.fromBlocks_apply₁₁, Complex.ofReal_re] using ht
    · ext i
      have hi := congrArg (fun S => S (Sum.inr i) (Sum.inl ())) he
      simpa only [blockSquareSum_lower, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Pi.zero_apply] using hi
    · ext i j
      have hij := congrArg (fun S => S (Sum.inr i) (Sum.inr j)) he
      simpa only [blockSquareSum_plane, Matrix.fromBlocks_apply₂₂] using hij
  · rintro ⟨hm, hc, hplane⟩
    have htr : (((columnCovariance W).trace.re : ℝ) : ℂ) = (columnCovariance W).trace := by
      have hh := congrArg Matrix.trace (Matrix.isHermitian_mul_conjTranspose_self W).eq
      rw [Matrix.trace_conjTranspose] at hh
      apply Complex.ext
      · rfl
      · have hi := congrArg Complex.im hh
        simp only [Complex.star_def, Complex.conj_im] at hi
        change (0 : ℝ) = _
        linarith
    have hm' : (∑ a : Fin 2, (h a : ℂ) ^ 2) + (columnCovariance W).trace = (μ : ℂ) ^ 2 := by
      rw [← htr]
      exact_mod_cast hm
    ext i j
    cases i with
    | inl u =>
      cases u
      cases j with
      | inl u => cases u; simpa only [blockSquareSum_top, Matrix.fromBlocks_apply₁₁] using hm'
      | inr j =>
        rw [← (blockSquareSum_isHermitian h hB W).apply (Sum.inl ()) (Sum.inr j),
          blockSquareSum_lower, hc]
        simp [Matrix.fromBlocks]
    | inr i =>
      cases j with
      | inl u => cases u; simp [blockSquareSum_lower, hc, Matrix.fromBlocks]
      | inr j => simpa only [blockSquareSum_plane, Matrix.fromBlocks_apply₂₂] using congrFun (congrFun hplane i) j

/-- The full same-source canonical conditions hold for the actual
radical-attaining reconstruction, in every covariance rank and every
singular or zero original branch. No actual P or normer is assumed. -/
theorem exists_physical_canonical_attainer (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (F K W₀ : Matrix ι (Fin 2) ℂ)
    (hC : columnCovariance W₀ = columnCovariance F)
    (h₀ : blockCancellation h B W₀ = 0) :
    ∃ W : Matrix ι (Fin 2) ℂ,
      W ∈ compatibleFiber h B (columnCovariance F) ∧
      quadraticModulus (blockOriginal h B W) = quadraticModulus (blockOriginal h B W₀) ∧
      (Kᴴ * W).trace.re = fiberSupportValue h B F K ∧
      (let P := quadraticModulus (blockOriginal h B W₀)
       let hP := quadraticModulus_isHermitian (blockOriginal h B W₀)
       let H := fun a : Fin 2 => hermitianBlock (h a) (B a) (fun i => W i a)
       let V := fun a => H a * supportedInverse hP
       (∀ a, H a * supportProjection hP = H a ∧
         supportProjection hP * H a = H a) ∧
       (∀ a, supportProjection hP * V a = V a ∧
         V a * supportProjection hP = V a ∧
         V a * P = H a ∧ P * (V a)ᴴ = H a) ∧
       (∑ a : Fin 2, (V a)ᴴ * V a) = supportProjection hP) := by
  obtain ⟨W, hW, hm, he⟩ := exists_same_modulus_attainer h hB F K W₀ hC h₀
  refine ⟨W, hW, hm, he, ?_⟩
  dsimp only
  have hsq : (∑ a : Fin 2,
      hermitianBlock (h a) (B a) (fun i => W i a) ^ 2) =
      quadraticModulus (blockOriginal h B W₀) ^ 2 := by
    change blockSquareSum h B W = _
    exact (compatibleFiber_square h hB h₀ (by simpa only [hC] using hW)).trans
      (blockOriginal_modulus_sq h hB W₀).symm
  have hH a := hermitianBlock_isHermitian (h a) (hB a) (fun i => W i a)
  have hcan := actual_canonical_source_identities
    (quadraticModulus_isHermitian (blockOriginal h B W₀)) _ hH hsq
  exact ⟨actual_source_support_crosses
    (quadraticModulus_isHermitian (blockOriginal h B W₀)) _ hH hsq, hcan⟩

end D5.S3.Quantum.Matrix.QuadraticModulus
