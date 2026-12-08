/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/SourceCharts
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/SourceCharts
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: Every actual complex original has a full minimum-mode Hermitian block chart. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.PhysicalAttainer
import D5.S3.Quantum.Matrix.QuadraticModulus.CoordinateTransport
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Actual minimum-mode charts

The index complement belongs to an actual minimum eigenmode of Q(A).
The full algebra equivalence carries the source, modulus, tests and trace.
Singular and zero originals use the same construction.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- The complete carrier, with one mode and its exact complement. -/
def modeEquiv (j : n) : (Unit ⊕ {i : n // i ≠ j}) ≃ n where
  toFun := Sum.elim (fun _ => j) Subtype.val
  invFun i := if hi : i = j then Sum.inl () else Sum.inr ⟨i, hi⟩
  left_inv x := by cases x with
    | inl u => cases u; simp
    | inr i => simp [i.property]
  right_inv i := by by_cases hi : i = j <;> simp [hi]

private def reindexStarAlgEquiv (e : n ≃ k) :
    Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix k k ℂ where
  __ := Matrix.reindexAlgEquiv ℂ ℂ e
  map_star' A := by ext i j; rfl

/-- Full star algebra coordinates carry the actual quadratic modulus,
including every support and zero branch. -/
theorem quadraticModulus_map (φ : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix k k ℂ)
    (A : Matrix n n ℂ) : quadraticModulus (φ A) = φ (quadraticModulus A) := by
  let G := (1 / 2 : ℂ) • (Aᴴ * A + A * Aᴴ)
  have hG : 0 ≤ G := by
    apply smul_nonneg (by norm_num : (0 : ℂ) ≤ 1 / 2)
    exact add_nonneg (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
      (Matrix.posSemidef_self_mul_conjTranspose A).nonneg
  have hs : quadraticModulus A * quadraticModulus A = G :=
    CFC.sqrt_mul_sqrt_self G hG
  have hpos : 0 ≤ φ (quadraticModulus A) := by
    let R := CFC.sqrt (quadraticModulus A)
    have hRR : Rᴴ * R = quadraticModulus A := by
      rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg G)
    rw [← hRR, map_mul, ← Matrix.star_eq_conjTranspose,
      map_star, Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_conjTranspose_mul_self (φ R)).nonneg
  unfold quadraticModulus
  apply CFC.sqrt_unique
  · rw [← map_mul, hs]
    simp only [G, map_smul, map_add, map_mul, ← Matrix.star_eq_conjTranspose, map_star]
  · exact hpos

/-- The SAME spectral chart carries all paired data. -/
def sourceChart (A : Matrix n n ℂ) (j : n) :
    Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix (Unit ⊕ {i : n // i ≠ j})
      (Unit ⊕ {i : n // i ≠ j}) ℂ :=
  (Matrix.conjStarAlgAut ℂ _ (star (quadraticModulus_isHermitian A).eigenvectorUnitary)).trans
    (reindexStarAlgEquiv (modeEquiv j).symm)

theorem sourceChart_trace (A X : Matrix n n ℂ) (j : n) :
    (sourceChart A j X).trace = X.trace := by
  change (Matrix.reindexAlgEquiv ℂ ℂ (modeEquiv j).symm
    (Matrix.conjStarAlgAut ℂ _ (star (quadraticModulus_isHermitian A).eigenvectorUnitary) X)).trace = _
  rw [← trace_conjugate (star (quadraticModulus_isHermitian A).eigenvectorUnitary) X]
  unfold Matrix.trace
  exact Equiv.sum_comp (modeEquiv j) _

theorem sourceChart_modulus (A : Matrix n n ℂ) (j : n) :
    quadraticModulus (sourceChart A j A) =
      Matrix.diagonal (fun i =>
        ((quadraticModulus_isHermitian A).eigenvalues (modeEquiv j i) : ℂ)) := by
  rw [quadraticModulus_map]
  change Matrix.reindexAlgEquiv ℂ ℂ (modeEquiv j).symm
      (Matrix.conjStarAlgAut ℂ _ (star (quadraticModulus_isHermitian A).eigenvectorUnitary)
        (quadraticModulus A)) = _
  rw [(quadraticModulus_isHermitian A).conjStarAlgAut_star_eigenvectorUnitary]
  ext i l
  by_cases hi : i = l <;> simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.diagonal, Function.comp_def, hi, (modeEquiv j).injective.eq_iff]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def blockScalar (H : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) : ℝ :=
  (H (Sum.inl ()) (Sum.inl ())).re

def blockPlane (H : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) : Matrix ι ι ℂ := H.toBlocks₂₂

def blockColumns (H : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :
    Matrix ι (Fin 2) ℂ := fun i a => H a (Sum.inr i) (Sum.inl ())

theorem hermitianBlock_of_source {H : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ}
    (hH : H.IsHermitian) :
    hermitianBlock (blockScalar H) (blockPlane H)
      (fun i => H (Sum.inr i) (Sum.inl ())) = H := by
  ext i j
  cases i with
  | inl u =>
    cases u
    cases j with
    | inl u =>
      cases u
      have hh := hH.apply (Sum.inl ()) (Sum.inl ())
      apply Complex.ext
      · rfl
      · have hi := congrArg Complex.im hh
        simp only [Complex.star_def, Complex.conj_im] at hi
        change (0 : ℝ) = _
        linarith
    | inr j => exact hH.apply (Sum.inl ()) (Sum.inr j)
  | inr i => cases j <;> rfl

/-- Full actual Cartesian components, without a rank restriction. -/
def cartesianParts (A : Matrix n n ℂ) : Fin 2 → Matrix n n ℂ :=
  ![(realPart A : Matrix n n ℂ), (imaginaryPart A : Matrix n n ℂ)]

theorem cartesianParts_isHermitian (A : Matrix n n ℂ) (a : Fin 2) :
    (cartesianParts A a).IsHermitian := by
  fin_cases a
  · exact (realPart A).property
  · exact (imaginaryPart A).property

theorem blockOriginal_of_source (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :
    blockOriginal (fun a => blockScalar (cartesianParts A a))
      (fun a => blockPlane (cartesianParts A a)) (blockColumns (cartesianParts A)) = A := by
  unfold blockOriginal blockColumns
  rw [hermitianBlock_of_source (cartesianParts_isHermitian A 0),
    hermitianBlock_of_source (cartesianParts_isHermitian A 1)]
  exact realPart_add_I_smul_imaginaryPart A

/-- A diagonal actual modulus forces the full COMPLEX cancellation. -/
theorem cancellation_of_diagonal_modulus
    (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) (t : (Unit ⊕ ι) → ℝ)
    (hP : quadraticModulus A = Matrix.diagonal (fun i => (t i : ℂ))) :
    blockCancellation (fun a => blockScalar (cartesianParts A a))
      (fun a => blockPlane (cartesianParts A a)) (blockColumns (cartesianParts A)) = 0 := by
  let H := cartesianParts A
  have hB a : (blockPlane (H a)).IsHermitian :=
    (cartesianParts_isHermitian A a).submatrix Sum.inr
  have hp : 0 ≤ blockSquareSum (fun a => blockScalar (H a))
      (fun a => blockPlane (H a)) (blockColumns H) := by
    apply Finset.sum_nonneg
    intro a _
    have hh := hermitianBlock_isHermitian (blockScalar (H a)) (hB a)
      (fun i => blockColumns H i a)
    simpa only [hh.eq, pow_two] using
      (Matrix.posSemidef_conjTranspose_mul_self
        (hermitianBlock (blockScalar (H a)) (blockPlane (H a))
          (fun i => blockColumns H i a))).nonneg
  have hs := congrArg (fun P : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ => P ^ 2)
    (quadraticModulus_blockOriginal (fun a => blockScalar (H a)) hB (blockColumns H))
  rw [blockOriginal_of_source A, CFC.sq_sqrt _ hp, hP, pow_two,
    Matrix.diagonal_mul_diagonal] at hs
  ext i
  have he := congrArg (fun S => S (Sum.inr i) (Sum.inl ())) hs
  simpa only [blockSquareSum_lower, Matrix.diagonal_apply_ne (by simp), Pi.zero_apply] using he.symm

/-- Every original admits a minimum-mode chart and full cancellation.
There is no faithfulness, phase, covariance-rank or output restriction. -/
theorem exists_actual_minimum_chart [Nonempty n] (A : Matrix n n ℂ) :
    ∃ j : n,
      (∀ i, (quadraticModulus_isHermitian A).eigenvalues j ≤
        (quadraticModulus_isHermitian A).eigenvalues i) ∧
      blockCancellation
        (fun a => blockScalar (cartesianParts (sourceChart A j A) a))
        (fun a => blockPlane (cartesianParts (sourceChart A j A) a))
        (blockColumns (cartesianParts (sourceChart A j A))) = 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (quadraticModulus_isHermitian A).eigenvalues Finset.univ_nonempty
  exact ⟨j, fun i => hj i (Finset.mem_univ i),
    cancellation_of_diagonal_modulus _ _ (sourceChart_modulus A j)⟩

end D5.S3.Quantum.Matrix.QuadraticModulus
