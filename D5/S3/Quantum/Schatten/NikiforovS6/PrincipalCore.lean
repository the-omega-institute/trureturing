/- GID: D5/S3/Quantum/Schatten/NikiforovS6/PrincipalCore
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/PrincipalCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A column basis gives a principal core and exact reconstruction. -/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Principal cores of symmetric matrices and their exact Schur reconstruction. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix
open scoped BigOperators

private theorem core_from_columns {K ι k : Type*} [Field K]
    [Fintype k] [DecidableEq k] {A : Matrix ι ι K} (hA : A.IsSymm)
    (e : k → ι) (hlin : LinearIndependent K (fun i => A.col (e i)))
    (hspan : Set.range A.col ⊆ Submodule.span K (Set.range (fun i => A.col (e i)))) :
    let B := A.submatrix e e
    let U := A.submatrix id e
    B.det ≠ 0 ∧ A = U * B⁻¹ * Uᵀ := by
  classical
  let B := A.submatrix e e
  let U := A.submatrix id e
  have hu : Function.Injective U.mulVec :=
    Matrix.mulVec_injective_iff.mpr hlin
  have hw (j : ι) : ∃ x, U *ᵥ x = A.col j := by
    have hj := hspan (Set.mem_range_self j)
    change A.col j ∈ Submodule.span K (Set.range U.col) at hj
    rw [← Matrix.range_mulVecLin] at hj
    exact hj
  choose w hw using hw
  let W : Matrix k ι K := fun i j => w j i
  have hfact : A = U * W := by
    ext i j
    exact (congrFun (hw j) i).symm
  have ht : Uᵀ = B * W := by
    ext i j
    have h := congrArg (fun M : Matrix ι ι K => M (e i) j) hfact
    exact (hA.apply (e i) j).trans h
  have hb : B.IsSymm := hA.submatrix e
  have ht' : U = Wᵀ * B := by
    have h := congrArg Matrix.transpose ht
    simpa only [transpose_transpose, transpose_mul, hb.eq] using h
  have hi : IsUnit B := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    apply hu
    rw [ht', ← mulVec_mulVec, ← mulVec_mulVec, hxy]
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hi
  refine ⟨hdet.ne_zero, ?_⟩
  calc
    A = U * W := hfact
    _ = U * B⁻¹ * (B * W) := by
      rw [Matrix.mul_assoc U, ← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul _ hdet]
      simp
    _ = U * B⁻¹ * Uᵀ := by rw [ht]

/-- A nonzero specified column belongs to an invertible principal core of order
equal to the rank. The corresponding full columns reconstruct the matrix. -/
theorem exists_principal_core_containing {K ι : Type*} [Field K] [Fintype ι]
    {A : Matrix ι ι K} (hA : A.IsSymm) (j : ι) (hj : A.col j ≠ 0) :
    ∃ e : Fin A.rank ↪ ι, j ∈ Set.range e ∧
      (A.submatrix e e).det ≠ 0 ∧
      A = A.submatrix id e * (A.submatrix e e)⁻¹ * (A.submatrix id e)ᵀ := by
  classical
  have hsingle : LinearIndepOn K A.col {j} := by
    rwa [linearIndepOn_singleton_iff]
  obtain ⟨b, -, hjb, hspan, hb⟩ := exists_linearIndepOn_extension
    hsingle (Set.subset_univ ({j} : Set ι))
  have heq : Set.range (fun i : b => A.col i) = A.col '' b := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
  have hspan' : Submodule.span K (Set.range (fun i : b => A.col i)) =
      Submodule.span K (Set.range A.col) := by
    rw [heq, ← Set.image_univ]
    exact le_antisymm (Submodule.span_mono (Set.image_mono (Set.subset_univ b)))
      (Submodule.span_le.mpr hspan)
  have hcard : Fintype.card b = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan']
    exact linearIndependent_iff_card_eq_finrank_span.mp hb
  let f := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin A.rank ↪ ι := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hespan : Set.range A.col ⊆ Submodule.span K (Set.range (fun i => A.col (e i))) := by
    change Set.range A.col ⊆ Submodule.span K (Set.range ((fun i : b => A.col i) ∘ f))
    rw [f.surjective.range_comp, hspan']
    exact Submodule.subset_span
  obtain ⟨hd, hs⟩ := core_from_columns hA e (hb.comp f f.injective) hespan
  exact ⟨e, ⟨f.symm ⟨j, hjb (Set.mem_singleton j)⟩, by simp [e]⟩, hd, hs⟩

/-- Taking the principal entries of the cubic relation gives the covariance
identity using the same selected columns. -/
theorem principal_core_gram_identity {K ι k : Type*} [Field K] [Fintype ι] [Fintype k]
    [DecidableEq k] {A : Matrix ι ι K} (hA : A.IsSymm) (e : k → ι) {c : K}
    (hc : A * A * A = c • A)
    (hSchur : A = A.submatrix id e * (A.submatrix e e)⁻¹ * (A.submatrix id e)ᵀ) :
    let B := A.submatrix e e
    let U := A.submatrix id e
    let G := Uᵀ * U
    G * B⁻¹ * G = c • B := by
  let B := A.submatrix e e
  let U := A.submatrix id e
  have hmiddle : Uᵀ * A * U = c • B := by
    ext i j
    have hh := congrArg (fun M : Matrix ι ι K => M (e i) (e j)) hc
    simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, id_eq, U, B, hA.apply] using hh
  calc
    (Uᵀ * U) * B⁻¹ * (Uᵀ * U) = Uᵀ * (U * B⁻¹ * Uᵀ) * U := by simp only [Matrix.mul_assoc]
    _ = c • B := by rw [← hSchur]; exact hmiddle

end D5.S3.Quantum.Schatten.NikiforovS6
