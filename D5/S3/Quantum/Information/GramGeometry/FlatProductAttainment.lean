/- GID: D5/S3/Quantum/Information/GramGeometry/FlatProductAttainment
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/FlatProductAttainment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Direct sums and coordinate relabeling on the flat real product-statistics fiber. -/

import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)

abbrev State (ι κ : Type*) := Matrix (ι × κ) (ι × κ) ℝ

def FlatRaw {ι κ : Type*} [Fintype ι] [Fintype κ] (B : State ι κ) : Prop :=
  ∀ u v,
    let w := productVector u v
    w ⬝ᵥ (B *ᵥ w) = (u ⬝ᵥ u) * (v ⬝ᵥ v)

private theorem trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) :
    (M.submatrix e e).trace = M.trace := by
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply] using
    e.sum_comp (fun i => M i i)

private theorem quadratic_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) (x : α → ℝ) :
    x ⬝ᵥ (M.submatrix e e *ᵥ x) = (x ∘ e.symm) ⬝ᵥ (M *ᵥ (x ∘ e.symm)) := by
  rw [Matrix.submatrix_mulVec_equiv M x e e]
  rw [comp_equiv_symm_dotProduct]

private theorem trace_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) :
    (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem dotProduct_split {α β : Type*} [Fintype α] [Fintype β]
    (x y : α ⊕ β → ℝ) :
    x ⬝ᵥ y = (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem quadratic_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) (x : α ⊕ β → ℝ) :
    x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
        (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
  rw [Matrix.fromBlocks_mulVec, dotProduct_split]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

private theorem blocks_psd {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,fun x => ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hD.isHermitian.eq]
  · rw [star_trivial, quadratic_fromBlocks]
    have ha := hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have hd := hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simpa only [star_trivial] using add_nonneg ha hd

private theorem rank_block_diag {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    (B : Matrix ι ι K) (S : Matrix κ κ K) :
    (fromBlocks B 0 0 S).rank = B.rank + S.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ K K
  let A := (fromBlocks B 0 0 S).mulVecLin
  have hmap : Submodule.map e.toLinearMap A.range = B.mulVecLin.range.prod
      S.mulVecLin.range := by
    have h : e.toLinearMap.comp A = (B.mulVecLin.prodMap S.mulVecLin).comp e.toLinearMap := by
      apply LinearMap.ext
      intro v
      change e (fromBlocks B 0 0 S *ᵥ v) = (B *ᵥ (v ∘ Sum.inl), S *ᵥ (v ∘ Sum.inr))
      simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
      rfl
    rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ e.range,
      LinearMap.range_prodMap]
  change Module.finrank K A.range = B.rank + S.rank
  rw [(e.ofSubmodules _ _ hmap).finrank_eq, (Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod]
  rfl

/-- Join matrices on disjoint sets of right-factor coordinates. -/
def sumState {ι α β : Type*} (A : State ι α) (D : State ι β) : State ι (α ⊕ β) :=
  let e := Equiv.prodSumDistrib ι α β
  (Matrix.fromBlocks A 0 0 D).submatrix e e

/-- The sum preserves raw flatness and adds squared traces and ranks. -/
theorem sum_attainment {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (A : State ι α) (D : State ι β) :
    let B := sumState A D
    A.PosSemidef → D.PosSemidef → FlatRaw A → FlatRaw D →
    B.PosSemidef ∧ FlatRaw B ∧ (B*B).trace = (A*A).trace + (D*D).trace ∧
      B.rank = A.rank + D.rank := by
  dsimp only
  intro hA hD hAf hDf
  let e := Equiv.prodSumDistrib ι α β
  let T := Matrix.fromBlocks A 0 0 D
  let B := T.submatrix e e
  change B.PosSemidef ∧ FlatRaw B ∧ (B*B).trace = (A*A).trace + (D*D).trace ∧
    B.rank = A.rank + D.rank
  refine ⟨(blocks_psd hA hD).submatrix e, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [B]
    rw [quadratic_submatrix_equiv e, quadratic_fromBlocks]
    have hleft : (productVector u v ∘ e.symm) ∘ Sum.inl = productVector u (v ∘ Sum.inl) := by
      funext x
      rcases x with ⟨i,j⟩
      rfl
    have hright : (productVector u v ∘ e.symm) ∘ Sum.inr = productVector u (v ∘ Sum.inr) := by
      funext x
      rcases x with ⟨i,j⟩
      rfl
    rw [hleft, hright, hAf, hDf, ← mul_add, ← dotProduct_split]
  · dsimp only [B,T]
    rw [Matrix.submatrix_mul_equiv _ _ e e e, trace_submatrix_equiv e,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    exact trace_fromBlocks _ _
  · dsimp only [B, T]
    rw [Matrix.rank_submatrix, rank_block_diag]

/-- Relabel the right-factor coordinates of a product matrix. -/
def reindexState {ι α β : Type*} (e : α ≃ β) (B : State ι β) : State ι α :=
  let e' := (Equiv.refl ι).prodCongr e
  B.submatrix e' e'

/-- Relabeling preserves the raw product condition, squared trace and rank. -/
theorem reindex_attainment {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : α ≃ β) (B : State ι β) :
    let A := reindexState e B
    B.PosSemidef → FlatRaw B →
    A.PosSemidef ∧ FlatRaw A ∧ (A*A).trace = (B*B).trace ∧ A.rank = B.rank := by
  dsimp only
  intro hP hF
  let e' := (Equiv.refl ι).prodCongr e
  let A := B.submatrix e' e'
  change A.PosSemidef ∧ FlatRaw A ∧ (A*A).trace = (B*B).trace ∧ A.rank = B.rank
  refine ⟨hP.submatrix e', ?_, ?_, Matrix.rank_submatrix B e' e'⟩
  · intro u v
    dsimp only [A]
    rw [quadratic_submatrix_equiv e']
    have h : productVector u v ∘ e'.symm = productVector u (v ∘ e.symm) := rfl
    rw [h,hF,comp_equiv_dotProduct_comp_equiv]
  · dsimp only [A]
    rw [Matrix.submatrix_mul_equiv _ _ e' e' e', trace_submatrix_equiv e']


end D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment
