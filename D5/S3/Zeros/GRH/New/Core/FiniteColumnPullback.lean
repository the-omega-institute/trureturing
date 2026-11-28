/- GID: D5/S3/Zeros/GRH/New/Core/FiniteColumnPullback
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Core/FiniteColumnPullback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact image and determinant of a finite column lattice pullback. -/

import D5.S3.Zeros.GRH.New.Core.CappedMinorWitness
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import OmegaBuild.Commands

/-! A full minor and a block shear compute the pullback of an integral column lattice. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Zeros.GRH.New.Core

open Matrix

/-- A generating full minor of the concatenated columns controls the determinant of a
matrix whose image is exactly the preimage of the column lattice of `Q` under `F`. -/
theorem exists_finite_column_pullback
    {O n k : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (F : Matrix n k O) (Q : Matrix n n O) (hQ : Q.det ≠ 0) :
    ∃ (s : n ↪ k ⊕ n) (W : Matrix n (k ⊕ n) O) (P : Matrix k k O),
      let H := (Matrix.fromCols F Q).submatrix id s
      H.det ≠ 0 ∧ Matrix.fromCols F Q = H * W ∧
        Set.range P.mulVec = {x | ∃ y, F.mulVec x = Q.mulVec y} ∧
        ∃ u : Oˣ, Q.det = (u : O) * (P.det * H.det) := by
  classical
  let Z := Matrix.fromCols F Q
  have hZ : ∃ s : n ↪ k ⊕ n, (Z.submatrix id s).det ≠ 0 :=
    ⟨⟨Sum.inr, Sum.inr_injective⟩, hQ⟩
  obtain ⟨s, W, hH, hZW⟩ := exists_maximal_minor_factorization Z hZ
  let H := Z.submatrix id s
  change H.det ≠ 0 at hH
  change Z = H * W at hZW

  -- Put the selected columns last and keep the original row coordinates.
  let selected := s.toEquivRange
  have hcard : Fintype.card {j : k ⊕ n // j ∉ Set.range s} = Fintype.card k := by
    rw [Fintype.card_subtype_compl, Fintype.card_sum, ← Fintype.card_congr selected]
    omega
  let remaining : k ≃ {j : k ⊕ n // j ∉ Set.range s} :=
    Fintype.equivOfCardEq hcard.symm
  let σ : Equiv.Perm (k ⊕ n) :=
    ((Equiv.sumComm k n).trans (Equiv.sumCongr selected remaining)).trans
      (Equiv.sumCompl (fun j => j ∈ Set.range s))
  have hσ (j : n) : σ (Sum.inr j) = s j := rfl
  let C : Matrix n k O := W.submatrix id (σ ∘ Sum.inl)
  have hC : Z.submatrix id (σ ∘ Sum.inl) = H * C := by
    calc
      _ = (H * W).submatrix id (σ ∘ Sum.inl) :=
        congrArg (fun M : Matrix n (k ⊕ n) O => M.submatrix id (σ ∘ Sum.inl)) hZW
      _ = _ := rfl
  let L := Matrix.fromBlocks (1 : Matrix k k O) 0 F Q
  let A : Matrix k k O := L.submatrix Sum.inl (σ ∘ Sum.inl)
  let B : Matrix k n O := L.submatrix Sum.inl (σ ∘ Sum.inr)
  have hblocks : L.submatrix id σ = Matrix.fromBlocks A B (H * C) H := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · exact congrFun (congrFun hC i) j
    · change Z i (σ (Sum.inr j)) = H i j
      rw [hσ]
      rfl
  let E := Matrix.fromBlocks (1 : Matrix k k O) 0 (-C) (1 : Matrix n n O)
  let EInv := Matrix.fromBlocks (1 : Matrix k k O) 0 C (1 : Matrix n n O)
  let P := A + B * (-C)
  have hElim : L.submatrix id σ * E = Matrix.fromBlocks P B (0 : Matrix n k O) H := by
    simp [hblocks, E, Matrix.fromBlocks_multiply, P, Matrix.mul_neg]
  have hInverse : E * EInv = 1 := by
    simp [E, EInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

  refine ⟨s, W, P, hH, hZW, ?_, ?_⟩
  · have htransform (v : k ⊕ n → O) :
        Matrix.fromBlocks P B 0 H *ᵥ v = L *ᵥ ((E *ᵥ v) ∘ σ.symm) := by
      simp only [← hElim, ← Matrix.mulVec_mulVec, Matrix.submatrix_mulVec_equiv,
        Function.comp_id]
    have hL (w : k ⊕ n → O) :
        L *ᵥ w = Sum.elim (w ∘ Sum.inl) (F *ᵥ (w ∘ Sum.inl) + Q *ᵥ (w ∘ Sum.inr)) := by
      simp [L, Matrix.fromBlocks_mulVec]
    have hT (v : k ⊕ n → O) :
        Matrix.fromBlocks P B 0 H *ᵥ v =
          Sum.elim (P *ᵥ (v ∘ Sum.inl) + B *ᵥ (v ∘ Sum.inr)) (H *ᵥ (v ∘ Sum.inr)) := by
      simp [Matrix.fromBlocks_mulVec]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      let v : k ⊕ n → O := Sum.elim a 0
      let w := (E *ᵥ v) ∘ σ.symm
      have hv : Sum.elim (P *ᵥ a) (0 : n → O) =
          Sum.elim (w ∘ Sum.inl) (F *ᵥ (w ∘ Sum.inl) + Q *ᵥ (w ∘ Sum.inr)) := by
        simpa [hT, hL, v, Sum.elim_comp_inl, Sum.elim_comp_inr] using htransform v
      have hx : P *ᵥ a = w ∘ Sum.inl := funext fun i => congrFun hv (Sum.inl i)
      have hzero : F *ᵥ (w ∘ Sum.inl) + Q *ᵥ (w ∘ Sum.inr) = 0 :=
        funext fun i => congrFun hv.symm (Sum.inr i)
      refine ⟨-(w ∘ Sum.inr), ?_⟩
      apply eq_of_sub_eq_zero
      simpa [Matrix.mulVec_neg, sub_eq_add_neg, hx] using hzero
    · rintro ⟨y, hy⟩
      let w : k ⊕ n → O := Sum.elim x (-y)
      let v := EInv *ᵥ (w ∘ σ)
      have hw : (E *ᵥ v) ∘ σ.symm = w := by
        have hv : E *ᵥ v = w ∘ σ := by
          simp [v, Matrix.mulVec_mulVec, hInverse]
        funext i
        simp [hv]
      have hv : Sum.elim (P *ᵥ (v ∘ Sum.inl) + B *ᵥ (v ∘ Sum.inr)) (H *ᵥ (v ∘ Sum.inr)) =
          Sum.elim x (0 : n → O) := by
        rw [← hT, htransform, hw, hL]
        simp [w, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, hy]
      have hlast : H *ᵥ (v ∘ Sum.inr) = H *ᵥ 0 := by
        rw [Matrix.mulVec_zero]
        exact funext fun i => congrFun hv (Sum.inr i)
      have hz : v ∘ Sum.inr = 0 := Matrix.mulVec_injective_of_det_ne_zero hH hlast
      refine ⟨v ∘ Sum.inl, ?_⟩
      have hx : P *ᵥ (v ∘ Sum.inl) + B *ᵥ (v ∘ Sum.inr) = x :=
        funext fun i => congrFun hv (Sum.inl i)
      simpa [hz] using hx
  · let u : Oˣ := Units.map (Int.castRingHom O).toMonoidHom (Equiv.Perm.sign σ)
    have hE : E.det = 1 := by
      simp [E, Matrix.det_fromBlocks_zero₁₂]
    have hdet : P.det * H.det = (u : O) * Q.det := by
      rw [← Matrix.det_fromBlocks_zero₂₁ P B H, ← hElim, Matrix.det_mul, hE, mul_one,
        Matrix.det_permute']
      simp [L, Matrix.det_fromBlocks_zero₁₂, u]
    refine ⟨u⁻¹, ?_⟩
    rw [hdet, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end D5.S3.Zeros.GRH.New.Core
