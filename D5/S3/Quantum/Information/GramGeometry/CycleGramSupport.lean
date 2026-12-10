/- GID: D5/S3/Quantum/Information/GramGeometry/CycleGramSupport
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/CycleGramSupport
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite Gram realization and rank under Schur elimination for cycle proofs. -/

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Finite Gram realization and Schur rank -/

namespace D5.S3.Quantum.Information.GramGeometry.CycleGramSupport

open Matrix
open scoped ComplexOrder MatrixOrder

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

/-- An invertible leading block contributes its full dimension to the rank.
The remaining contribution is the rank of its Schur complement. -/
theorem rank_fromBlocks_schur {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field K]
    (B : Matrix ι ι K) (E : Matrix ι κ K) (F : Matrix κ ι K) (A : Matrix κ κ K)
    (hB : IsUnit B) :
    (fromBlocks B E F A).rank = Fintype.card ι + (A - F * B⁻¹ * E).rank := by
  let : Invertible B := hB.invertible
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) K := fromBlocks 1 0 (F * B⁻¹) 1
  let U : Matrix (ι ⊕ κ) (ι ⊕ κ) K := fromBlocks 1 (B⁻¹ * E) 0 1
  have hL : L.det ≠ 0 := by simp [L]
  have hU : U.det ≠ 0 := by simp [U]
  have h : fromBlocks B E F A = L * fromBlocks B 0 0 (A - F * B⁻¹ * E) * U := by
    simpa only [L, U, invOf_eq_nonsing_inv] using fromBlocks_eq_of_invertible₁₁ B E F A
  rw [h, rank_mul_eq_left_of_det_ne_zero _ _ hU, rank_mul_eq_right_of_det_ne_zero _ _ hL,
    rank_block_diag, rank_of_isUnit _ hB]

private theorem gram_factor {ι κ : Type*} [Fintype κ] [DecidableEq κ] (V : Matrix κ ι ℂ) :
    gram ℂ (fun j => WithLp.toLp 2 (V.col j)) = Vᴴ * V := by
  rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun κ ℂ)]
  congr 2

/-- A finite complex matrix has a Gram realization in dimension `n` exactly when
it is positive semidefinite with rank at most `n`. -/
theorem gram_realization {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} {n : ℕ} :
    (∃ v : ι → EuclideanSpace ℂ (Fin n), gram ℂ v = G) ↔ G.PosSemidef ∧ G.rank ≤ n := by
  classical
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨posSemidef_gram ℂ v, ?_⟩
    let basis := EuclideanSpace.basisFun (Fin n) ℂ
    let V : Matrix (Fin n) ι ℂ := of fun i j => (basis.repr (v j)).ofLp i
    have hV : gram ℂ v = Vᴴ * V := gram_eq_conjTranspose_mul basis v
    rw [hV, rank_conjTranspose_mul_self]
    simpa only [Fintype.card_fin] using rank_le_card_height V
  · rintro ⟨hG, hn⟩
    obtain ⟨A, hA⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := G)).mp hG.nonneg
    change G = Aᴴ * A at hA
    let S := Submodule.span ℂ (Set.range A.col)
    let E := S.comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
    have hE : Module.finrank ℂ E = G.rank := by
      rw [hA, rank_conjTranspose_mul_self, rank_eq_finrank_span_cols]
      exact ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).ofSubmodules E S
        (Submodule.map_comap_eq_of_surjective
          (WithLp.linearEquiv 2 ℂ (ι → ℂ)).surjective S)).finrank_eq
    let v : ι → E := fun j => ⟨WithLp.toLp 2 (A.col j), Submodule.subset_span ⟨j, rfl⟩⟩
    have hv : gram ℂ v = G := (gram_factor A).trans hA.symm
    let b := (stdOrthonormalBasis ℂ E).reindex (finCongr hE)
    let W : Matrix (Fin G.rank) ι ℂ := of fun i j => (b.repr (v j)).ofLp i
    have hW : Wᴴ * W = G := (gram_eq_conjTranspose_mul b v).symm.trans hv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    let U : Matrix (Fin (G.rank + k)) ι ℂ :=
      of fun i j => Fin.addCases (W.col j) (fun _ => 0) i
    refine ⟨fun j => WithLp.toLp 2 (U.col j), (gram_factor U).trans ?_⟩
    refine Eq.trans (show Uᴴ * U = Wᴴ * W from ?_) hW
    ext i j
    simp [Matrix.mul_apply, U, Fin.sum_univ_add]

end D5.S3.Quantum.Information.GramGeometry.CycleGramSupport
