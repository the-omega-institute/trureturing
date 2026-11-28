/- GID: D5/S3/Geometry/PositiveKernels/KernelRowRank
   generality: G
   mirror-B: D5/B/S3/Geometry/PositiveKernels/KernelRowRank
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Identify sampled Gram ranks with the dimension of the complete kernel-row span. -/

module

import OmegaBuild.Commands
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic

/-! Omega original.

# Global row span of a positive semidefinite kernel

For a kernel on an arbitrary type, the null space of a finite Gram matrix consists exactly
of the linear relations among the sampled rows, viewed as functions on the entire type.
Consequently the rank of the Gram matrix equals the dimension of their span, including
singular and empty samples.

Only one-point extensions of the given sample need to be positive semidefinite. Positivity
may be checked in a star-ordered extension field. The rank statements allow nontrivial star.
The right-null-vector version assumes trivial star to identify rows and columns.
-/

compile_only_with_mathlib

public section

open Matrix TensorProduct
open scoped BigOperators

namespace OmegaMath.KernelRowRank

variable {X F E : Type*} [Field F] [Field E] [PartialOrder E] [StarRing E]
  [StarOrderedRing E]

private theorem transpose_mulVec_eq_zero_iff {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x : X, let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) (a : Fin n → F) :
    (Matrix.of fun i j => K (p i) (p j))ᵀ *ᵥ a = 0 ↔
      ∑ i, a i • K (p i) = 0 := by
  constructor
  · intro ha
    funext x
    let q : Fin (n + 1) → X := Fin.cons x p
    let b : Fin (n + 1) → E := Fin.cons 0 (fun i => e (a i))
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
      Matrix.of fun i j => e (K (q i) (q j))
    have hA : A.PosSemidef := hpsd x
    have htail (i : Fin n) : (b ᵥ* A) i.succ = 0 := by
      have hi := congrFun ha i
      simpa [A, q, b, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        map_sum, mul_comm] using congrArg e hi
    have hstar : A *ᵥ star b = star (b ᵥ* A) := by
      rw [Matrix.star_vecMul, hA.isHermitian.eq]
    have hquad : star (star b) ⬝ᵥ (A *ᵥ star b) = 0 := by
      simp [hstar, dotProduct, Fin.sum_univ_succ, b, htail]
    have hb : A *ᵥ star b = 0 := hA.dotProduct_mulVec_zero_iff.mp hquad
    have hz : b ᵥ* A = 0 := by
      rw [hstar] at hb
      simpa using congrArg star hb
    apply e.injective
    simpa [A, q, b, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_sum] using congrFun hz 0
  · intro ha
    funext i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using congrFun ha (p i)

/-- If the Gram matrix stays positive semidefinite on adjoining any one point to this sample,
its null vectors are exactly the relations among the global kernel rows. -/
theorem mulVec_eq_zero_iff [TrivialStar E] {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x : X, let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) (a : Fin n → F) :
    (Matrix.of fun i j => K (p i) (p j)) *ᵥ a = 0 ↔
      ∑ i, a i • K (p i) = 0 := by
  have symmetric : (Matrix.of fun i j => K (p i) (p j)).IsSymm := by
    ext i j
    apply e.injective
    have h := (hpsd (p i)).isHermitian.apply j.succ i.succ
    simpa [star_trivial] using h.symm
  rw [← symmetric.eq]
  exact transpose_mulVec_eq_zero_iff e p hpsd a

/-- The rank of a finite Gram matrix equals the dimension of the span of the corresponding
global kernel rows over the coefficient field. -/
theorem rank_eq_finrank_span {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x : X, let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) :
    (Matrix.of fun i j => K (p i) (p j)).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i))) := by
  let G : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => K (p i) (p j)
  let L := Fintype.linearCombination F (fun i => K (p i))
  have hker : LinearMap.ker Gᵀ.mulVecLin = LinearMap.ker L := by
    ext a
    simpa [G, L, Fintype.linearCombination_apply, Matrix.mulVec_transpose] using
      transpose_mulVec_eq_zero_iff e p hpsd a
  have hG := Gᵀ.mulVecLin.finrank_range_add_finrank_ker
  have hL := L.finrank_range_add_finrank_ker
  rw [hker] at hG
  rw [← Fintype.range_linearCombination, ← G.rank_transpose]
  exact Nat.add_right_cancel (hG.trans hL.symm)

-- Scalar extension of a finite matrix preserves the dimension of its column space.
omit [PartialOrder E] [StarRing E] [StarOrderedRing E] in
private theorem rank_map {ι : Type*} [Fintype ι] (e : F →+* E)
    (G : Matrix ι ι F) : (G.map e).rank = G.rank := by
  classical
  let : Algebra F E := e.toAlgebra
  let W := Submodule.span F (Set.range G.col)
  let l := TensorProduct.piScalarRight F E E ι
  have heq : (W.baseChange E).map l.toLinearMap =
      Submodule.span E (Set.range (G.map e).col) := by
    dsimp only [W]
    rw [Submodule.baseChange_span, Submodule.map_span, Set.image_image, ← Set.range_comp]
    congr 2
    funext i j
    simp [l, TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, Matrix.col]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, ← heq]
  rw [LinearEquiv.finrank_map_eq, ← (Submodule.toBaseChange.toLinearEquiv E W).finrank_eq,
    Module.finrank_baseChange]

/-- The Gram rank computed after embedding the coefficients into the positivity field equals
the dimension of the original global row span. This includes singular samples. -/
theorem rank_map_eq_finrank_span {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x : X, let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) :
    (Matrix.of fun i j => e (K (p i) (p j))).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i))) := by
  change ((Matrix.of fun i j => K (p i) (p j)).map e).rank = _
  rw [rank_map, rank_eq_finrank_span e p hpsd]

/-- A finite family of global kernel rows is independent exactly when its Gram matrix has full
rank in the positivity field. -/
theorem linearIndependent_iff_rank_map_eq {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x : X, let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) :
    LinearIndependent F (fun i => K (p i)) ↔
      (Matrix.of fun i j => e (K (p i) (p j))).rank = n := by
  rw [rank_map_eq_finrank_span e p hpsd, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

/-- A finite family of global kernel rows is independent exactly when its Gram matrix has full
rank. -/
theorem linearIndependent_iff_rank_eq {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x : X, let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) :
    LinearIndependent F (fun i => K (p i)) ↔
      (Matrix.of fun i j => K (p i) (p j)).rank = n := by
  rw [rank_eq_finrank_span e p hpsd, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

end OmegaMath.KernelRowRank
