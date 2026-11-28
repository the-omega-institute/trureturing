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

For a kernel on an arbitrary type, the left null space of the sampled Gram matrix consists
exactly of the linear relations among the sampled rows, viewed as functions on the entire type.
Consequently the rank of the Gram matrix equals the dimension of their span, including
singular and empty samples.

For a rank-deficient sample, positivity is checked on one-point extensions by points
outside the sample. A full-rank sample already has trivial left and right kernels.
The positivity field may have nontrivial star.
The universal right-null-vector law holds exactly when the sampled matrix and its
transpose have the same kernel.
-/

compile_only_with_mathlib

public section

open Matrix TensorProduct
open scoped BigOperators

namespace OmegaMath.KernelRowRank

variable {X F E : Type*} [Field F] [Field E] [PartialOrder E] [StarRing E]
  [StarOrderedRing E]

/-- The left null vectors of the sampled Gram matrix are exactly the relations among the
sampled rows as functions on the full point set. -/
theorem vecMul_eq_zero_iff {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) (a : Fin n → F) :
    a ᵥ* (Matrix.of fun i j => K (p i) (p j)) = 0 ↔
      ∑ i, a i • K (p i) = 0 := by
  constructor
  · intro ha
    let G : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => K (p i) (p j)
    by_cases hfull : G.rank = n
    · have hsurj : Function.Surjective G.vecMulLinear :=
        G.vecMul_surjective_iff_rank_eq_card.mpr (by simpa only [Fintype.card_fin] using hfull)
      have hinj : Function.Injective G.vecMulLinear :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
      have haz : a = 0 := hinj (ha.trans (map_zero G.vecMulLinear).symm)
      simp [haz]
    have hrank : G.rank < n := lt_of_le_of_ne
      (by simpa only [Fintype.card_fin] using G.rank_le_height) hfull
    funext x
    by_cases hx : x ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hx
      simpa [G, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using congrFun ha i
    let q : Fin (n + 1) → X := Fin.cons x p
    let b : Fin (n + 1) → E := Fin.cons 0 (fun i => e (a i))
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
      Matrix.of fun i j => e (K (q i) (q j))
    have hA : A.PosSemidef := hpsd x hx hrank
    have htail (i : Fin n) : (b ᵥ* A) i.succ = 0 := by
      have hi := congrFun ha i
      simpa [A, q, b, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, map_sum] using congrArg e hi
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
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun ha (p i)

/-- Right null vectors are the global row relations for every coefficient vector exactly
when the sampled Gram matrix and its transpose have the same kernel. -/
theorem mulVec_zero_iff_row_relation_iff_ker_eq {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) :
    (∀ a : Fin n → F, (Matrix.of fun i j => K (p i) (p j)).mulVecLin a = 0 ↔
      ∑ i, a i • K (p i) = 0) ↔
    LinearMap.ker (Matrix.of fun i j => K (p i) (p j)).mulVecLin =
      LinearMap.ker (Matrix.of fun i j => K (p i) (p j))ᵀ.mulVecLin := by
  rw [Submodule.ext_iff]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  exact forall_congr' fun a => iff_congr Iff.rfl (vecMul_eq_zero_iff e p hpsd a).symm

/-- The rank of a finite Gram matrix equals the dimension of the span of the corresponding
global kernel rows over the coefficient field. -/
theorem rank_eq_finrank_span {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) :
    (Matrix.of fun i j => K (p i) (p j)).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i))) := by
  let G : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => K (p i) (p j)
  let L := Fintype.linearCombination F (fun i => K (p i))
  have hker : LinearMap.ker Gᵀ.mulVecLin = LinearMap.ker L := by
    ext a
    simpa [G, L, Fintype.linearCombination_apply, Matrix.mulVec_transpose] using
      vecMul_eq_zero_iff e p hpsd a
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
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) :
    (Matrix.of fun i j => e (K (p i) (p j))).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i))) := by
  change ((Matrix.of fun i j => K (p i) (p j)).map e).rank = _
  rw [rank_map, rank_eq_finrank_span e p hpsd]

/-- A finite family of global kernel rows is independent exactly when its Gram matrix has full
rank in the positivity field. -/
theorem linearIndependent_iff_rank_map_eq {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) :
    LinearIndependent F (fun i => K (p i)) ↔
      (Matrix.of fun i j => e (K (p i) (p j))).rank = n := by
  rw [rank_map_eq_finrank_span e p hpsd, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

/-- A finite family of global kernel rows is independent exactly when its Gram matrix has full
rank. -/
theorem linearIndependent_iff_rank_eq {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef) :
    LinearIndependent F (fun i => K (p i)) ↔
      (Matrix.of fun i j => K (p i) (p j)).rank = n := by
  rw [rank_eq_finrank_span e p hpsd, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

end OmegaMath.KernelRowRank
