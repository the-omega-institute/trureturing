module

import OmegaBuild.Commands
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Omega original.

# Global row span of a positive semidefinite kernel

For a kernel on an arbitrary type, the null space of a finite Gram matrix consists exactly
of the linear relations among the sampled rows, viewed as functions on the entire type.
Consequently the rank of the Gram matrix equals the dimension of their span, including
singular and empty samples.

The positivity hypothesis may be checked after embedding the coefficient field into a
star-ordered field with trivial star (for example, rational coefficients and real positivity).
-/

compile_only_with_mathlib

public section

open Matrix
open scoped BigOperators

namespace OmegaMath.KernelRowRank

variable {X F E : Type*} [Field F] [Field E] [PartialOrder E] [StarRing E]
  [StarOrderedRing E] [TrivialStar E]

/-- For a kernel whose finite Gram matrices are positive semidefinite after applying a field
homomorphism, the Gram null vectors are exactly the relations among the global kernel rows. -/
theorem mulVec_eq_zero_iff {K : X → X → F} (e : F →+* E)
    (hpsd : ∀ m : ℕ, ∀ q : Fin m → X,
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef)
    {n : ℕ} (p : Fin n → X) (a : Fin n → F) :
    (Matrix.of fun i j => K (p i) (p j)) *ᵥ a = 0 ↔
      ∑ i, a i • K (p i) = 0 := by
  have hsym (x y : X) : K x y = K y x := by
    let q : Fin 2 → X := Fin.cons x (Fin.cons y Fin.elim0)
    apply e.injective
    have h := (hpsd 2 q).isHermitian.apply 1 0
    simpa [q, star_trivial] using h
  constructor
  · intro ha
    funext x
    let q : Fin (n + 1) → X := Fin.cons x p
    let b : Fin (n + 1) → E := Fin.cons 0 (fun i => e (a i))
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
      Matrix.of fun i j => e (K (q i) (q j))
    have htail (i : Fin n) : (A *ᵥ b) i.succ = 0 := by
      have hi := congrFun ha i
      simpa [A, q, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, map_sum] using
        congrArg e hi
    have hquad : star b ⬝ᵥ (A *ᵥ b) = 0 := by
      simp [dotProduct, Fin.sum_univ_succ, b, htail, star_trivial]
    have hb : A *ᵥ b = 0 := (hpsd (n + 1) q).dotProduct_mulVec_zero_iff.mp hquad
    have h := congrFun hb 0
    apply e.injective
    simpa [A, q, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hsym x, mul_comm, map_sum] using h
  · intro ha
    funext i
    have h := congrFun ha (p i)
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hsym (p i), mul_comm] using h

/-- The rank of a finite Gram matrix equals the dimension of the span of the corresponding
global kernel rows over the coefficient field. -/
theorem rank_eq_finrank_span {K : X → X → F} (e : F →+* E)
    (hpsd : ∀ m : ℕ, ∀ q : Fin m → X,
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef)
    {n : ℕ} (p : Fin n → X) :
    (Matrix.of fun i j => K (p i) (p j)).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i))) := by
  let G : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => K (p i) (p j)
  let L := Fintype.linearCombination F (fun i => K (p i))
  have hker : LinearMap.ker G.mulVecLin = LinearMap.ker L := by
    ext a
    simpa [G, L, Fintype.linearCombination_apply] using mulVec_eq_zero_iff e hpsd p a
  have hG := G.mulVecLin.finrank_range_add_finrank_ker
  have hL := L.finrank_range_add_finrank_ker
  rw [hker] at hG
  rw [← Fintype.range_linearCombination]
  exact Nat.add_right_cancel (hG.trans hL.symm)

/-- A finite family of global kernel rows is independent exactly when its Gram matrix has full
rank. -/
theorem linearIndependent_iff_rank_eq {K : X → X → F} (e : F →+* E)
    (hpsd : ∀ m : ℕ, ∀ q : Fin m → X,
      (Matrix.of fun i j => e (K (q i) (q j))).PosSemidef)
    {n : ℕ} (p : Fin n → X) :
    LinearIndependent F (fun i => K (p i)) ↔
      (Matrix.of fun i j => K (p i) (p j)).rank = n := by
  rw [rank_eq_finrank_span e hpsd p, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

end OmegaMath.KernelRowRank
