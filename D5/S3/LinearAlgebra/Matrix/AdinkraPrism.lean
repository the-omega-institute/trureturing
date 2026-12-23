/- GID: D5/S3/LinearAlgebra/Matrix/AdinkraPrism
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/AdinkraPrism
   mirror-E: none(waiver:noncomputational)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Degree.Domain, mathlib/module/Mathlib.Algebra.Polynomial.Eval.Defs]
   utility: none
   digest: Prism block elimination computes the determinant and characteristic-two specialization ranks. -/

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The prism deformation of a signed adjacency matrix and its specializations. -/

namespace AdinkraPrism

open Matrix Polynomial

section Blocks

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

/-- The matching has weight `x` and the two layers have opposite signs. -/
def prismBlocks (A : Matrix ι ι R) (q x : R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks ((x + q) • (1 : Matrix ι ι R) - A) ((-x) • (1 : Matrix ι ι R))
    ((-x) • (1 : Matrix ι ι R)) ((x + q) • (1 : Matrix ι ι R) + A)

private theorem map_smul_one (f : R →+* S) (x : R) :
    f.mapMatrix (x • (1 : Matrix ι ι R)) = f x • (1 : Matrix ι ι S) := by
  ext i j
  by_cases h : i = j <;> simp [h, smul_eq_mul]

private theorem map_prismBlocks (f : R →+* S) (A : Matrix ι ι R) (q x : R) :
    f.mapMatrix (prismBlocks A q x) = prismBlocks (f.mapMatrix A) (f q) (f x) := by
  change (fromBlocks _ _ _ _).map f = _
  rw [fromBlocks_map]
  change fromBlocks (f.mapMatrix (_ - _)) (f.mapMatrix _) (f.mapMatrix _)
    (f.mapMatrix (_ + _)) = _
  simp only [map_add, map_sub, map_smul_one, prismBlocks, map_neg]

private theorem diag_mul_diag (x y : R) :
    (x • (1 : Matrix ι ι R)) * (y • (1 : Matrix ι ι R)) = (x * y) • (1 : Matrix ι ι R) := by
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]

private theorem det_signedSwap :
    (fromBlocks (0 : Matrix ι ι R) (-1) (1 : Matrix ι ι R) 0).det = 1 := by
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks (1 : Matrix ι ι R) (-1) 0 1
  let V : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks (1 : Matrix ι ι R) 0 1 1
  have h : U * V * U = fromBlocks (0 : Matrix ι ι R) (-1) 1 0 := by
    simp [U, V, fromBlocks_multiply]
  rw [← h, det_mul, det_mul]
  simp [U, V, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]

private theorem complementary_mul (A : Matrix ι ι R) (q u : R)
    (hA : A * A = q • (1 : Matrix ι ι R)) :
    (u • (1 : Matrix ι ι R) - A) * (u • (1 : Matrix ι ι R) + A) =
      (u * u - q) • (1 : Matrix ι ι R) := by
  rw [sub_mul, mul_add, mul_add, hA, diag_mul_diag, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  rw [sub_smul]
  abel

/-- Eliminate blocks using the scalar matching block, then cancel its determinant. -/
private theorem det_prismBlocks {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix ι ι R) (q x : R) (hA : A * A = q • (1 : Matrix ι ι R)) (hx : x ≠ 0) :
    (prismBlocks A q x).det = ((x + q) * (x + q) - q - x * x) ^ Fintype.card ι := by
  let P : Matrix ι ι R := (x + q) • (1 : Matrix ι ι R) - A
  let Q : Matrix ι ι R := (x + q) • (1 : Matrix ι ι R) + A
  let E : Matrix ι ι R := x • (1 : Matrix ι ι R)
  let T := fromBlocks (1 : Matrix ι ι R) Q 0 E
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks (0 : Matrix ι ι R) (-1) 1 0
  let f := (x + q) * (x + q) - q - x * x
  have hPQ : P * Q = ((x + q) * (x + q) - q) • (1 : Matrix ι ι R) :=
    complementary_mul A q (x + q) hA
  have hmul : prismBlocks A q x * T * J = fromBlocks (f • (1 : Matrix ι ι R)) (-P) 0 E := by
    change fromBlocks P ((-x) • (1 : Matrix ι ι R))
      ((-x) • (1 : Matrix ι ι R)) Q * T * J = _
    simp only [neg_smul]
    change fromBlocks P (-E) (-E) Q * T * J = _
    have hcomm : E * Q = Q * E := by
      simp [E]
    have hEE : E * E = (x * x) • (1 : Matrix ι ι R) := diag_mul_diag x x
    simp [T, J, fromBlocks_multiply, hcomm, hEE, hPQ, f, sub_eq_add_neg, add_smul]
  have hdet := congrArg Matrix.det hmul
  simp only [det_mul, T, J, det_signedSwap, det_fromBlocks_zero₂₁, det_one, one_mul,
    mul_one, E, det_smul] at hdet
  exact mul_right_cancel₀ (pow_ne_zero _ hx) hdet

private def oneMinus (A : Matrix ι ι R) (q : R) : Matrix ι ι R :=
  (1 + q) • (1 : Matrix ι ι R) - A

private def onePlus (A : Matrix ι ι R) (q : R) : Matrix ι ι R :=
  (1 + q) • (1 : Matrix ι ι R) + A

/-- The left matrix in the integral block certificate at matching weight one. -/
def oneLeft (A : Matrix ι ι R) (q : R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 0 (-1) 1 (oneMinus A q)

/-- The right matrix in the integral block certificate at matching weight one. -/
def oneRight (A : Matrix ι ι R) (q : R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 1 (onePlus A q) 0 1

private theorem det_oneLeft (A : Matrix ι ι R) (q : R) : (oneLeft A q).det = 1 := by
  have h : oneLeft A q =
      fromBlocks 1 0 (-oneMinus A q) 1 *
        fromBlocks (0 : Matrix ι ι R) (-1) (1 : Matrix ι ι R) 0 := by
    simp [oneLeft, fromBlocks_multiply]
  rw [h, det_mul, det_signedSwap, det_fromBlocks_zero₁₂, det_one, one_mul, mul_one]

private theorem det_oneRight (A : Matrix ι ι R) (q : R) : (oneRight A q).det = 1 := by
  simp [oneRight, det_fromBlocks_zero₂₁]

private theorem one_certificate (A : Matrix ι ι R) (q : R)
    (hA : A * A = q • (1 : Matrix ι ι R)) :
    oneLeft A q * prismBlocks A q 1 * oneRight A q =
      fromBlocks 1 0 0 ((q * (q + 1)) • (1 : Matrix ι ι R)) := by
  have hPQ := complementary_mul A q (1 + q) hA
  change oneLeft A q * fromBlocks (oneMinus A q) ((-(1 : R)) • (1 : Matrix ι ι R))
    ((-(1 : R)) • (1 : Matrix ι ι R)) (onePlus A q) * oneRight A q = _
  simp only [oneLeft, oneRight, neg_smul, one_smul, fromBlocks_multiply]
  change fromBlocks _ _ _ _ = _
  rw [fromBlocks_inj]
  change oneMinus A q * onePlus A q = _ at hPQ
  have hq : (1 + q) * (1 + q) - q - 1 = q * (q + 1) := by ring
  simp [hPQ, ← hq, sub_eq_add_neg, add_comm, add_smul]

private theorem rank_fromBlocks_diagonal {ι κ k : Type*} [Fintype ι] [Fintype κ] [Field k]
    (A : Matrix ι ι k) (B : Matrix κ κ k) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ k k
  let f := (fromBlocks A 0 0 B).mulVecLin
  let g := A.mulVecLin.prodMap B.mulVecLin
  have he : e.toLinearMap.comp f = g.comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> funext i <;>
      simp [e, f, g, fromBlocks_mulVec, Function.comp_def] <;> rfl
  have h := (Submodule.equivMapOfInjective e.toLinearMap e.injective f.range).finrank_eq
  rw [← LinearMap.range_comp, he,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)] at h
  change Module.finrank k f.range = Module.finrank k (A.mulVecLin.prodMap B.mulVecLin).range at h
  rw [LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod] at h
  exact h

end Blocks

section Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The prism Laplacian over `ℤ[X]` with the new matching distinguished. -/
noncomputable def prism (A : Matrix ι ι ℤ) (q : ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) (Polynomial ℤ) :=
  prismBlocks ((C : ℤ →+* Polynomial ℤ).mapMatrix A) (C q) X

theorem det_prism (A : Matrix ι ι ℤ) (q : ℤ)
    (hA : A * A = q • (1 : Matrix ι ι ℤ)) :
    (prism A q).det = (C (2 * q) * X + C (q * (q - 1))) ^ Fintype.card ι := by
  have hCp : (C : ℤ →+* Polynomial ℤ).mapMatrix A *
      (C : ℤ →+* Polynomial ℤ).mapMatrix A = C q • (1 : Matrix ι ι (Polynomial ℤ)) := by
    rw [← map_mul, hA, map_smul_one]
  rw [prism, det_prismBlocks _ _ _ hCp X_ne_zero]
  congr 1
  simp only [map_sub, map_mul, map_ofNat, map_one]
  ring

/-- Coefficient reduction modulo two followed by evaluation at `t`. -/
def modTwo (t : ZMod 2) : Polynomial ℤ →+* ZMod 2 :=
  eval₂RingHom (Int.castRingHom (ZMod 2)) t

private theorem modTwo_prism (A : Matrix ι ι ℤ) (q : ℤ) (t : ZMod 2) :
    (modTwo t).mapMatrix (prism A q) =
      prismBlocks ((Int.castRingHom (ZMod 2)).mapMatrix A) (q : ZMod 2) t := by
  rw [prism, map_prismBlocks]
  have hC (z : ℤ) : modTwo t (C z) = (z : ZMod 2) := eval₂_C _ _
  have hX : modTwo t (X : Polynomial ℤ) = t := eval₂_X _ _
  rw [hC, hX]
  congr 1
  ext i j
  exact hC (A i j)

/-- Reducing modulo two at zero deletes the matching of a prism of even base degree. -/
private theorem modTwo_zero_prism (A : Matrix ι ι ℤ) (q : ℤ) (hq : (q : ZMod 2) = 0) :
    (modTwo 0).mapMatrix (prism A q) =
      fromBlocks ((Int.castRingHom (ZMod 2)).mapMatrix A) 0 0
        ((Int.castRingHom (ZMod 2)).mapMatrix A) := by
  rw [modTwo_prism, hq]
  simp [prismBlocks, ZModModule.neg_eq_self]

private theorem rank_modTwo_zero_prism (A : Matrix ι ι ℤ) (q : ℤ) (hq : (q : ZMod 2) = 0) :
    ((modTwo 0).mapMatrix (prism A q)).rank =
      2 * ((Int.castRingHom (ZMod 2)).mapMatrix A).rank := by
  rw [modTwo_zero_prism A q hq, rank_fromBlocks_diagonal, two_mul]

/-- At one, the block certificate gives rank equal to the size of one layer. -/
private theorem rank_modTwo_one_prism (A : Matrix ι ι ℤ) (q : ℤ) (hq : (q : ZMod 2) = 0)
    (hA : A * A = q • (1 : Matrix ι ι ℤ)) :
    ((modTwo 1).mapMatrix (prism A q)).rank = Fintype.card ι := by
  rw [modTwo_prism]
  let B : Matrix ι ι (ZMod 2) := (Int.castRingHom (ZMod 2)).mapMatrix A
  have hB : B * B = (q : ZMod 2) • (1 : Matrix ι ι (ZMod 2)) := by
    dsimp only [B]
    rw [← map_mul, hA, map_smul_one]
    rfl
  have h := congrArg Matrix.rank (one_certificate B (q : ZMod 2) hB)
  rw [rank_mul_eq_left_of_isUnit_det _ _ (by rw [det_oneRight]; exact isUnit_one),
    rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_oneLeft]; exact isUnit_one)] at h
  change (prismBlocks B (q : ZMod 2) 1).rank = Fintype.card ι
  rw [hq, zero_mul, zero_smul] at h
  rw [rank_fromBlocks_diagonal, rank_one, rank_zero, add_zero] at h
  simpa only [hq] using h

end Polynomial

section Example

/-- The signed cross-layer block of the base `K₄,₄`, with labels in binary order. -/
def hadamard : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1;
     1, -1, 1, -1;
     1, -1, -1, 1;
     1, 1, -1, -1]

private theorem hadamard_orthogonal :
    hadamard * hadamardᵀ = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    hadamardᵀ * hadamard = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, smul_eq_mul]

private abbrev BaseIndex := Fin 4 ⊕ Fin 4

private def baseOnSum : Matrix BaseIndex BaseIndex ℤ :=
  fromBlocks 0 hadamard hadamardᵀ 0

/-- The signed base adjacency, with the four left vertices first. -/
def baseA : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv baseOnSum

private theorem baseA_sq : baseA * baseA = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have h : baseOnSum * baseOnSum = (4 : ℤ) • (1 : Matrix BaseIndex BaseIndex ℤ) := by
    rw [← fromBlocks_one, fromBlocks_smul]
    simp [baseOnSum, fromBlocks_multiply, hadamard_orthogonal.1, hadamard_orthogonal.2]
  let e := Matrix.reindexRingEquiv ℤ (finSumFinEquiv (m := 4) (n := 4))
  change e baseOnSum * e baseOnSum = _
  rw [← map_mul, h]
  change Matrix.reindex finSumFinEquiv finSumFinEquiv ((4 : ℤ) • 1) = _
  rw [Matrix.reindex_apply]
  simp

/-- The explicit 16 by 16 matrix with the prism matching distinguished. -/
noncomputable def exampleMatrix : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) (Polynomial ℤ) :=
  prism baseA 4

theorem example_det : exampleMatrix.det = (C (8 : ℤ) * X + C (12 : ℤ)) ^ 8 := by
  simpa [exampleMatrix] using det_prism baseA 4 baseA_sq

theorem example_rank_one : ((modTwo 1).mapMatrix exampleMatrix).rank = 8 := by
  simpa [exampleMatrix] using rank_modTwo_one_prism baseA 4 (by decide) baseA_sq

private theorem rank_submatrix_of_rightInverse {ι κ k : Type*}
    [Fintype ι] [Fintype κ] [Field k]
    (M : Matrix κ κ k) (p : ι → κ) (s : κ → ι) (hs : Function.RightInverse s p) :
    (M.submatrix p p).rank = M.rank := by
  apply le_antisymm (rank_submatrix_le M p p)
  have h : (M.submatrix p p).submatrix s s = M := by
    ext i j
    simp only [Matrix.submatrix_apply, hs i, hs j]
  simpa only [h] using rank_submatrix_le (M.submatrix p p) s s

private def side : BaseIndex → Bool := Sum.elim (fun _ => false) (fun _ => true)

private def representative : Bool → BaseIndex
  | false => Sum.inl 0
  | true => Sum.inr 0

private def sideSwap : Matrix Bool Bool (ZMod 2) :=
  fun i j => if i = j then 0 else 1

private theorem baseOnSum_modTwo :
    (Int.castRingHom (ZMod 2)).mapMatrix baseOnSum = sideSwap.submatrix side side := by
  ext (i | i) (j | j)
  · rfl
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide
  · rfl

private theorem baseA_rank_modTwo : ((Int.castRingHom (ZMod 2)).mapMatrix baseA).rank = 2 := by
  let e := (finSumFinEquiv (m := 4) (n := 4)).symm
  change (((Int.castRingHom (ZMod 2)).mapMatrix baseOnSum).submatrix e e).rank = 2
  rw [rank_submatrix, baseOnSum_modTwo]
  have hs : Function.RightInverse representative side := by
    intro b
    cases b <;> rfl
  rw [rank_submatrix_of_rightInverse _ _ _ hs]
  have h : sideSwap * sideSwap = 1 := by
    ext i j
    cases i <;> cases j <;> decide
  have hrank := rank_mul_eq_left_of_det_ne_zero sideSwap sideSwap
    (det_ne_zero_of_left_inverse h)
  rw [h, rank_one] at hrank
  simpa using hrank.symm

theorem example_rank_zero : ((modTwo 0).mapMatrix exampleMatrix).rank = 4 := by
  rw [exampleMatrix, rank_modTwo_zero_prism _ _ (by decide), baseA_rank_modTwo]

end Example

end AdinkraPrism
