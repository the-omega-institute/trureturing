/- GID: D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The figure-eight graph has property (P) exactly when one cycle has odd order. -/

import D5.S3.Quantum.FockSpace.ForbiddenNeighbourDeterminant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

set_option autoImplicit false

noncomputable section

namespace Raickwade

open Matrix
open scoped Matrix
open D5.S3.Quantum.FockSpace.ForbiddenNeighbourDeterminant (det_sparse_front)

section Determinants

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

section Schur

variable {K ι κ : Type*} [Field K]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A block matrix whose cross entries can be nonzero only at the marked vertex
of its second diagonal block. The two coupling vectors may be chosen independently. -/
private def coupled (B : Matrix ι ι K) (C : Matrix κ κ K) (b c : ι → K) (v : κ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) K :=
  fromBlocks B (vecMulVec b (Pi.single v 1)) (vecMulVec (Pi.single v 1) c) C

/-- The correction can alter only the free diagonal entry at the marked vertex. -/
private def cutCorrection (B : Matrix ι ι K) (b c : ι → K) (v : κ) : Matrix κ κ K :=
  vecMulVec (Pi.single v 1) c * B⁻¹ * vecMulVec b (Pi.single v 1)

omit [Fintype κ] in
private theorem cutCorrection_apply_eq_zero (B : Matrix ι ι K) (b c : ι → K)
    {v i j : κ} (h : i ≠ v ∨ j ≠ v) : cutCorrection B b c v i j = 0 := by
  rw [cutCorrection, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec]
  rcases h with hi | hj
  · simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hi]
  · simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hj]

private theorem det_coupled (B : Matrix ι ι K) (C : Matrix κ κ K) (b c : ι → K) (v : κ)
    (hB : B.det ≠ 0) :
    (coupled B C b c v).det = B.det * (C - cutCorrection B b c v).det := by
  let : Invertible B := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hB)
  simpa only [coupled, cutCorrection, Matrix.invOf_eq_nonsing_inv] using
    Matrix.det_fromBlocks₁₁ B (vecMulVec b (Pi.single v 1)) (vecMulVec (Pi.single v 1) c) C

/-- The central cofactor is the product of the determinants of the two cut blocks. -/
private theorem cut_vertex_adjugate
    (A : Matrix Unit Unit K) (U : Matrix Unit (ι ⊕ κ) K)
    (L : Matrix (ι ⊕ κ) Unit K) (B : Matrix ι ι K) (D : Matrix κ κ K) :
    (fromBlocks A U L (fromBlocks B 0 0 D)).adjugate (Sum.inl ()) (Sum.inl ()) =
      B.det * D.det := by
  rw [Matrix.adjugate_apply]
  have hrow :
      (fromBlocks A U L (fromBlocks B 0 0 D)).updateRow (Sum.inl ())
          (Pi.single (Sum.inl ()) 1) =
        fromBlocks 1 0 L (fromBlocks B 0 0 D) := by
    ext (i | i) (j | j)
    · cases i
      cases j
      simp [Matrix.updateRow_apply]
    · cases i
      simp [Matrix.updateRow_apply]
    · cases j
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply]
  rw [hrow, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₂₁]

/-- A one-vertex border cannot make two singular diagonal cut blocks invertible. -/
private theorem det_cut_vertex_eq_zero_of_singular
    (A : Matrix Unit Unit K) (U : Matrix Unit (ι ⊕ κ) K)
    (L : Matrix (ι ⊕ κ) Unit K) (B : Matrix ι ι K) (D : Matrix κ κ K)
    (hB : B.det = 0) (hD : D.det = 0) :
    (fromBlocks A U L (fromBlocks B 0 0 D)).det = 0 := by
  obtain ⟨x, hx0, hx⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := B)).mpr hB
  obtain ⟨y, hy0, hy⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := D)).mpr hD
  let T := fromBlocks B 0 0 D
  let x' : ι ⊕ κ → K := Sum.elim x 0
  let y' : ι ⊕ κ → K := Sum.elim 0 y
  have hTx : T *ᵥ x' = 0 := by
    unfold T
    rw [Matrix.fromBlocks_mulVec]
    change Sum.elim (B *ᵥ x + (0 : Matrix ι κ K) *ᵥ 0)
      ((0 : Matrix κ ι K) *ᵥ x + D *ᵥ 0) = 0
    funext i
    cases i <;> simp [hx]
  have hTy : T *ᵥ y' = 0 := by
    unfold T
    rw [Matrix.fromBlocks_mulVec]
    change Sum.elim (B *ᵥ 0 + (0 : Matrix ι κ K) *ᵥ y)
      ((0 : Matrix κ ι K) *ᵥ 0 + D *ᵥ y) = 0
    funext i
    cases i <;> simp [hy]
  apply (Matrix.exists_mulVec_eq_zero_iff (M := fromBlocks A U L T)).mp
  have lift {z : ι ⊕ κ → K} (hz : z ≠ 0) (hu : U *ᵥ z = 0) (ht : T *ᵥ z = 0) :
      ∃ w ≠ 0, fromBlocks A U L T *ᵥ w = 0 := by
    refine ⟨Sum.elim 0 z, ?_, ?_⟩
    · intro he
      apply hz
      funext i
      exact congrFun he (Sum.inr i)
    · rw [Matrix.fromBlocks_mulVec]
      change Sum.elim (A *ᵥ 0 + U *ᵥ z) (L *ᵥ 0 + T *ᵥ z) = 0
      funext i
      cases i <;> simp [hu, ht]
  by_cases hUx : U *ᵥ x' = 0
  · apply lift _ hUx hTx
    intro he
    apply hx0
    funext i
    exact congrFun he (Sum.inl i)
  · let a := (U *ᵥ y') ()
    let b := (U *ᵥ x') ()
    have hb : b ≠ 0 := by
      intro he
      apply hUx
      funext i
      cases i
      exact he
    let z := a • x' - b • y'
    have hz : z ≠ 0 := by
      intro he
      apply hy0
      funext i
      have hzi := congrFun he (Sum.inr i)
      have hbi : b * y i = 0 := by
        simpa [z, x', y', smul_eq_mul] using hzi
      exact (mul_eq_zero.mp hbi).resolve_left hb
    apply lift hz
    · funext i
      cases i
      simp [z, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_eq_mul, a, b, mul_comm]
    · simp [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hTx, hTy]

/-- An invertible bordered matrix with zero central inverse diagonal has exactly
one invertible diagonal cut block. -/
private theorem cut_vertex_exactly_one
    (A : Matrix Unit Unit K) (U : Matrix Unit (ι ⊕ κ) K)
    (L : Matrix (ι ⊕ κ) Unit K) (B : Matrix ι ι K) (D : Matrix κ κ K)
    (hdet : (fromBlocks A U L (fromBlocks B 0 0 D)).det ≠ 0)
    (hv : (fromBlocks A U L (fromBlocks B 0 0 D))⁻¹ (Sum.inl ()) (Sum.inl ()) = 0) :
    (B.det ≠ 0 ∧ D.det = 0) ∨ (B.det = 0 ∧ D.det ≠ 0) := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    cut_vertex_adjugate A U L B D] at hv
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (inv_ne_zero hdet)) with hB | hD
  · exact Or.inr ⟨hB, fun hD => hdet (det_cut_vertex_eq_zero_of_singular A U L B D hB hD)⟩
  · exact Or.inl ⟨fun hB => hdet (det_cut_vertex_eq_zero_of_singular A U L B D hB hD), hD⟩

end Schur

section Path

variable {K : Type*} [Field K]

/-- Exact path support off the diagonal. -/
private def PathSupport {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j, i ≠ j → (A i j ≠ 0 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)

private def delete {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) : Matrix (Fin n) (Fin n) K :=
  A.submatrix i.succAbove i.succAbove

private def tail {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Matrix (Fin n) (Fin n) K :=
  A.submatrix Fin.succ Fin.succ

private theorem path_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : PathSupport A) {i j : Fin n}
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) : A i j = 0 := by
  by_contra hn
  have hne : i ≠ j := by
    intro he
    subst j
    omega
  rcases (h i j hne).mp hn with ha | ha <;> omega

private theorem pathSupport_tail {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (h : PathSupport A) : PathSupport (tail A) := by
  intro i j hn
  have ht := h i.succ j.succ (fun eq => hn (Fin.succ_injective _ eq))
  change A i.succ j.succ ≠ 0 ↔ _
  rw [ht]
  simp only [Fin.val_succ]
  omega

private theorem det_path_step {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) K}
    (h : PathSupport A) :
    A.det = A 0 0 * (tail A).det - A 0 1 * A 1 0 * (tail (tail A)).det := by
  exact det_sparse_front A
    (fun j => path_zero h (Or.inl (by simp only [Fin.val_zero, Fin.val_succ]; omega)))
    (fun i => path_zero h (Or.inr (by simp only [Fin.val_zero, Fin.val_succ]; omega)))

private theorem det_isolated_front {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hr : ∀ j : Fin n, A 0 j.succ = 0) : A.det = A 0 0 * (tail A).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hr, tail]

private theorem det_path_delete_one {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) K}
    (h : PathSupport A) :
    (delete A 1).det = A 0 0 * (tail (tail A)).det := by
  have hz (j : Fin n) : A 0 j.succ.succ = 0 := path_zero h (Or.inl (by simp only [Fin.val_zero, Fin.val_succ]; omega))
  rw [det_isolated_front (delete A 1)]
  · have ht : tail (delete A 1) = tail (tail A) := by
      ext i j
      simp only [tail, delete, Matrix.submatrix_apply, Fin.one_succAbove_succ]
    rw [ht]
    simp only [delete, Matrix.submatrix_apply, Fin.one_succAbove_zero]
  · intro j
    simpa only [delete, Matrix.submatrix_apply, Fin.one_succAbove_zero,
      Fin.one_succAbove_succ] using hz j

private theorem det_path_delete_succ_succ {n : ℕ}
    {A : Matrix (Fin (n + 3)) (Fin (n + 3)) K} (h : PathSupport A)
    (h00 : A 0 0 = 0) (i : Fin (n + 1)) :
    (delete A i.succ.succ).det =
      -(A 0 1 * A 1 0 * (delete (tail (tail A)) i).det) := by
  let M := delete A i.succ.succ
  have h0 : i.succ.succ.succAbove 0 = 0 := by
    exact Fin.succ_succAbove_zero _
  have h1 : i.succ.succ.succAbove 1 = 1 := by
    rw [Fin.succ_succAbove_one, Fin.succ_succAbove_zero, Fin.succ_zero_eq_one]
  have hr (j : Fin n) : M 0 j.succ.succ = 0 := by
    simp only [M, delete, Matrix.submatrix_apply, h0, Fin.succ_succAbove_succ]
    exact path_zero h (Or.inl (by simp only [Fin.val_zero, Fin.val_succ]; omega))
  have hc (j : Fin n) : M j.succ.succ 0 = 0 := by
    simp only [M, delete, Matrix.submatrix_apply, h0, Fin.succ_succAbove_succ]
    exact path_zero h (Or.inr (by simp only [Fin.val_zero, Fin.val_succ]; omega))
  have ht : tail (tail M) = delete (tail (tail A)) i := by
    ext j k
    simp only [M, tail, delete, Matrix.submatrix_apply, Fin.succ_succAbove_succ]
  change M.det = _
  rw [det_sparse_front M hr hc]
  change M 0 0 * (tail M).det - M 0 1 * M 1 0 * (tail (tail M)).det = _
  rw [ht]
  simp only [M, delete, Matrix.submatrix_apply, h0, h1, h00, zero_mul, zero_sub]

/-- Vanishing of every one-vertex principal deletion, vacuous for the empty matrix. -/
private def PrincipalMinorsZero : {n : ℕ} → Matrix (Fin n) (Fin n) K → Prop
  | 0, _ => True
  | _ + 1, A => ∀ i, (delete A i).det = 0

/-- Two-step reduction of an arbitrary path witness. Its diagonal is unrestricted
before the first two vanishing principal minors force the endpoint diagonal to vanish. -/
private theorem path_witness_tail₂ {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) K} (h : PathSupport A) (hdet : A.det ≠ 0)
    (hm : ∀ i, (delete A i).det = 0) :
    A 0 0 = 0 ∧ (tail (tail A)).det ≠ 0 ∧ PrincipalMinorsZero (tail (tail A)) := by
  have ht : (tail A).det = 0 := hm 0
  have ht₂ : (tail (tail A)).det ≠ 0 := by
    intro hz
    exact hdet (by simp [det_path_step h, ht, hz])
  have h00 : A 0 0 = 0 :=
    (mul_eq_zero.mp ((det_path_delete_one h).symm.trans (hm 1))).resolve_right ht₂
  refine ⟨h00, ht₂, ?_⟩
  cases n with
  | zero => exact True.intro
  | succ n =>
    intro i
    have hstep := det_path_delete_succ_succ h h00 i
    have hprod : A 0 1 * A 1 0 ≠ 0 := by
      intro hz
      exact hdet (by simp [det_path_step h, ht, hz])
    have hz : A 0 1 * A 1 0 * (delete (tail (tail A)) i).det = 0 := by
      rw [hm] at hstep
      exact neg_eq_zero.mp hstep.symm
    exact (mul_eq_zero.mp hz).resolve_left hprod

private theorem even_of_path_principal_minors {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : PathSupport A) (hdet : A.det ≠ 0) (hm : PrincipalMinorsZero A) : Even n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, rfl⟩
  | one =>
    have hz : (delete A 0).det = 0 := hm 0
    rw [Matrix.det_fin_zero] at hz
    exact (one_ne_zero hz).elim
  | more n ih _ =>
    have hreduce := path_witness_tail₂ h hdet hm
    have he := ih (tail (tail A)) (pathSupport_tail (pathSupport_tail h))
      hreduce.2.1 hreduce.2.2
    rw [Nat.even_iff] at he ⊢
    omega

end Path

section Schur

variable {K ι κ : Type*} [Field K]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Block inverse with the Schur complement as the second diagonal block. -/
private theorem inv_coupled (B : Matrix ι ι K) (C : Matrix κ κ K) (b c : ι → K) (v : κ)
    (hB : B.det ≠ 0) (hS : (C - cutCorrection B b c v).det ≠ 0) :
    let X : Matrix ι κ K := vecMulVec b (Pi.single v 1)
    let Y : Matrix κ ι K := vecMulVec (Pi.single v 1) c
    let S := C - cutCorrection B b c v
    (coupled B C b c v)⁻¹ =
      fromBlocks (B⁻¹ + B⁻¹ * X * S⁻¹ * Y * B⁻¹)
        (-(B⁻¹ * X * S⁻¹)) (-(S⁻¹ * Y * B⁻¹)) S⁻¹ := by
  let X : Matrix ι κ K := vecMulVec b (Pi.single v 1)
  let Y : Matrix κ ι K := vecMulVec (Pi.single v 1) c
  let : Invertible B := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hB)
  let S := C - Y * ⅟B * X
  have hSchur : S = C - cutCorrection B b c v := by
    simp only [S, X, Y, cutCorrection, Matrix.invOf_eq_nonsing_inv]
  have hS' : S.det ≠ 0 := hSchur.symm ▸ hS
  let : Invertible S := Matrix.invertibleOfIsUnitDet S (isUnit_iff_ne_zero.mpr hS')
  have hM : (fromBlocks B X Y C).det ≠ 0 := by
    change (coupled B C b c v).det ≠ 0
    rw [det_coupled B C b c v hB]
    exact mul_ne_zero hB hS
  let : Invertible (fromBlocks B X Y C) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hM)
  change (fromBlocks B X Y C)⁻¹ =
    fromBlocks (B⁻¹ + B⁻¹ * X * S⁻¹ * Y * B⁻¹)
      (-(B⁻¹ * X * S⁻¹)) (-(S⁻¹ * Y * B⁻¹)) S⁻¹
  dsimp only [S]
  simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.invOf_fromBlocks₁₁_eq B X Y C

/-- The inverse restricts to the separate inverses when the marked Schur inverse
entry vanishes. -/
private theorem inv_coupled_blocks (B : Matrix ι ι K) (C : Matrix κ κ K) (b c : ι → K) (v : κ)
    (hB : B.det ≠ 0) (hS : (C - cutCorrection B b c v).det ≠ 0)
    (hv : (C - cutCorrection B b c v)⁻¹ v v = 0) :
    (∀ i j : ι, (coupled B C b c v)⁻¹ (Sum.inl i) (Sum.inl j) = B⁻¹ i j) ∧
      ∀ i j : κ, (coupled B C b c v)⁻¹ (Sum.inr i) (Sum.inr j) =
        (C - cutCorrection B b c v)⁻¹ i j := by
  let S := C - cutCorrection B b c v
  have hInv := inv_coupled B C b c v hB hS
  dsimp only at hInv
  have hCorrection :
      B⁻¹ * vecMulVec b (Pi.single v 1) * S⁻¹ *
        vecMulVec (Pi.single v 1) c * B⁻¹ = 0 := by
    have hrow : (Pi.single v 1 ᵥ* S⁻¹) ⬝ᵥ Pi.single v 1 = 0 := by
      rw [Matrix.single_one_vecMul, dotProduct_single_one]
      exact hv
    rw [Matrix.mul_vecMulVec B⁻¹ b (Pi.single v 1)]
    rw [Matrix.vecMulVec_mul (B⁻¹ *ᵥ b) (Pi.single v 1) S⁻¹]
    rw [Matrix.vecMulVec_mul_vecMulVec, hrow, zero_smul, Matrix.vecMulVec_zero,
      Matrix.zero_mul]
  change B⁻¹ * vecMulVec b (Pi.single v 1) *
    (C - cutCorrection B b c v)⁻¹ * vecMulVec (Pi.single v 1) c * B⁻¹ = 0 at hCorrection
  rw [hCorrection, add_zero] at hInv
  constructor
  · intro i j
    rw [hInv, Matrix.fromBlocks_apply₁₁]
  · intro i j
    rw [hInv, Matrix.fromBlocks_apply₂₂]

/-- Once the first cut block is invertible, the zero inverse diagonal condition
is equivalent to the same condition for the first block and the Schur complement. -/
private theorem coupled_zero_inverse_diagonal_iff
    (B : Matrix ι ι K) (C : Matrix κ κ K) (b c : ι → K) (v : κ) (hB : B.det ≠ 0) :
    ((coupled B C b c v).det ≠ 0 ∧ ∀ i, (coupled B C b c v)⁻¹ i i = 0) ↔
      ((C - cutCorrection B b c v).det ≠ 0 ∧
        (∀ i, B⁻¹ i i = 0) ∧ ∀ j, (C - cutCorrection B b c v)⁻¹ j j = 0) := by
  constructor
  · rintro ⟨hdet, hi⟩
    have hS : (C - cutCorrection B b c v).det ≠ 0 := by
      intro hz
      apply hdet
      rw [det_coupled B C b c v hB, hz, mul_zero]
    have hInv := inv_coupled B C b c v hB hS
    dsimp only at hInv
    have hRight (j : κ) : (C - cutCorrection B b c v)⁻¹ j j = 0 := by
      have hj := hi (Sum.inr j)
      rwa [hInv, Matrix.fromBlocks_apply₂₂] at hj
    have hLeft := (inv_coupled_blocks B C b c v hB hS (hRight v)).1
    exact ⟨hS, fun i => (hLeft i i).symm.trans (hi (Sum.inl i)), hRight⟩
  · rintro ⟨hS, hLeft, hRight⟩
    refine ⟨?_, ?_⟩
    · rw [det_coupled B C b c v hB]
      exact mul_ne_zero hB hS
    · have hInv := inv_coupled_blocks B C b c v hB hS (hRight v)
      rintro (i | j)
      · exact (hInv.1 i i).trans (hLeft i)
      · exact (hInv.2 j j).trans (hRight j)

end Schur

section Path

variable {K : Type*} [Field K]

/-- For an invertible matrix, a zero diagonal entry of the inverse is exactly a
zero principal deletion determinant. -/
private theorem inv_diag_eq_zero_iff_delete_det {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hdet : A.det ≠ 0)
    (i : Fin (n + 1)) : A⁻¹ i i = 0 ↔ (delete A i).det = 0 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsign : (-1 : K) ^ (i.val + i.val) = 1 := by rw [← two_mul, pow_mul]; simp
  rw [hsign, one_mul]
  change A.det⁻¹ * (delete A i).det = 0 ↔ (delete A i).det = 0
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (inv_ne_zero hdet), fun h => by rw [h, mul_zero]⟩

private theorem even_of_path_zero_inverse_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hs : PathSupport A) (hdet : A.det ≠ 0) (hi : ∀ i, A⁻¹ i i = 0) : Even n := by
  apply even_of_path_principal_minors A hs hdet
  cases n with
  | zero => exact True.intro
  | succ n =>
    intro i
    exact (inv_diag_eq_zero_iff_delete_det A hdet i).mp (hi i)

end Path

section PivotPath

variable {K : Type*} [Field K]

/-- The Schur split forces an even number of vertices on a pivot path. -/
private theorem even_of_coupled_path_witness {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin n) (Fin n) K) (C : Matrix κ κ K)
    (b c : Fin n → K) (v : κ) (hB : B.det ≠ 0)
    (hPath : PathSupport B) (hA : (coupled B C b c v).det ≠ 0)
    (hInv : ∀ i, (coupled B C b c v)⁻¹ i i = 0) : Even n :=
  even_of_path_zero_inverse_diagonal B hPath hB
    ((coupled_zero_inverse_diagonal_iff B C b c v hB).mp ⟨hA, hInv⟩).2.1

end PivotPath

end Determinants

section Gluing

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Real symmetric witnesses for a prescribed off-diagonal adjacency relation. -/
private def IsWitness {α : Type*} [Fintype α] [DecidableEq α]
    (adj : α → α → Prop) (A : Matrix α α ℝ) : Prop :=
  A.IsSymm ∧ (∀ i j, i ≠ j → (A i j ≠ 0 ↔ adj i j)) ∧
    A.det ≠ 0 ∧ ∀ i, A⁻¹ i i = 0

/-- Keep both internal adjacencies and join the specified left vertices to v. -/
private def gluedAdj (left : ι → ι → Prop) (right : κ → κ → Prop) (neighbors : ι → Prop)
    (v : κ) : (ι ⊕ κ) → (ι ⊕ κ) → Prop
  | .inl i, .inl j => left i j
  | .inr i, .inr j => right i j
  | .inl i, .inr j => neighbors i ∧ j = v
  | .inr i, .inl j => neighbors j ∧ i = v

/-- The converse gluing construction, with arbitrary prescribed nonzero real
weights on the edges between the left block and the marked vertex. -/
private theorem glue_witness
    {left : ι → ι → Prop} {right : κ → κ → Prop} {neighbors : ι → Prop}
    {B : Matrix ι ι ℝ} {S : Matrix κ κ ℝ} (v : κ) (b : ι → ℝ)
    (hB : IsWitness left B) (hS : IsWitness right S)
    (hb : ∀ i, b i ≠ 0 ↔ neighbors i) :
    IsWitness (gluedAdj left right neighbors v)
      (coupled B (S + cutCorrection B b b v) b b v) := by
  obtain ⟨hBsym, hBoff, hBdet, hBinv⟩ := hB
  obtain ⟨hSsym, hSoff, hSdet, hSinv⟩ := hS
  let T := cutCorrection B b b v
  have hT (i j : κ) (hij : i ≠ j) : T i j = 0 := by
    apply cutCorrection_apply_eq_zero
    by_cases hi : i = v
    · exact Or.inr (fun hj => hij (hi.trans hj.symm))
    · exact Or.inl hi
  have hTsym : T.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · rw [hT j i (Ne.symm hij), hT i j hij]
  have hCoff (i j : κ) (hij : i ≠ j) : (S + T) i j = S i j := by
    rw [Matrix.add_apply, hT i j hij, add_zero]
  have hcross (i : ι) (j : κ) : b i * (Pi.single v 1 : κ → ℝ) j ≠ 0 ↔
      neighbors i ∧ j = v := by
    by_cases hj : j = v
    · subst j
      simp [hb i]
    · simp [hj]
  change IsWitness (gluedAdj left right neighbors v) (coupled B (S + T) b b v)
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    rintro (i | i) (j | j)
    · exact hBsym.apply i j
    · exact mul_comm _ _
    · exact mul_comm _ _
    · change S j i + T j i = S i j + T i j
      rw [hSsym.apply i j, hTsym.apply i j]
  · intro i j hij
    rcases i with i | i <;> rcases j with j | j
    · exact hBoff i j (fun h => hij (congrArg Sum.inl h))
    · exact hcross i j
    · change (Pi.single v 1 : κ → ℝ) i * b j ≠ 0 ↔ neighbors j ∧ i = v
      rw [mul_comm]
      exact hcross j i
    · change (S + T) i j ≠ 0 ↔ right i j
      have hne : i ≠ j := fun h => hij (congrArg Sum.inr h)
      rw [hCoff i j hne]
      exact hSoff i j hne
  · apply (coupled_zero_inverse_diagonal_iff B (S + T) b b v hBdet).mpr
    change (S + T - T).det ≠ 0 ∧ (∀ i, B⁻¹ i i = 0) ∧
      ∀ j, (S + T - T)⁻¹ j j = 0
    rw [add_sub_cancel_right]
    exact ⟨hSdet, hBinv, hSinv⟩

/-- Choosing unit weights on the new edges always realizes the glued support. -/
private theorem exists_glued_witness
    {left : ι → ι → Prop} {right : κ → κ → Prop} (neighbors : ι → Prop) (v : κ)
    (hB : ∃ B, IsWitness left B) (hS : ∃ S, IsWitness right S) :
    ∃ A, IsWitness (gluedAdj left right neighbors v) A := by
  classical
  obtain ⟨B, hB⟩ := hB
  obtain ⟨S, hS⟩ := hS
  let b : ι → ℝ := fun i => if neighbors i then 1 else 0
  refine ⟨coupled B (S + cutCorrection B b b v) b b v, glue_witness v b hB hS ?_⟩
  intro i
  by_cases hi : neighbors i <;> simp [b, hi]

end Gluing

private theorem witness_submatrix {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {adj : V → V → Prop} {A : Matrix V V ℝ}
    (h : IsWitness adj A) (e : W ≃ V) :
    IsWitness (fun i j => adj (e i) (e j)) (A.submatrix e e) := by
  obtain ⟨hSymm, hSupport, hDet, hInv⟩ := h
  refine ⟨hSymm.submatrix e, ?_, ?_, ?_⟩
  · exact fun i j hij => hSupport _ _ (e.injective.ne hij)
  · rwa [Matrix.det_submatrix_equiv_self]
  · intro i
    rw [Matrix.inv_submatrix_equiv]
    exact hInv (e i)

section MatrixConstruction

variable {K L T : Type*} [Field K]
variable [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]

/-- Ordinary matrix inverses in the Schur formula for an invertible lower block. -/
private theorem schur_inverse (S : Matrix T T K) (U : Matrix T L K)
    (V : Matrix L T K) (A : Matrix L L K) (hA : A.det ≠ 0) (hS : S.det ≠ 0) :
    (fromBlocks (S + U * A⁻¹ * V) U V A).det ≠ 0 ∧
      (fromBlocks (S + U * A⁻¹ * V) U V A)⁻¹ =
        fromBlocks S⁻¹ (-(S⁻¹ * U * A⁻¹)) (-(A⁻¹ * V * S⁻¹))
          (A⁻¹ + A⁻¹ * V * S⁻¹ * U * A⁻¹) := by
  let : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  let D := S + U * A⁻¹ * V
  have hschur : D - U * ⅟A * V = S := by
    rw [invOf_eq_nonsing_inv]
    exact add_sub_cancel_right S _
  let : Invertible (D - U * ⅟A * V) :=
    hschur ▸ invertibleOfIsUnitDet S (isUnit_iff_ne_zero.mpr hS)
  let : Invertible (fromBlocks D U V A) := fromBlocks₂₂Invertible D U V A
  have hM : (fromBlocks D U V A).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp (isUnit_of_invertible _)).ne_zero
  have hinv := invOf_fromBlocks₂₂_eq D U V A
  simp only [invOf_eq_nonsing_inv] at hinv
  have hschur' : D - U * A⁻¹ * V = S := by simpa only [invOf_eq_nonsing_inv] using hschur
  rw [hschur'] at hinv
  exact ⟨hM, hinv⟩

end MatrixConstruction

section GraphPatterns

variable {T L R : Type*}

private def HasP [Fintype T] [DecidableEq T] (adj : T → T → Prop) : Prop :=
  ∃ M, IsWitness adj M

/-- Attach one vertex to a specified subset of vertices of a graph. -/
private def conePattern (adj : L → L → Prop) (ends : L → Prop) : Unit ⊕ L → Unit ⊕ L → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr j => ends j
  | .inr i, .inl _ => ends i
  | .inr i, .inr j => adj i j

/-- Identify the specified vertex of two graphs that otherwise have disjoint vertices. -/
private def cutPattern (adjL : L → L → Prop) (endL : L → Prop)
    (adjR : R → R → Prop) (endR : R → Prop) :
    Unit ⊕ (L ⊕ R) → Unit ⊕ (L ⊕ R) → Prop :=
  conePattern (fun i j => match i, j with
    | .inl i, .inl j => adjL i j
    | .inr i, .inr j => adjR i j
    | _, _ => False) (Sum.elim endL endR)

section Reindex

variable [Fintype T] [DecidableEq T] [Fintype L] [DecidableEq L]

private theorem HasP.submatrix {adj : T → T → Prop} (h : HasP adj) (e : L ≃ T) :
    HasP (fun i j => adj (e i) (e j)) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨_, witness_submatrix hA e⟩

end Reindex

end GraphPatterns

/-- Endpoints of the path obtained by deleting the central vertex of a cycle. -/
private def ends (n : ℕ) (i : Fin n) : Prop := i.val = 0 ∨ i.val + 1 = n

/-- A cycle on `n + 1` vertices in the labeling with one distinguished vertex. -/
private def cyclePattern (n : ℕ) := conePattern (SimpleGraph.pathGraph n).Adj (ends n)

/-- The figure-eight with cycle orders `m + 1` and `n + 1`. The intended range is `2 ≤ m,n`. -/
private def figureEightPattern (m n : ℕ) :=
  cutPattern (SimpleGraph.pathGraph m).Adj (ends m) (SimpleGraph.pathGraph n).Adj (ends n)

/-- The adjacency matrix of one edge, also its own inverse. -/
private def edgeMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem edgeMatrix_symm : edgeMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem edgeMatrix_det : edgeMatrix.det ≠ 0 := by
  norm_num [edgeMatrix, Matrix.det_fin_two]

private theorem edgeMatrix_inv : edgeMatrix⁻¹ = edgeMatrix := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [edgeMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem edgeMatrix_witness : IsWitness (SimpleGraph.pathGraph 2).Adj edgeMatrix := by
  refine ⟨edgeMatrix_symm, ?_, edgeMatrix_det, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | norm_num [edgeMatrix, SimpleGraph.pathGraph_adj]
  · intro i
    rw [edgeMatrix_inv]
    fin_cases i <;> rfl

private theorem path_two_hasP : HasP (SimpleGraph.pathGraph 2).Adj :=
  ⟨edgeMatrix, edgeMatrix_witness⟩

private theorem path_add_two_hasP {n : ℕ} (h : HasP (SimpleGraph.pathGraph (n + 1)).Adj) :
    HasP (SimpleGraph.pathGraph (n + 1 + 2)).Adj := by
  let e : Fin 2 ⊕ Fin (n + 1) ≃ Fin (n + 1 + 2) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 2 (n + 1)))
  have hrel :
      (fun i j => (SimpleGraph.pathGraph (n + 1 + 2)).Adj (e i) (e j)) =
        gluedAdj (SimpleGraph.pathGraph 2).Adj (SimpleGraph.pathGraph (n + 1)).Adj
          (fun i => i = 1) 0 := by
    funext i j
    apply propext
    rcases i with (i | i) <;> rcases j with (j | j)
    all_goals
      simp [e, gluedAdj, SimpleGraph.pathGraph_adj, Fin.ext_iff, -Fin.val_eq_zero_iff]
      try omega
  have H : HasP (fun i j => (SimpleGraph.pathGraph (n + 1 + 2)).Adj (e i) (e j)) := by
    rw [hrel]
    exact exists_glued_witness (fun i => i = 1) 0 path_two_hasP h
  simpa only [Equiv.apply_symm_apply] using H.submatrix e.symm

private theorem path_hasP_of_even (n : ℕ) (h : Even n) : HasP (SimpleGraph.pathGraph n).Adj := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, ?_, ?_, by simp, ?_⟩
    · ext i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | one => obtain ⟨k, hk⟩ := h; omega
  | more n ih _ =>
    cases n with
    | zero => exact path_two_hasP
    | succ n =>
      apply path_add_two_hasP
      apply ih
      obtain ⟨k, hk⟩ := h
      exact ⟨k - 1, by omega⟩

section EdgeExpansion

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Replace an edge between two old vertices by a three-edge path. -/
private def expandPattern (adj : T → T → Prop) (a b : T) : T ⊕ Fin 2 → T ⊕ Fin 2 → Prop
  | .inl i, .inl j => adj i j ∧ ¬ (i = a ∧ j = b) ∧ ¬ (i = b ∧ j = a)
  | .inl i, .inr j => (i = a ∧ j = 0) ∨ (i = b ∧ j = 1)
  | .inr j, .inl i => (i = a ∧ j = 0) ∨ (i = b ∧ j = 1)
  | .inr i, .inr j => (SimpleGraph.pathGraph 2).Adj i j

/-- The two-vertex edge expansion preserves property (P). -/
private theorem expand_hasP {adj : T → T → Prop} (h : HasP adj) {a b : T}
    (hab : a ≠ b) (he : adj a b) : HasP (expandPattern adj a b) := by
  obtain ⟨S, hs, hp, hd, hz⟩ := h
  have hw : S a b ≠ 0 := (hp a b hab).mpr he
  let U : Matrix T (Fin 2) ℝ := Matrix.of fun i j =>
    if j = 0 then (if i = a then 1 else 0) else (if i = b then -S a b else 0)
  let D := edgeMatrix
  let M := fromBlocks (S + U * D⁻¹ * Uᵀ) U Uᵀ D
  have hcorr (i j : T) :
      (U * D⁻¹ * Uᵀ) i j =
        (if i = a ∧ j = b then -S a b else 0) +
          (if i = b ∧ j = a then -S a b else 0) := by
    change (U * edgeMatrix⁻¹ * Uᵀ) i j = _
    rw [edgeMatrix_inv]
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hja : j = a <;> by_cases hjb : j = b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, U, edgeMatrix, hia, hib, hja, hjb, hab, Ne.symm hab]
  let W := Uᵀ * S⁻¹ * U
  have hW (i : Fin 2) : W i i = 0 := by
    fin_cases i
    · simp [W, Matrix.mul_apply, U, mul_ite, ite_mul, hz]
    · simp [W, Matrix.mul_apply, U, mul_ite, ite_mul, hz]
  have hnew (i : Fin 2) : (D⁻¹ * Uᵀ * S⁻¹ * U * D⁻¹) i i = 0 := by
    have hassoc : D⁻¹ * Uᵀ * S⁻¹ * U * D⁻¹ = D⁻¹ * W * D⁻¹ := by
      simp only [W, Matrix.mul_assoc]
    rw [hassoc]
    change (edgeMatrix⁻¹ * W * edgeMatrix⁻¹) i i = 0
    rw [edgeMatrix_inv]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, edgeMatrix, Matrix.vecMul, dotProduct, hW]
  obtain ⟨hdet, hinv⟩ := schur_inverse S U Uᵀ D edgeMatrix_det hd
  have hDs : (D⁻¹)ᵀ = D⁻¹ := by rw [transpose_nonsing_inv, edgeMatrix_symm.eq]
  have hM : M.IsSymm := by
    refine IsSymm.fromBlocks ?_ rfl edgeMatrix_symm
    apply hs.add
    show (U * D⁻¹ * Uᵀ)ᵀ = _
    simp [transpose_mul, hDs, Matrix.mul_assoc]
  refine ⟨M, hM, ?_, hdet, ?_⟩
  swap
  · change ∀ i, (fromBlocks (S + U * D⁻¹ * Uᵀ) U Uᵀ D)⁻¹ i i = 0
    rw [hinv]
    rintro (i | i)
    · exact hz i
    · change D⁻¹ i i + (D⁻¹ * Uᵀ * S⁻¹ * U * D⁻¹) i i = 0
      rw [hnew, add_zero]
      exact edgeMatrix_witness.2.2.2 i
  · have hcross (i : T) (j : Fin 2) : U i j ≠ 0 ↔
        (i = a ∧ j = 0) ∨ (i = b ∧ j = 1) := by
      fin_cases j
      · by_cases hi : i = a <;> simp [U, hi]
      · by_cases hi : i = b <;> simp [U, hi, hw]
    rintro (i | i) (j | j) hij
    · change S i j + (U * D⁻¹ * Uᵀ) i j ≠ 0 ↔
        adj i j ∧ ¬ (i = a ∧ j = b) ∧ ¬ (i = b ∧ j = a)
      rw [hcorr]
      by_cases h₁ : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h₁
        simp [hab, Ne.symm hab]
      · by_cases h₂ : i = b ∧ j = a
        · obtain ⟨rfl, rfl⟩ := h₂
          rw [hs.apply j i]
          simp [hab, Ne.symm hab]
        · simp [h₁, h₂, hp i j (fun h => hij (congrArg Sum.inl h))]
    · exact hcross i j
    · exact hcross j i
    · exact edgeMatrix_witness.2.1 i j (fun h => hij (congrArg Sum.inr h))

end EdgeExpansion

private def cycleOrder (n : ℕ) : Unit ⊕ Fin n ≃ Fin (1 + n) :=
  (Equiv.sumCongr finOneEquiv.symm (Equiv.refl _)).trans finSumFinEquiv

private theorem triangle_hasP : HasP (cyclePattern 2) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1, 1; 1, -1, 1; 1, 1, -1]
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1/2, 1/2; 1/2, 0, 1/2; 1/2, 1/2, 0]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have H : HasP (fun i j : Fin 3 => cyclePattern 2 ((cycleOrder 2).symm i)
      ((cycleOrder 2).symm j)) := by
    refine ⟨A, ?_, ?_, Matrix.det_ne_zero_of_right_inverse hAB, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | norm_num [A, cycleOrder, cyclePattern, conePattern, ends, SimpleGraph.pathGraph_adj,
          finSumFinEquiv, finOneEquiv, Fin.addCases]
    · intro i
      rw [Matrix.inv_eq_right_inv hAB]
      fin_cases i <;> rfl
  simpa only [Equiv.symm_apply_apply] using H.submatrix (cycleOrder 2)

private theorem square_hasP : HasP (cyclePattern 3) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 2; 1, 0, 1, 0; 0, 1, 0, 1; 2, 0, 1, 0]
  let B : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 1; -1, 0, 2, 0; 0, 2, 0, -1; 1, 0, -1, 0]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have H : HasP (fun i j : Fin 4 => cyclePattern 3 ((cycleOrder 3).symm i)
      ((cycleOrder 3).symm j)) := by
    refine ⟨A, ?_, ?_, Matrix.det_ne_zero_of_right_inverse hAB, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | norm_num [A, cycleOrder, cyclePattern, conePattern, ends, SimpleGraph.pathGraph_adj,
          finSumFinEquiv, finOneEquiv, Fin.addCases]
    · intro i
      rw [Matrix.inv_eq_right_inv hAB]
      fin_cases i <;> rfl
  simpa only [Equiv.symm_apply_apply] using H.submatrix (cycleOrder 3)

private theorem cycle_hasP_add_two {n : ℕ} (hn : 2 ≤ n) (h : HasP (cyclePattern n)) :
    HasP (cyclePattern (n + 2)) := by
  have hpos : 0 < n := by omega
  let first : Fin n := ⟨0, hpos⟩
  let a : Unit ⊕ Fin n := .inl ()
  let b : Unit ⊕ Fin n := .inr first
  have hab : a ≠ b := by simp [a, b]
  have he : cyclePattern n a b := Or.inl rfl
  have H := expand_hasP h hab he
  let e : (Unit ⊕ Fin n) ⊕ Fin 2 ≃ Unit ⊕ Fin (n + 2) :=
    (Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumComm _ _).trans
        (finSumFinEquiv.trans (finCongr (by omega)))))
  have hrel :
      (fun i j => cyclePattern (n + 2) (e i) (e j)) =
        expandPattern (cyclePattern n) a b := by
    funext i j
    apply propext
    rcases i with ((⟨⟩ | i) | i) <;> rcases j with ((⟨⟩ | j) | j)
    all_goals
      simp [e, Equiv.sumComm, cyclePattern, conePattern, ends, expandPattern,
        SimpleGraph.pathGraph_adj, a, b, first, Fin.ext_iff, -Fin.val_eq_zero_iff]
      try omega
  rw [← hrel] at H
  simpa only [Equiv.apply_symm_apply] using H.submatrix e.symm

/-- Proposition 2.9(ii), with a distinguished vertex on each cycle. -/
private theorem cycle_hasP (n : ℕ) (hn : 2 ≤ n) : HasP (cyclePattern n) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n ih _ =>
    cases n with
    | zero => exact triangle_hasP
    | succ n =>
      cases n with
      | zero => exact square_hasP
      | succ n => exact cycle_hasP_add_two (by omega) (ih (by omega))

/-- The center is shared by both cycles. Each other vertex lies in exactly one path. -/
private abbrev FigureEightVertices (m n : ℕ) := Unit ⊕ (Fin m ⊕ Fin n)

/-- The two cycle orders are `p` and `q`. Each path interior omits the shared vertex. -/
def figureEight (p q : ℕ) : SimpleGraph (FigureEightVertices (p - 1) (q - 1)) where
  Adj := figureEightPattern (p - 1) (q - 1)
  symm := ⟨by
    intro i j h
    rcases i with (⟨⟩ | (i | i)) <;> rcases j with (⟨⟩ | (j | j))
    all_goals first | exact h | exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    rintro (⟨⟩ | (i | i))
    · exact id
    · exact (SimpleGraph.pathGraph (p - 1)).irrefl
    · exact (SimpleGraph.pathGraph (q - 1)).irrefl⟩

/-- Property (P) of a finite simple graph, with the matrix diagonal unrestricted. -/
def HasPropertyP {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ A, IsWitness G.Adj A

/-- Place the pivot path first and put the shared vertex in the other block. -/
private def pivotOrder (m n : ℕ) : Fin m ⊕ (Unit ⊕ Fin n) ≃ FigureEightVertices m n where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl u) => .inl u
    | .inr (.inr j) => .inr (.inr j)
  invFun
    | .inl u => .inr (.inl u)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (.inr j)
  left_inv := by rintro (i | (u | j)) <;> rfl
  right_inv := by rintro (u | (i | j)) <;> rfl

private theorem pivotOrder_adj (m n : ℕ) :
    (fun i j => figureEightPattern m n (pivotOrder m n i) (pivotOrder m n j)) =
      gluedAdj (SimpleGraph.pathGraph m).Adj (cyclePattern n) (ends m) (.inl ()) := by
  funext i j
  rcases i with (i | (⟨⟩ | i)) <;> rcases j with (j | (⟨⟩ | j))
  all_goals simp [pivotOrder, figureEightPattern, cyclePattern, cutPattern,
    conePattern, gluedAdj]

private def swapPaths (m n : ℕ) : FigureEightVertices m n ≃ FigureEightVertices n m :=
  Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm (Fin m) (Fin n))

private theorem swapPaths_adj (m n : ℕ) :
    (fun i j => figureEightPattern n m (swapPaths m n i) (swapPaths m n j)) =
      figureEightPattern m n := by
  funext i j
  rcases i with (i | (i | i)) <;> rcases j with (j | (j | j)) <;> rfl

/-- Cut blocks use the two path interiors, in the same order as the vertex labels. -/
private theorem cut_path_invertible {m n : ℕ} {A : Matrix (FigureEightVertices m n)
    (FigureEightVertices m n) ℝ} (h : IsWitness (figureEightPattern m n) A) :
    (A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) : Matrix (Fin m) (Fin m) ℝ).det ≠ 0 ∨
    (A.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by
  let B := A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
  let D := A.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)
  let C := A.submatrix Sum.inl Sum.inl
  let U := A.submatrix Sum.inl Sum.inr
  let L := A.submatrix Sum.inr Sum.inl
  have hCross (i j : Fin m ⊕ Fin n) (hij : i ≠ j)
      (hn : ¬ figureEightPattern m n (.inr i) (.inr j)) : A (.inr i) (.inr j) = 0 :=
    not_ne_iff.mp (fun hnz => hn ((h.2.1 _ _ (Sum.inr_injective.ne hij)).mp hnz))
  have hBlocks : A = fromBlocks C U L (fromBlocks B 0 0 D) := by
    ext (u | (i | i)) (v | (j | j))
    all_goals first | rfl | exact hCross _ _ (by simp) id
  obtain ⟨_, _, hDet, hInv⟩ := h
  rw [hBlocks] at hDet hInv
  rcases cut_vertex_exactly_one C U L B D hDet (hInv (.inl ())) with hLeft | hRight
  · exact Or.inl hLeft.1
  · exact Or.inr hRight.2

/-- With the pivot path first, the cross block is supported in the center column. -/
private theorem even_of_pivot {m n : ℕ} {A : Matrix (FigureEightVertices m n)
    (FigureEightVertices m n) ℝ} (h : IsWitness (figureEightPattern m n) A)
    (hB : (A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) :
      Matrix (Fin m) (Fin m) ℝ).det ≠ 0) : Even m := by
  let e := pivotOrder m n
  let M := A.submatrix e e
  have hM := witness_submatrix h e
  change IsWitness (fun i j => figureEightPattern m n (pivotOrder m n i) (pivotOrder m n j)) M at hM
  rw [pivotOrder_adj] at hM
  let B := M.submatrix Sum.inl Sum.inl
  let C := M.submatrix Sum.inr Sum.inr
  let v : Unit ⊕ Fin n := .inl ()
  let b (i : Fin m) := M (.inl i) (.inr v)
  have hCross (i : Fin m) (j : Unit ⊕ Fin n) :
      M (.inl i) (.inr j) = b i * (Pi.single v 1 : Unit ⊕ Fin n → ℝ) j := by
    by_cases hj : j = v
    · subst j
      simp [b]
    · have hz : M (.inl i) (.inr j) = 0 := by
        apply not_ne_iff.mp
        intro hnz
        exact hj ((hM.2.1 _ _ (by simp)).mp hnz).2
      simp [hz, hj]
  have hBlocks : M = coupled B C b b v := by
    ext (i | i) (j | j)
    · rfl
    · exact hCross i j
    · change M (.inr i) (.inl j) = (Pi.single v 1 : Unit ⊕ Fin n → ℝ) i * b j
      rw [← hM.1.apply (.inr i) (.inl j), hCross j i, mul_comm]
    · rfl
  have hPath : PathSupport B := by
    intro i j hij
    change M (.inl i) (.inl j) ≠ 0 ↔ _
    rw [hM.2.1 _ _ (Sum.inl_injective.ne hij)]
    exact SimpleGraph.pathGraph_adj
  obtain ⟨_, _, hDet, hInv⟩ := hM
  rw [hBlocks] at hDet hInv
  exact even_of_coupled_path_witness B C b b v hB hPath hDet hInv

private theorem figureEight_of_even_left {m n : ℕ} (hm : Even m) (hn : 2 ≤ n) :
    ∃ A, IsWitness (figureEightPattern m n) A := by
  obtain ⟨M, hM⟩ := exists_glued_witness (ends m) (Sum.inl ())
    (path_hasP_of_even m hm)
    (cycle_hasP n hn)
  rw [← pivotOrder_adj] at hM
  exact ⟨_, by simpa only [Equiv.apply_symm_apply] using
    witness_submatrix hM (pivotOrder m n).symm⟩

/-- Raickwade's Problem 4.9 for every pair of cycle orders at least three. -/
theorem figureEight_hasPropertyP_iff (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    HasPropertyP (figureEight p q) ↔ Odd p ∨ Odd q := by
  change (∃ A, IsWitness (figureEightPattern (p - 1) (q - 1)) A) ↔ _
  constructor
  · rintro ⟨A, hA⟩
    rcases cut_path_invertible hA with hLeft | hRight
    · obtain ⟨k, hk⟩ := even_of_pivot hA hLeft
      exact Or.inl ⟨k, by omega⟩
    · have hSwap := witness_submatrix hA (swapPaths (q - 1) (p - 1))
      rw [swapPaths_adj] at hSwap
      obtain ⟨k, hk⟩ := even_of_pivot hSwap hRight
      exact Or.inr ⟨k, by omega⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact figureEight_of_even_left ⟨k, by omega⟩ (by omega)
    · obtain ⟨A, hA⟩ := figureEight_of_even_left (m := q - 1) (n := p - 1)
        ⟨k, by omega⟩ (by omega)
      exact ⟨_, by simpa only [swapPaths_adj] using witness_submatrix hA (swapPaths _ _)⟩

end Raickwade
