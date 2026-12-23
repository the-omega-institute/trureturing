/- GID: D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite exceptional sets and interval avoidance for fixed-ratio CTLN nondegeneracy. -/

import D5.S3.Combinatorics.SpectralGraph.CtlnCliqueBlowup
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Polynomial

namespace CtlnCascadeNondegeneracy

open CtlnCascadeCliqueBlowup (ctlnMatrixWithParameters ctlnMatrixWithParameters_submatrix)

variable {ι : Type*} [DecidableEq ι]

/-- The real CTLN matrix `I - W` with `δ = q * e / (1 - e)`. -/
noncomputable def ctlnMatrix (N : Matrix ι ι ℝ) (q e : ℝ) : Matrix ι ι ℝ :=
  ctlnMatrixWithParameters N e (q * e / (1 - e))

/-- Restrict the rows and columns to the same finite set. -/
def principalBlock (A : Matrix ι ι ℝ) (s : Finset ι) : Matrix s s ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Every nonempty principal block and each of its all-ones column replacements
has nonzero determinant. -/
def Nondegenerate (A : Matrix ι ι ℝ) : Prop :=
  ∀ s : Finset ι, s.Nonempty →
    let B := principalBlock A s
    B.det ≠ 0 ∧ ∀ j : s, (B.updateCol j (fun _ => 1)).det ≠ 0

private theorem principalBlock_ctlnMatrix (N : Matrix ι ι ℝ) (q e : ℝ) (s : Finset ι) :
    principalBlock (ctlnMatrix N q e) s =
      e • (1 : Matrix s s ℝ) + Matrix.of (fun _ _ => 1 - e) +
        (q * e / (1 - e) + e) • principalBlock N s :=
  ctlnMatrixWithParameters_submatrix N e (q * e / (1 - e))
    (Subtype.val : s → ι) Subtype.val_injective

/-- The principal block of `(1 - X) A(X)`, expressed over real polynomials. -/
private noncomputable def clearedMatrix (N : Matrix ι ι ℝ) (q : ℝ) (s : Finset ι) :
    Matrix s s ℝ[X] :=
  Matrix.of fun i j =>
    (1 - Polynomial.X) * (Polynomial.X * Polynomial.C ((1 : Matrix s s ℝ) i j) +
      (1 - Polynomial.X)) +
    (Polynomial.C q * Polynomial.X + (1 - Polynomial.X) * Polynomial.X) *
      Polynomial.C (N i j)

private theorem eval_clearedMatrix (N : Matrix ι ι ℝ) (q : ℝ) (s : Finset ι)
    {e : ℝ} (he : 1 - e ≠ 0) :
    (Polynomial.evalRingHom e).mapMatrix (clearedMatrix N q s) =
      (1 - e) • principalBlock (ctlnMatrix N q e) s := by
  have hcoeff : (1 - e) * (q * e / (1 - e) + e) = q * e + (1 - e) * e := by
    rw [mul_add, mul_comm (1 - e) (q * e / (1 - e)), div_mul_cancel₀ _ he]
  rw [principalBlock_ctlnMatrix]
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
    clearedMatrix, Matrix.of_apply, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, principalBlock, Matrix.submatrix_apply]
  rw [← hcoeff]
  ring

private theorem eval_clearedDet (N : Matrix ι ι ℝ) (q : ℝ) (s : Finset ι)
    {e : ℝ} (he : 1 - e ≠ 0) :
    (clearedMatrix N q s).det.eval e =
      (1 - e) ^ Fintype.card s * (principalBlock (ctlnMatrix N q e) s).det := by
  change Polynomial.evalRingHom e (clearedMatrix N q s).det = _
  rw [RingHom.map_det, eval_clearedMatrix N q s he, Matrix.det_smul]

private theorem eval_clearedColDet (N : Matrix ι ι ℝ) (q : ℝ) (s : Finset ι) (j : s)
    {e : ℝ} (he : 1 - e ≠ 0) :
    ((clearedMatrix N q s).updateCol j (fun _ => 1 - Polynomial.X)).det.eval e =
      (1 - e) ^ Fintype.card s *
        ((principalBlock (ctlnMatrix N q e) s).updateCol j (fun _ => 1)).det := by
  -- Clearing the denominator also scales the replacement column.
  have hmap :
      (Polynomial.evalRingHom e).mapMatrix
        ((clearedMatrix N q s).updateCol j (fun _ => 1 - Polynomial.X)) =
      (1 - e) • (principalBlock (ctlnMatrix N q e) s).updateCol j (fun _ => 1) := by
    have hblock := eval_clearedMatrix N q s he
    rw [RingHom.mapMatrix_apply] at hblock ⊢
    rw [Matrix.map_updateCol, hblock]
    ext i k
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateCol_self, Function.comp_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Matrix.smul_apply,
        smul_eq_mul, mul_one]
    · simp only [Matrix.updateCol_ne hk, Matrix.smul_apply]
  change Polynomial.evalRingHom e
    ((clearedMatrix N q s).updateCol j (fun _ => 1 - Polynomial.X)).det = _
  rw [RingHom.map_det, hmap, Matrix.det_smul]

private theorem scalar_add_const_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b : ℝ) (ha : a ≠ 0) (hrow : a + b * (Fintype.card κ : ℝ) ≠ 0) :
    let B : Matrix κ κ ℝ := a • (1 : Matrix κ κ ℝ) + Matrix.of (fun _ _ => b)
    B.det ≠ 0 ∧ ∀ j : κ, (B.updateCol j (fun _ => 1)).det ≠ 0 := by
  let B : Matrix κ κ ℝ := a • (1 : Matrix κ κ ℝ) + Matrix.of (fun _ _ => b)
  change B.det ≠ 0 ∧ ∀ j : κ, (B.updateCol j (fun _ => 1)).det ≠ 0
  have hab : a * (b / a) = b := by rw [mul_comm, div_mul_cancel₀ _ ha]
  have hfactor : B =
      a • (1 + Matrix.vecMulVec (fun _ : κ => b / a) (fun _ : κ => (1 : ℝ))) := by
    ext i j
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.vecMulVec_apply, mul_one, mul_add, hab]
  have hdot : (fun _ : κ => (1 : ℝ)) ⬝ᵥ (fun _ : κ => b / a) =
      (Fintype.card κ : ℝ) * (b / a) := by
    simp [dotProduct, nsmul_eq_mul]
  have hratio : 1 + (Fintype.card κ : ℝ) * (b / a) =
      (a + b * (Fintype.card κ : ℝ)) / a := by
    apply (eq_div_iff ha).2
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha, mul_comm (Fintype.card κ : ℝ) b]
  have hdet : B.det ≠ 0 := by
    rw [hfactor, Matrix.det_smul, Matrix.vecMulVec_eq Unit,
      Matrix.det_one_add_replicateCol_mul_replicateRow, hdot, hratio]
    exact mul_ne_zero (pow_ne_zero _ ha) (div_ne_zero hrow ha)
  have hsum (i : κ) : ∑ k, B i k = a + b * (Fintype.card κ : ℝ) := by
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm (Fintype.card κ : ℝ) b]
  have hones :
      (fun i : κ => ∑ k, (a + b * (Fintype.card κ : ℝ))⁻¹ • B i k) =
        (fun _ : κ => (1 : ℝ)) := by
    funext i
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum]
    exact inv_mul_cancel₀ hrow
  refine ⟨hdet, fun j => ?_⟩
  rw [← hones, Matrix.det_updateCol_sum, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero hrow) hdet

private theorem testPoint_nondegenerate (N : Matrix ι ι ℝ) {q : ℝ} (hq : 1 < q) :
    Nondegenerate (ctlnMatrix N q (1 + q)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hsub : 1 - (1 + q) = -q := by ring
  have hden : 1 - (1 + q) ≠ 0 := by linarith
  have hcoeff : q * (1 + q) / (1 - (1 + q)) + (1 + q) = 0 := by
    have hquot : q * (1 + q) / (1 - (1 + q)) = -(1 + q) := by
      apply (div_eq_iff hden).2
      rw [hsub]
      ring
    rw [hquot, neg_add_cancel]
  intro s hs
  have hcard : 0 < Fintype.card s := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hs
  have hrow : (1 + q) + (-q) * (Fintype.card s : ℝ) ≠ 0 := by
    by_cases h : Fintype.card s = 1
    · rw [h, Nat.cast_one]
      linarith
    · have hone : 1 ≤ Fintype.card s := Nat.succ_le_of_lt hcard
      have htwo : 2 ≤ Fintype.card s := Nat.succ_le_of_lt (lt_of_le_of_ne hone (Ne.symm h))
      have htwo' : (2 : ℝ) ≤ (Fintype.card s : ℝ) := by exact_mod_cast htwo
      have hmul := mul_le_mul_of_nonneg_left htwo' hq0.le
      linarith
  have hblock : principalBlock (ctlnMatrix N q (1 + q)) s =
      (1 + q) • (1 : Matrix s s ℝ) + Matrix.of (fun _ _ => -q) := by
    rw [principalBlock_ctlnMatrix, hcoeff, zero_smul, add_zero, hsub]
  rw [hblock]
  exact scalar_add_const_det_ne_zero (κ := s) (1 + q) (-q) (by linarith) hrow

variable [Fintype ι]

/-- Liu's fixed-`q` nondegeneracy lemma (arXiv:2612.00072v2, Lemma 2.1).
For any real nonedge matrix, only finitely many parameters in `(0, 1)` are degenerate. -/
theorem finite_degenerate_parameters (N : Matrix ι ι ℝ) {q : ℝ} (hq : 1 < q) :
    Set.Finite {e | e ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Nondegenerate (ctlnMatrix N q e)} := by
  classical
  let P (s : {s : Finset ι // s.Nonempty}) : ℝ[X] := (clearedMatrix N q s.val).det
  let Q (s : {s : Finset ι // s.Nonempty}) (j : s.val) : ℝ[X] :=
    ((clearedMatrix N q s.val).updateCol j (fun _ => 1 - Polynomial.X)).det
  have htest : 1 - (1 + q) ≠ 0 := by linarith
  have htestBlock := testPoint_nondegenerate N hq
  have finiteRoots (p : ℝ[X]) (hp : p.eval (1 + q) ≠ 0) :
      Set.Finite {e | p.IsRoot e} := by
    apply Polynomial.finite_setOfPred_isRoot
    intro hzero
    exact hp (by rw [hzero, Polynomial.eval_zero])
  have hfinite :
      (⋃ s, {e | (P s).IsRoot e} ∪ ⋃ j, {e | (Q s j).IsRoot e}).Finite := by
    refine Set.finite_iUnion fun s => Set.Finite.union ?_ (Set.finite_iUnion fun j => ?_)
    · apply finiteRoots
      change (clearedMatrix N q s.val).det.eval (1 + q) ≠ 0
      rw [eval_clearedDet N q s.val htest]
      exact mul_ne_zero (pow_ne_zero _ htest) (htestBlock s.val s.property).1
    · apply finiteRoots
      change ((clearedMatrix N q s.val).updateCol j (fun _ => 1 - Polynomial.X)).det.eval
        (1 + q) ≠ 0
      rw [eval_clearedColDet N q s.val j htest]
      exact mul_ne_zero (pow_ne_zero _ htest) ((htestBlock s.val s.property).2 j)
  apply hfinite.subset
  intro e he
  change e ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Nondegenerate (ctlnMatrix N q e) at he
  have hden : 1 - e ≠ 0 := sub_ne_zero.mpr (ne_of_gt he.1.2)
  by_contra hroot
  apply he.2
  intro s hs
  refine ⟨?_, fun j => ?_⟩
  · intro hzero
    apply hroot
    refine Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Or.inl ?_⟩
    change (clearedMatrix N q s).det.eval e = 0
    rw [eval_clearedDet N q s hden, hzero, mul_zero]
  · intro hzero
    apply hroot
    refine Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Or.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩)⟩
    change ((clearedMatrix N q s).updateCol j (fun _ => 1 - Polynomial.X)).det.eval e = 0
    rw [eval_clearedColDet N q s j hden, hzero, mul_zero]

/-- Every nonempty open subinterval of `(0, 1)` contains a nondegenerate parameter
for the same fixed `q`. -/
theorem exists_nondegenerate_in_Ioo (N : Matrix ι ι ℝ) {q : ℝ} (hq : 1 < q)
    {a b : ℝ} (hab : a < b) (hI : Set.Ioo a b ⊆ Set.Ioo 0 1) :
    ∃ e ∈ Set.Ioo a b, Nondegenerate (ctlnMatrix N q e) := by
  obtain ⟨e, he, hgood⟩ :=
    (Set.Ioo_infinite hab).exists_notMem_finite (finite_degenerate_parameters N hq)
  refine ⟨e, he, ?_⟩
  by_contra hbad
  exact hgood ⟨hI he, hbad⟩

end CtlnCascadeNondegeneracy
