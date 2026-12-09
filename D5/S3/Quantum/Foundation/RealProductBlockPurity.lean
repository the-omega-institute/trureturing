/- GID: D5/S3/Quantum/Foundation/RealProductBlockPurity
   generality: G
   mirror-B: D5/B/S3/Quantum/Foundation/RealProductBlockPurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp block purity and the minimal Gram rank criterion. -/

import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import Mathlib.Tactic

open Matrix
open scoped BigOperators MatrixOrder

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)

namespace D5.S3.Quantum.Foundation.RealProductBlockPurity

def block {m n : Type*} (C : Matrix (m × n) (m × n) ℝ) (i j : m) : Matrix n n ℝ :=
  C.submatrix (fun a => (i, a)) (fun a => (j, a))

private theorem symmetric_of_psd {ι : Type*} (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    ∀ i j, C j i = C i j :=
  fun i j => by simpa using hC.isHermitian.apply i j

private theorem block_swap {m n : Type*} {C : Matrix (m × n) (m × n) ℝ}
    (hC : C.PosSemidef) (i j : m) : (block C i j)ᵀ = block C j i := by
  ext a b
  exact symmetric_of_psd C hC (j,a) (i,b)

/-- The defect of a matrix block between two unit diagonal blocks is positive. -/
theorem block_defect_psd {m n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix (m × n) (m × n) ℝ} (hC : C.PosSemidef)
    (hdiag : ∀ i, block C i i = 1) (i j : m) :
    let defect := fun A : Matrix (m × n) (m × n) ℝ =>
      (1 : Matrix n n ℝ) - (block A i j)ᵀ * block A i j
    (defect C).PosSemidef := by
  dsimp only
  let f : n ⊕ n → m × n := Sum.elim (fun a => (i, a)) (fun a => (j, a))
  let K := block C i j
  have hblocks : C.submatrix f f = Matrix.fromBlocks 1 K Kᴴ 1 := by
    ext (a | a) (b | b)
    · exact congrFun (congrFun (hdiag i) a) b
    · rfl
    · rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact congrFun (congrFun (block_swap hC i j).symm a) b
    · exact congrFun (congrFun (hdiag j) a) b
  have hsub := hC.submatrix f
  rw [hblocks] at hsub
  let : Invertible (1 : Matrix n n ℝ) := ⟨1, one_mul _, mul_one _⟩
  have h := (Matrix.PosDef.fromBlocks₁₁ K (1 : Matrix n n ℝ)
    (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef)).mp hsub
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem trace_squared_by_blocks {m n : Type*} [Fintype m] [Fintype n]
    {C : Matrix (m × n) (m × n) ℝ} (hC : C.PosSemidef) :
    (C * C).trace = ∑ i, ∑ j, ((block C i j)ᵀ * block C i j).trace := by
  have hs := symmetric_of_psd C hC
  simp_rw [Matrix.trace_mul_comm (Matrix.transpose _), Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [block, Matrix.submatrix_apply, Matrix.transpose_apply, hs]

/-- A positive block matrix with identity diagonal blocks attains its squared-trace
bound exactly when each block is orthogonal. Empty carriers are allowed. -/
private theorem trace_square_bound_and_equality {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {C : Matrix (m × n) (m × n) ℝ} (hC : C.PosSemidef)
    (hdiag : ∀ i, block C i i = 1) :
    let bound := (Fintype.card m : ℝ)^2 * Fintype.card n
    (C * C).trace ≤ bound ∧
      ((C * C).trace = bound ↔ ∀ i j, (block C i j)ᵀ * block C i j = 1) := by
  dsimp only
  let bound := (Fintype.card m : ℝ)^2 * Fintype.card n
  let defect (i j : m) := (1 : Matrix n n ℝ) - (block C i j)ᵀ * block C i j
  have hdefect (i j : m) : (defect i j).PosSemidef := block_defect_psd hC hdiag i j
  have hnonneg (i j : m) : 0 ≤ (defect i j).trace := (hdefect i j).trace_nonneg
  have hsum : (∑ i, ∑ j, (defect i j).trace) = bound - (C * C).trace := by
    simp only [defect, Matrix.trace_sub, Matrix.trace_one, Finset.sum_sub_distrib]
    rw [← trace_squared_by_blocks hC]
    simp [bound, Finset.sum_const, nsmul_eq_mul]
    ring
  constructor
  · have hp : 0 ≤ ∑ i, ∑ j, (defect i j).trace :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j
    rw [hsum] at hp
    exact sub_nonneg.mp hp
  · constructor
    · intro heq i j
      change (C*C).trace = bound at heq
      have hz : (∑ i, ∑ j, (defect i j).trace) = 0 := by rw [hsum, heq, sub_self]
      have hzi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => hnonneg i j).mp hz i (Finset.mem_univ i)
      have hzij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        hnonneg i j).mp hzi j (Finset.mem_univ j)
      have hm := (hdefect i j).trace_eq_zero_iff.mp hzij
      change (1 : Matrix n n ℝ) - (block C i j)ᵀ * block C i j = 0 at hm
      exact (sub_eq_zero.mp hm).symm
    · intro hall
      have hz : (∑ i, ∑ j, (defect i j).trace) = 0 := by
        simp [defect, hall]
      rw [hsum] at hz
      exact (sub_eq_zero.mp hz).symm

private def blockColumns {m n ρ : Type*} (G : Matrix ρ (m × n) ℝ) (i : m) : Matrix ρ n ℝ :=
  G.submatrix id (fun a => (i, a))

private theorem block_gram {m n ρ : Type*} [Fintype ρ] (G : Matrix ρ (m × n) ℝ) (i j : m) :
    (blockColumns G i)ᵀ * blockColumns G j = block (Gᵀ * G) i j := rfl

private theorem rank_le_of_orthogonal_blocks {m n ρ : Type*}
    [Fintype m] [Fintype n] [Fintype ρ] [DecidableEq n] (G : Matrix ρ (m × n) ℝ)
    (i : m) (hdiag : ∀ j, block (Gᵀ * G) j j = 1)
    (horth : ∀ j, (block (Gᵀ * G) i j)ᵀ * block (Gᵀ * G) i j = 1) :
    G.rank ≤ Fintype.card n := by
  let K : Matrix n (m × n) ℝ := fun a p => block (Gᵀ * G) i p.1 a p.2
  have hfactor (j : m) : blockColumns G j = blockColumns G i * block (Gᵀ * G) i j := by
    let X := blockColumns G i
    let Y := blockColumns G j
    let B := block (Gᵀ * G) i j
    have hx : Xᵀ * X = 1 := (block_gram G i i).trans (hdiag i)
    have hy : Yᵀ * Y = 1 := (block_gram G j j).trans (hdiag j)
    have hxy : Xᵀ * Y = B := block_gram G i j
    have hyx : Yᵀ * X = Bᵀ := by rw [← hxy, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hb : Bᵀ * B = 1 := horth j
    have h₁ : Yᵀ * (X * B) = 1 := by rw [← Matrix.mul_assoc, hyx, hb]
    have h₂ : (X * B)ᵀ * Y = 1 := by rw [Matrix.transpose_mul, Matrix.mul_assoc, hxy, hb]
    have h₃ : (X * B)ᵀ * (X * B) = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X B, hx, one_mul, hb]
    have hz : (Y - X * B)ᵀ * (Y - X * B) = 0 := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hy, h₁, h₂, h₃]
      simp
    exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa using hz))
  have hG : G = blockColumns G i * K := by
    ext a ⟨j, b⟩
    exact congrFun (congrFun (hfactor j) a) b
  rw [hG]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

private theorem orthogonal_blocks_of_small_gram {m n ρ : Type*}
    [Fintype n] [Fintype ρ] [DecidableEq n] (G : Matrix ρ (m × n) ℝ) (e : n ≃ ρ)
    (hdiag : ∀ i, block (Gᵀ * G) i i = 1) (i j : m) :
    (block (Gᵀ * G) i j)ᵀ * block (Gᵀ * G) i j = 1 := by
  classical
  let X := blockColumns G i
  let Y := blockColumns G j
  have hx : Xᵀ * X = 1 := (block_gram G i i).trans (hdiag i)
  have hy : Yᵀ * Y = 1 := (block_gram G j j).trans (hdiag j)
  have hxx : X * Xᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv e).mp hx
  change (block (Gᵀ * G) i j)ᵀ * block (Gᵀ * G) i j = 1
  rw [← block_gram, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc X Xᵀ Y, hxx]
  simpa only [Matrix.one_mul] using hy

/-- With a nonempty block index, the purity bound is saturated exactly at the
smallest possible matrix rank, the size of one diagonal block. -/
private theorem trace_square_eq_bound_iff_rank {m n : Type*}
    [Fintype m] [Fintype n] [Nonempty m] [DecidableEq n]
    {C : Matrix (m × n) (m × n) ℝ} (hC : C.PosSemidef)
    (hdiag : ∀ i, block C i i = 1) :
    (C * C).trace = (Fintype.card m : ℝ)^2 * Fintype.card n ↔ C.rank = Fintype.card n := by
  classical
  let i : m := Classical.choice inferInstance
  have hlow : Fintype.card n ≤ C.rank := by
    rw [← Matrix.rank_one (R := ℝ), ← hdiag i]
    exact Matrix.rank_submatrix_le C _ _
  obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hG
  have hcriterion := (trace_square_bound_and_equality hC hdiag).2
  constructor
  · intro h
    have horth := hcriterion.mp h
    rw [hG] at hdiag horth ⊢
    rw [Matrix.rank_transpose_mul_self]
    have hup := rank_le_of_orthogonal_blocks G i hdiag (horth i)
    exact Nat.le_antisymm hup (by simpa [hG, Matrix.rank_transpose_mul_self] using hlow)
  · intro h
    apply hcriterion.mpr
    have hGrank : G.rank = Fintype.card n := by rwa [hG, Matrix.rank_transpose_mul_self] at h
    obtain ⟨H, hH⟩ := FlatRealCompositionGram.exists_rank_gram G
    have he : n ≃ Fin G.rank := (Fintype.equivFin n).trans (finCongr hGrank.symm)
    have hC' : C = Hᵀ * H := hG.trans hH.symm
    rw [hC'] at hdiag ⊢
    exact orthogonal_blocks_of_small_gram H he hdiag

private theorem probe_on_one_block {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix (m × n) (m × n) ℝ) (i : m) (v : n → ℝ) :
    let w := productVector (Pi.single i (1 : ℝ)) v
    w ⬝ᵥ (C *ᵥ w) = v ⬝ᵥ (block C i i *ᵥ v) := by
  dsimp only
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [dotProduct]
    simp only [productVector, Pi.single_eq_same, one_mul]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [productVector, block, Matrix.mulVec, dotProduct]
    · intro k _ hk
      simp [productVector, Pi.single_eq_of_ne hk]
    · simp
  · intro k _ hk
    simp [productVector, Pi.single_eq_of_ne hk]
  · simp

private theorem symmetric_eq_one_of_quadratic {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.IsHermitian) (h : ∀ v, v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v) :
    M = 1 := by
  have diag (i : n) : M i i = 1 := by
    have hd := h (Pi.single i (1 : ℝ))
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hd
  ext i j
  by_cases he : i = j
  · subst j
    simp [diag]
  · have hs : M j i = M i j := by simpa using hM.apply i j
    have hb := h (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
    have hb' : M i i + M j i + (M i j + M j j) = 2 := by
      simpa [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.col_apply, add_dotProduct,
        dotProduct_add, Pi.single_apply, he, Ne.symm he, one_add_one_eq_two] using hb
    simp [he]
    linarith [diag i, diag j]

/-- The purity of a flat real density is bounded by the inverse size of either
selected factor. The bound with the second factor is attained exactly at that rank. -/
theorem normalized_purity_bound_and_rank {m n : Type*}
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (B : Matrix (m × n) (m × n) ℝ) (hB : B.PosSemidef)
    (hflat : ∀ (u : m → ℝ) (v : n → ℝ),
      let w := productVector u v
      w ⬝ᵥ (B *ᵥ w) = (Fintype.card (m × n) : ℝ)⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v))) :
    let purity := (B * B).trace
    let rank := B.rank
    purity ≤ (Fintype.card n : ℝ)⁻¹ ∧
      (purity = (Fintype.card n : ℝ)⁻¹ ↔ rank = Fintype.card n) := by
  dsimp only
  classical
  let a : ℝ := Fintype.card m
  let b : ℝ := Fintype.card n
  let d : ℝ := Fintype.card (m × n)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hd : 0 < d := by positivity
  have hcard : d = a * b := by simp [a, b, d, Fintype.card_prod]
  let C := d • B
  have hC : C.PosSemidef := hB.smul hd.le
  have hdiag (i : m) : block C i i = 1 := by
    apply symmetric_eq_one_of_quadratic _ (hC.submatrix _).isHermitian
    intro v
    have h := hflat (Pi.single i 1) v
    dsimp only at h
    change v ⬝ᵥ (block C i i *ᵥ v) = v ⬝ᵥ v
    rw [← probe_on_one_block C i v]
    dsimp only [C]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, h]
    have hnorm : (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i 1) = 1 := by simp
    change d * (d⁻¹ * ((Pi.single i 1 ⬝ᵥ Pi.single i 1) * (v ⬝ᵥ v))) = v ⬝ᵥ v
    rw [hnorm, one_mul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  have htrace : (C * C).trace = d^2 * (B * B).trace := by
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, pow_two]
  have hrank : C.rank = B.rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors B (mem_nonZeroDivisors_of_ne_zero hd.ne')
  have hcap : d^2 * b⁻¹ = a^2 * b := by
    rw [hcard]
    field_simp [hb.ne']
  have hUpper := (trace_square_bound_and_equality hC hdiag).1
  change (C * C).trace ≤ a^2 * b at hUpper
  have hEq := trace_square_eq_bound_iff_rank hC hdiag
  change (C * C).trace = a^2 * b ↔ C.rank = Fintype.card n at hEq
  rw [htrace, ← hcap] at hUpper hEq
  rw [hrank] at hEq
  refine ⟨le_of_mul_le_mul_left hUpper (sq_pos_of_pos hd), ?_⟩
  change (B * B).trace = b⁻¹ ↔ _
  rw [← hEq]
  exact ⟨fun e => congrArg (d^2 * ·) e, mul_left_cancel₀ (pow_ne_zero _ hd.ne')⟩

end D5.S3.Quantum.Foundation.RealProductBlockPurity
