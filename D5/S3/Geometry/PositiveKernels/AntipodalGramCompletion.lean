/- GID: D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion
   generality: G
   mirror-B: D5/B/S3/Geometry/PositiveKernels/AntipodalGramCompletion
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Recover low-rank antipodal Gram completions and certify the strict half-split rank. -/

import OmegaBuild.Commands
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.GraphStateArticulation
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Omega original.

# Finite antipodal Gram completion

The pair-sum and pair-difference coordinates separate the two blocks of an antipodal
Gram matrix. At rank at most three the sum block is all ones, which recovers the
opposite block from the observed copy. The contrast characterizes the canonical
completion's positivity and rank, including on an empty sample.

Strict half-splits attain rank four. Translating three sample points by an antipodal
zero gives the same lower bound for right-translation-invariant kernels on additive
monoids when the antipode commutes with the sampled points.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace FiniteAntipodalGram

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι]

private def sumDiffMatrix (K : Type*) [Ring K] [DecidableEq ι] :
    Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  fromBlocks 1 1 1 (-1)

private theorem isUnit_sumDiffMatrix {K : Type*} [Field K] [DecidableEq ι]
    (htwo : (2 : K) ≠ 0) : IsUnit (sumDiffMatrix (ι := ι) K) := by
  let H := sumDiffMatrix (ι := ι) K
  have hHH : H * H = (2 : K) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) K) := by
    simp [H, sumDiffMatrix, fromBlocks_multiply, two_smul, fromBlocks_add, ← fromBlocks_one]
  have hhalf : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ htwo
  refine ⟨⟨H, (2 : K)⁻¹ • H, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, hHH, smul_smul, hhalf, one_smul]
  · rw [Matrix.smul_mul, hHH, smul_smul, hhalf, one_smul]

private theorem sumDiffMatrix_mul_paired_mul {K : Type*} [Ring K] [DecidableEq ι]
    (A B : Matrix ι ι K) :
    sumDiffMatrix K * fromBlocks A B B A * sumDiffMatrix K =
      (2 : K) • fromBlocks (A + B) 0 0 (A - B) := by
  simp [sumDiffMatrix, fromBlocks_multiply, two_smul, fromBlocks_add, sub_eq_add_neg, add_comm]
  rw [← neg_add, add_neg_cancel]

/-- The rank split needs only a field in which two is nonzero. -/
theorem paired_rank {K : Type*} [Field K] (htwo : (2 : K) ≠ 0) (A B : Matrix ι ι K) :
    (fromBlocks A B B A).rank = (A + B).rank + (A - B).rank := by
  classical
  let H := sumDiffMatrix (ι := ι) K
  have hdet := (isUnit_iff_isUnit_det H).mp (isUnit_sumDiffMatrix htwo)
  calc
    _ = (H * fromBlocks A B B A * H).rank := by
      rw [rank_mul_eq_left_of_isUnit_det H _ hdet, rank_mul_eq_right_of_isUnit_det H _ hdet]
    _ = (fromBlocks (A + B) 0 0 (A - B)).rank := by
      rw [sumDiffMatrix_mul_paired_mul, rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero htwo)]
    _ = _ :=
      D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.GraphStateArticulation.diagonal_blocks_rank
        (A + B) (A - B)

section OrderedField

variable {K : Type*}

/-- The contrast of the observed block, with entries `2 * A i j - 1`. -/
def contrast [NonAssocRing K] (A : Matrix ι ι K) : Matrix ι ι K :=
  of fun i j => 2 * A i j - 1

/-- The canonical opposite block `J - A`, where `J` has all entries one. -/
def oppositeBlock [Sub K] [One K] (A : Matrix ι ι K) : Matrix ι ι K :=
  of fun i j => 1 - A i j

variable [Field K] [LinearOrder K] [IsOrderedRing K]
variable [StarRing K] [TrivialStar K]

private theorem psd_smul {D : Matrix ι ι K} (hD : D.PosSemidef) {a : K} (ha : 0 ≤ a) :
    (a • D).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hD.isHermitian.smul ?_) fun x => ?_
  · change star a = a
    exact star_trivial _
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg ha (hD.dotProduct_mulVec_nonneg x)

/-- The sum and difference blocks determine rank and positive semidefiniteness. -/
private theorem paired_rank_and_posSemidef (A B : Matrix ι ι K) :
    (fromBlocks A B B A).rank = (A + B).rank + (A - B).rank ∧
      ((fromBlocks A B B A).PosSemidef ↔ (A + B).PosSemidef ∧ (A - B).PosSemidef) := by
  classical
  have htwo : (2 : K) ≠ 0 := by norm_num
  refine ⟨paired_rank htwo A B, ?_⟩
  let H := sumDiffMatrix (ι := ι) K
  let D := fromBlocks (A + B) 0 0 (A - B)
  have hH : IsUnit H := isUnit_sumDiffMatrix htwo
  have hstar : Hᴴ = H := by simp [H, sumDiffMatrix, fromBlocks_transpose]
  have hcongr := hH.posSemidef_star_left_conjugate_iff (x := fromBlocks A B B A)
  rw [star_eq_conjTranspose, hstar] at hcongr
  change (sumDiffMatrix K * fromBlocks A B B A * sumDiffMatrix K).PosSemidef ↔ _ at hcongr
  rw [sumDiffMatrix_mul_paired_mul] at hcongr
  constructor
  · intro hpsd
    have hD := psd_smul (hcongr.mpr hpsd) (show (0 : K) ≤ 1 / 2 by norm_num)
    rw [smul_smul, show (1 / 2 : K) * 2 = 1 by norm_num, one_smul] at hD
    exact ⟨hD.submatrix Sum.inl, hD.submatrix Sum.inr⟩
  · rintro ⟨hP, hQ⟩
    have hD : D.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext (i | i) (j | j)
        · exact congr_fun (congr_fun hP.1 i) j
        · simp [D, conjTranspose_apply]
        · simp [D, conjTranspose_apply]
        · exact congr_fun (congr_fun hQ.1 i) j
      · intro x
        change 0 ≤ star x ⬝ᵥ (fromBlocks (A + B) 0 0 (A - B)) *ᵥ x
        rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec]
        simp only [zero_mulVec, add_zero, zero_add, star_trivial, sumElim_dotProduct_sumElim]
        simpa only [star_trivial, Sum.elim_comp_inl_inr] using
          add_nonneg (hP.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
            (hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
    exact hcongr.mp (psd_smul hD (show (0 : K) ≤ 2 by norm_num))

omit [Fintype ι] [LinearOrder K] [IsOrderedRing K] in
private theorem det_two_point {C : Matrix ι ι K} (hC : C.IsHermitian)
    (hdiag : ∀ i, C i i = 1) (i j : ι) :
    (C.submatrix ![i, j] ![i, j]).det = 1 - C i j ^ 2 := by
  have hsymm : C j i = C i j := by simpa only [star_trivial] using hC.apply i j
  rw [det_fin_two]
  simp [hdiag, hsymm, pow_two]

private theorem abs_entry_eq_one_of_rank_le_one {C : Matrix ι ι K}
    (hC : C.IsHermitian) (hdiag : ∀ i, C i i = 1) (hrank : C.rank ≤ 1) (i j : ι) :
    |C i j| = 1 := by
  have hdet : (C.submatrix ![i, j] ![i, j]).det = 0 := by
    by_contra h
    have hfull := rank_of_det_ne_zero h
    have hsmall := (rank_submatrix_le C ![i, j] ![i, j]).trans hrank
    rw [hfull, Fintype.card_fin] at hsmall
    omega
  rw [det_two_point hC hdiag] at hdet
  have hsq : C i j ^ 2 = 1 := by linarith only [hdet]
  rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> norm_num

/-- If one of two dominated unit-diagonal PSD blocks has rank at most one, the dominating
block is all ones. The dominated block may have entries of either sign. -/
private theorem eq_ones_of_abs_le_of_rank_le_one {P Q : Matrix ι ι K}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPdiag : ∀ i, P i i = 1) (hQdiag : ∀ i, Q i i = 1)
    (hdom : ∀ i j, |Q i j| ≤ P i j) (hrank : P.rank ≤ 1 ∨ Q.rank ≤ 1) :
    P = of (fun _ _ => 1) := by
  ext i j
  change P i j = 1
  have hp : 0 ≤ P i j := (abs_nonneg _).trans (hdom i j)
  rcases hrank with h | h
  · simpa only [abs_of_nonneg hp] using
      abs_entry_eq_one_of_rank_le_one hP.isHermitian hPdiag h i j
  · have hlower := hdom i j
    rw [abs_entry_eq_one_of_rank_le_one hQ.isHermitian hQdiag h i j] at hlower
    have hsymm : P j i = P i j := by
      simpa only [star_trivial] using hP.isHermitian.apply i j
    have hquad := (hP.submatrix ![i, j]).dotProduct_mulVec_nonneg ![1, -P i j]
    rw [star_trivial] at hquad
    have hsq : P i j ^ 2 ≤ 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hPdiag, hsymm] at hquad
      nlinarith only [hquad]
    have hupper := (sq_le_one_iff_abs_le_one (P i j)).mp hsq
    rw [abs_of_nonneg hp] at hupper
    exact le_antisymm hupper hlower

omit [LinearOrder K] [IsOrderedRing K] [StarRing K] [TrivialStar K] in
private theorem one_le_rank_of_diag_eq_one [Nonempty ι] {P : Matrix ι ι K}
    (hdiag : ∀ i, P i i = 1) : 1 ≤ P.rank := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let f : Fin 1 → ι := fun _ => i
  have hdet : (P.submatrix f f).det ≠ 0 := by simp [f, hdiag]
  have hr := rank_submatrix_le P f f
  simpa only [rank_of_det_ne_zero hdet, Fintype.card_fin] using hr

/-- Swap both copies of every antipodal pair. -/
def swap : ι ⊕ ι → ι ⊕ ι := Sum.elim Sum.inr Sum.inl

/-- The centered Gram matrix of the chosen copy, with entries `2 * M (inl i) (inl j) - 1`. -/
def centered {K : Type*} [NonAssocRing K] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) K) : Matrix ι ι K :=
  of fun i j => 2 * M (Sum.inl i) (Sum.inl j) - 1

/-- The sum block is all ones, and the centered chosen copy is PSD of rank at most two.
The index type may be empty. -/
private theorem centered_gram_rank_le_two (M : Matrix (ι ⊕ ι) (ι ⊕ ι) K)
    (hpsd : M.PosSemidef) (hnonneg : ∀ x y, 0 ≤ M x y)
    (hswap : ∀ x y, M (swap x) (swap y) = M x y) (hdiag : ∀ x, M x x = 1)
    (hopp : ∀ i, M (Sum.inl i) (Sum.inr i) = 0) (hrank : M.rank ≤ 3) :
    (∀ i j, M (Sum.inl i) (Sum.inl j) + M (Sum.inl i) (Sum.inr j) = 1) ∧
      (centered M).PosSemidef ∧ (centered M).rank ≤ 2 := by
  let A := M.submatrix Sum.inl Sum.inl
  let B := M.submatrix Sum.inl Sum.inr
  have hM : M = fromBlocks A B B A := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hswap (Sum.inl i) (Sum.inr j)
    · exact hswap (Sum.inl i) (Sum.inl j)
  let P := A + B
  let Q := A - B
  have ⟨hr, hsplit⟩ := paired_rank_and_posSemidef A B
  have ⟨hP, hQ⟩ := hsplit.mp (hM ▸ hpsd)
  have hPrank : P.rank + Q.rank ≤ 3 := by
    rw [← hr, ← hM]
    exact hrank
  have hPdiag (i : ι) : P i i = 1 := by
    change M (Sum.inl i) (Sum.inl i) + M (Sum.inl i) (Sum.inr i) = 1
    rw [hdiag, hopp, add_zero]
  have hQdiag (i : ι) : Q i i = 1 := by
    change M (Sum.inl i) (Sum.inl i) - M (Sum.inl i) (Sum.inr i) = 1
    rw [hdiag, hopp, sub_zero]
  have hdom (i j : ι) : |Q i j| ≤ P i j := by
    change |A i j - B i j| ≤ A i j + B i j
    have ha : 0 ≤ A i j := hnonneg _ _
    have hb : 0 ≤ B i j := hnonneg _ _
    exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩
  have hlow : P.rank ≤ 1 ∨ Q.rank ≤ 1 := by omega
  have hone : P = of (fun _ _ => 1) :=
    eq_ones_of_abs_le_of_rank_le_one hP hQ hPdiag hQdiag hdom hlow
  have hsum (i j : ι) : A i j + B i j = 1 := congr_fun (congr_fun hone i) j
  have hc : centered M = Q := by
    ext i j
    change 2 * A i j - 1 = A i j - B i j
    linarith only [hsum i j]
  refine ⟨hsum, hc.symm ▸ hQ, ?_⟩
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · have hzero : centered M = 0 := by ext i; exact isEmptyElim i
    rw [hzero, rank_zero]
    omega
  · have hp := one_le_rank_of_diag_eq_one hPdiag
    rw [hc]
    omega

/-- Every three-point sample of the centered Gram matrix has zero determinant. -/
private theorem centered_three_det_eq_zero (M : Matrix (ι ⊕ ι) (ι ⊕ ι) K)
    (hpsd : M.PosSemidef) (hnonneg : ∀ x y, 0 ≤ M x y)
    (hswap : ∀ x y, M (swap x) (swap y) = M x y) (hdiag : ∀ x, M x x = 1)
    (hopp : ∀ i, M (Sum.inl i) (Sum.inr i) = 0) (hrank : M.rank ≤ 3)
    (p : Fin 3 → ι) : ((centered M).submatrix p p).det = 0 := by
  have hm := (centered_gram_rank_le_two M hpsd hnonneg hswap hdiag hopp hrank).2.2
  have hp := (rank_submatrix_le (centered M) p p).trans hm
  by_contra h
  rw [rank_of_det_ne_zero h, Fintype.card_fin] at hp
  omega

/-- For arbitrary readings, the centered off-diagonal entries satisfy the cubic
determinant obstruction of a unit-diagonal three-point Gram matrix. -/
private theorem centered_three_readings_obstruction (M : Matrix (ι ⊕ ι) (ι ⊕ ι) K)
    (hpsd : M.PosSemidef) (hnonneg : ∀ x y, 0 ≤ M x y)
    (hswap : ∀ x y, M (swap x) (swap y) = M x y) (hdiag : ∀ x, M x x = 1)
    (hopp : ∀ i, M (Sum.inl i) (Sum.inr i) = 0) (hrank : M.rank ≤ 3)
    (p : Fin 3 → ι) :
    let G := (centered M).submatrix p p
    1 + 2 * G 0 1 * G 0 2 * G 1 2 - G 0 1 ^ 2 - G 0 2 ^ 2 - G 1 2 ^ 2 = 0 := by
  let G := (centered M).submatrix p p
  change 1 + 2 * G 0 1 * G 0 2 * G 1 2 - G 0 1 ^ 2 - G 0 2 ^ 2 - G 1 2 ^ 2 = 0
  have hsymm (i j : Fin 3) : G j i = G i j := by
    have hm : M (Sum.inl (p j)) (Sum.inl (p i)) = M (Sum.inl (p i)) (Sum.inl (p j)) := by
      simpa only [star_trivial] using hpsd.isHermitian.apply (Sum.inl (p i)) (Sum.inl (p j))
    exact congrArg (fun r => 2 * r - 1) hm
  have hunit (i : Fin 3) : G i i = 1 := by
    change 2 * M (Sum.inl (p i)) (Sum.inl (p i)) - 1 = 1
    rw [hdiag]
    norm_num
  have hdet : G.det = 0 := centered_three_det_eq_zero M hpsd hnonneg hswap hdiag hopp hrank p
  calc
    _ = G.det := by
      rw [det_fin_three, hsymm 0 1, hsymm 0 2, hsymm 1 2, hunit, hunit, hunit]
      ring
    _ = 0 := hdet

/-- Under a half-split, the three-point determinant is `4 * t * (1 - t - d²)`. -/
private theorem half_split_obstruction (M : Matrix (ι ⊕ ι) (ι ⊕ ι) K)
    (hpsd : M.PosSemidef) (hnonneg : ∀ x y, 0 ≤ M x y)
    (hswap : ∀ x y, M (swap x) (swap y) = M x y) (hdiag : ∀ x, M x x = 1)
    (hopp : ∀ i, M (Sum.inl i) (Sum.inr i) = 0) (hrank : M.rank ≤ 3)
    (p : Fin 3 → ι) (t d : K)
    (ht : M (Sum.inl (p 0)) (Sum.inl (p 1)) = t)
    (hplus : M (Sum.inl (p 0)) (Sum.inl (p 2)) = (1 + d) / 2)
    (hminus : M (Sum.inl (p 1)) (Sum.inl (p 2)) = (1 - d) / 2) :
    t * (1 - t - d ^ 2) = 0 := by
  let G := (centered M).submatrix p p
  have h01 : G 0 1 = 2 * t - 1 := congrArg (fun r => 2 * r - 1) ht
  have h02 : G 0 2 = d := by
    change 2 * M (Sum.inl (p 0)) (Sum.inl (p 2)) - 1 = d
    rw [hplus]
    ring
  have h12 : G 1 2 = -d := by
    change 2 * M (Sum.inl (p 1)) (Sum.inl (p 2)) - 1 = -d
    rw [hminus]
    ring
  have hpoly := centered_three_readings_obstruction M hpsd hnonneg hswap hdiag hopp hrank p
  change 1 + 2 * G 0 1 * G 0 2 * G 1 2 - G 0 1 ^ 2 - G 0 2 ^ 2 - G 1 2 ^ 2 = 0 at hpoly
  rw [h01, h02, h12] at hpoly
  nlinarith only [hpoly]

/-- Positivity and exact rank of the canonical completion, including the empty sample. -/
theorem canonical_completion_psd_rank_all (A : Matrix ι ι K)
    (hC : (contrast A).PosSemidef) :
    (fromBlocks A (oppositeBlock A) (oppositeBlock A) A).PosSemidef ∧
      (fromBlocks A (oppositeBlock A) (oppositeBlock A) A).rank =
        min 1 (Fintype.card ι) + (contrast A).rank := by
  classical
  let J : Matrix ι ι K := vecMulVec (fun _ => 1) (fun _ => 1)
  have hsum : A + oppositeBlock A = J := by
    ext i j
    change A i j + (1 - A i j) = 1 * 1
    ring
  have hdiff : A - oppositeBlock A = contrast A := by
    ext i j
    change A i j - (1 - A i j) = 2 * A i j - 1
    ring
  have hJ : J.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      simp [J, conjTranspose_apply, vecMulVec_apply]
    · rw [star_trivial, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
        dotProduct_comm x (fun _ => 1)]
      exact mul_self_nonneg _
  have hJrank : J.rank = min 1 (Fintype.card ι) := by
    refine le_antisymm (le_min (rank_vecMulVec_le _ _) J.rank_le_card_width) ?_
    rcases isEmpty_or_nonempty ι with hempty | hnonempty
    · simp
    · exact (min_le_left _ _).trans (one_le_rank_of_diag_eq_one
        (P := J) (by simp [J, vecMulVec_apply]))
  obtain ⟨hrank, hpsd⟩ := paired_rank_and_posSemidef A (oppositeBlock A)
  rw [hsum, hdiff, hJrank] at hrank
  rw [hsum, hdiff] at hpsd
  exact ⟨hpsd.mpr ⟨hJ, hC⟩, hrank⟩

/-- An antipodal completion of the observed copy `A` with opposite block `B`.
The block arrangement encodes simultaneous swap and PSD supplies symmetry. -/
def IsCompletion (A B : Matrix ι ι K) : Prop :=
  (fromBlocks A B B A).PosSemidef ∧
    (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧
    (∀ i, A i i = 1) ∧ (∀ i, B i i = 0)

omit [Fintype ι] [TrivialStar K] in
private theorem canonical_completion {A : Matrix ι ι K}
    (hlo : ∀ i j, 0 ≤ A i j) (hhi : ∀ i j, A i j ≤ 1) (hdiag : ∀ i, A i i = 1)
    (hpsd : (fromBlocks A (oppositeBlock A) (oppositeBlock A) A).PosSemidef) :
    IsCompletion A (oppositeBlock A) := by
  refine ⟨hpsd, hlo, fun i j => sub_nonneg.mpr (hhi i j), hdiag, fun i => ?_⟩
  change 1 - A i i = 0
  rw [hdiag, sub_self]

/-- At rank at most three the opposite block is recovered entrywise as `1 - A i j`. -/
theorem rank_three_completion_recovery_iff {A B : Matrix ι ι K}
    (hlo : ∀ i j, 0 ≤ A i j) (hhi : ∀ i j, A i j ≤ 1) (hdiag : ∀ i, A i i = 1) :
    (IsCompletion A B ∧ (fromBlocks A B B A).rank ≤ 3) ↔
      B = oppositeBlock A ∧ (contrast A).PosSemidef ∧ (contrast A).rank ≤ 2 := by
  constructor
  · rintro ⟨⟨hpsd, ha, hb, hd, hopp⟩, hrank⟩
    let M := fromBlocks A B B A
    have hnonneg (x y : ι ⊕ ι) : 0 ≤ M x y := by
      cases x <;> cases y <;> first | apply ha | apply hb
    have hswap (x y : ι ⊕ ι) : M (swap x) (swap y) = M x y := by
      cases x <;> cases y <;> rfl
    have hunit (x : ι ⊕ ι) : M x x = 1 := by
      cases x <;> apply hd
    obtain ⟨hsum, hc, hr⟩ := centered_gram_rank_le_two M hpsd hnonneg hswap hunit hopp hrank
    refine ⟨?_, hc, hr⟩
    ext i j
    change B i j = 1 - A i j
    have hij : A i j + B i j = 1 := hsum i j
    linarith only [hij]
  · rintro ⟨rfl, hc, hcr⟩
    obtain ⟨hpsd, hrank⟩ := canonical_completion_psd_rank_all A hc
    exact ⟨canonical_completion hlo hhi hdiag hpsd, by omega⟩

/-- Same-copy matrix for the half-split triple in the order `0, 1, 2`. -/
def halfSplit (t d : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, t, (1 + d) / 2; t, 1, (1 - d) / 2; (1 + d) / 2, (1 - d) / 2, 1]

omit [StarRing K] [TrivialStar K] in
private theorem contrast_halfSplit_eq (t d : K) :
    contrast (halfSplit t d) = !![1, 2 * t - 1, d; 2 * t - 1, 1, -d; d, -d, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfSplit, contrast] <;> ring

private theorem contrast_halfSplit_psd_det {t d : K} (ht : 0 ≤ t) (hd : d ^ 2 ≤ 1 - t) :
    (contrast (halfSplit t d)).PosSemidef ∧
      (contrast (halfSplit t d)).det = 4 * t * (1 - t - d ^ 2) := by
  rw [contrast_halfSplit_eq]
  constructor
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
    · intro x
      rw [star_trivial]
      calc
        _ = t * (x 0 + x 1) ^ 2 + (1 - t - d ^ 2) * (x 0 - x 1) ^ 2 +
              (x 2 + d * (x 0 - x 1)) ^ 2 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        _ ≥ 0 := by
          exact add_nonneg (add_nonneg (mul_nonneg ht (sq_nonneg _))
            (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))) (sq_nonneg _)
  · simp [det_fin_three]
    ring

/-- In the strict interior the canonical completion attains rank four, and every
paired completion of the same half-split readings has rank at least four. -/
theorem halfSplit_minimum_rank_four {t d : K} (ht : 0 < t) (hd : d ^ 2 < 1 - t) :
    let A := halfSplit t d
    let B := oppositeBlock A
    IsCompletion A B ∧ (fromBlocks A B B A).rank = 4 ∧
      ∀ B', IsCompletion A B' → 4 ≤ (fromBlocks A B' B' A).rank := by
  intro A B
  have ht₁ : t < 1 := by nlinarith only [hd, sq_nonneg d]
  have hd₂ : d ^ 2 < 1 := by linarith only [hd, ht]
  obtain ⟨hdlo, hdhi⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one d).mp hd₂)
  have hdiag (i : Fin 3) : A i i = 1 := by
    fin_cases i <;> rfl
  have hlo (i j : Fin 3) : 0 ≤ A i j := by
    fin_cases i <;> fin_cases j <;> simp [A, halfSplit] <;> linarith only [ht, hdlo, hdhi]
  have hhi (i j : Fin 3) : A i j ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp [A, halfSplit] <;> linarith only [ht₁, hdlo, hdhi]
  obtain ⟨hpsd, hdet⟩ := contrast_halfSplit_psd_det ht.le hd.le
  have hdet' : (contrast A).det ≠ 0 := by
    change (contrast (halfSplit t d)).det ≠ 0
    rw [hdet]
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) ht) (sub_pos.mpr hd))
  have hC : (contrast A).rank = 3 := by
    simpa only [Fintype.card_fin] using rank_of_det_ne_zero hdet'
  obtain ⟨hcompletion, hrank⟩ := canonical_completion_psd_rank_all A hpsd
  refine ⟨canonical_completion hlo hhi hdiag hcompletion, ?_, ?_⟩
  · change (fromBlocks A (oppositeBlock A) (oppositeBlock A) A).rank = 4
    rw [hrank, hC, Fintype.card_fin]
    decide
  · intro B' hB'
    by_contra! hlow
    have hle :=
      ((rank_three_completion_recovery_iff hlo hhi hdiag).mp ⟨hB', by omega⟩).2.2
    omega

/-- A strict half-split has rank budget at least four in the presence of an antipodal
zero. Right-translation invariance suffices, and the involution need only commute with
the sampled points. -/
theorem rank_ge_four_of_strict_half_split {G : Type*} [AddMonoid G] {r : ℕ}
    {k : G → G → K} (htranslate : ∀ x y h, k (x + h) (y + h) = k x y)
    (hnonneg : ∀ x y, 0 ≤ k x y) (hdiag : ∀ x, k x x = 1)
    (hgram : ∀ n (v : Fin n → G),
      let M := Matrix.of fun i j => k (v i) (v j)
      M.PosSemidef ∧ M.rank ≤ r)
    {q : G} (hqq : q + q = 0) (hzero : k 0 q = 0)
    (p : Fin 3 → G) (hcomm : ∀ i, q + p i = p i + q) {t d : K}
    (ht : 0 < t) (hd : d ^ 2 < 1 - t)
    (h01 : k (p 0) (p 1) = t) (h02 : k (p 0) (p 2) = (1 + d) / 2)
    (h12 : k (p 1) (p 2) = (1 - d) / 2) :
    4 ≤ r := by
  classical
  let v : Fin 3 ⊕ Fin 3 → G := Sum.elim p (fun i => p i + q)
  let M := Matrix.of fun i j => k (v i) (v j)
  let e := Fintype.equivFin (Fin 3 ⊕ Fin 3)
  let N := Matrix.of fun i j => k (v (e.symm i)) (v (e.symm j))
  have hNM : N.submatrix e e = M := by
    ext i j
    change k (v (e.symm (e i))) (v (e.symm (e j))) = k (v i) (v j)
    rw [e.symm_apply_apply, e.symm_apply_apply]
  obtain ⟨hNpsd, hNrank⟩ := hgram _ (v ∘ e.symm)
  have hMpsd : M.PosSemidef := hNM ▸ (Matrix.posSemidef_submatrix_equiv e).2 hNpsd
  have hMrank : M.rank ≤ r := by
    rw [← hNM, Matrix.rank_submatrix]
    exact hNrank
  have hv (i : Fin 3 ⊕ Fin 3) : v (swap i) = v i + q := by
    cases i <;> simp [v, swap, add_assoc, hqq]
  have hswap (i j : Fin 3 ⊕ Fin 3) :
      M (swap i) (swap j) = M i j := by
    change k (v (swap i)) (v (swap j)) = k (v i) (v j)
    rw [hv i, hv j, htranslate]
  have hopp (i : Fin 3) : M (Sum.inl i) (Sum.inr i) = 0 := by
    change k (p i) (p i + q) = 0
    simpa only [zero_add, hcomm i] using (htranslate 0 q (p i)).trans hzero
  by_contra! hr
  have hsmall : M.rank ≤ 3 := hMrank.trans (by omega)
  have hdet := half_split_obstruction M hMpsd
    (fun i j => hnonneg (v i) (v j)) hswap (fun i => hdiag (v i)) hopp hsmall id t d h01 h02 h12
  exact (mul_pos ht (sub_pos.mpr hd)).ne' hdet

end OrderedField

end FiniteAntipodalGram
