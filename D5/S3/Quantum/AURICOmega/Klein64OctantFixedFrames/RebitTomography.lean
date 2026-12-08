/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized-square Klein64 beat has a sharp single-site readout diameter on a real product-statistics fiber. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
import D5.S3.Quantum.Foundation.ComplexLocalTomography
import Mathlib.Analysis.Matrix.Order

/-!
Omega original.

A three-rebit computational frame can hide a pair of skew factors from all real symmetric product
tests. The normalized square can make that component visible on the remaining site.
-/

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography

open Matrix
open scoped Kronecker
open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (Slot Frame retain normalization nextFrame)
open D5.S3.Quantum.Foundation.ComplexLocalTomography
  (real_skew_kron_orthogonal_to_symmetric_products two_rebit_hidden_orthogonal_states)

abbrev Local := Matrix (Fin 2) (Fin 2) ℝ
abbrev Pair := Matrix (Fin 4) (Fin 4) ℝ

private abbrev pairIndex : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

private abbrev pack : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ ≃ₐ[ℝ] Pair :=
  Matrix.reindexAlgEquiv ℝ ℝ pairIndex

private theorem pack_trace (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    (pack M).trace = M.trace :=
  pairIndex.symm.sum_comp (fun i => M i i)

def productTest (first second third : Local) : Frame :=
  third ⊗ₖ pack (first ⊗ₖ second)

def sameProductStatistics (A B : Frame) : Prop :=
  ∀ first second third : Local, firstᵀ = first → secondᵀ = second → thirdᵀ = third →
    (A * productTest first second third).trace = (B * productTest first second third).trace

private def J : Local := !![0, -1; 1, 0]
private def Z : Local := !![1, 0; 0, -1]
private def P (bit : Fin 2) : Local := diagonal (Pi.single bit 1)
private def W : Pair := pack (-(J ⊗ₖ J))
private def hidden (bit : Fin 2) : Frame := P bit ⊗ₖ W
private def block (bit : Fin 2) : Frame := P bit ⊗ₖ (1 : Pair)

def witness (bit : Fin 2) : Frame := (1 / 8 : ℝ) • (1 + hidden bit)
def thirdZ : Frame := productTest 1 1 Z

private theorem J_skew : Jᵀ = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J]

private theorem J_diagonal (i : Fin 2) : J i i = 0 := by
  fin_cases i <;> norm_num [J]

private theorem W_diagonal (i : Fin 4) : W i i = 0 := by
  change -(J (pairIndex.symm i).1 (pairIndex.symm i).1 *
    J (pairIndex.symm i).2 (pairIndex.symm i).2) = 0
  simp [J_diagonal]

private theorem W_trace : W.trace = 0 := by simp [Matrix.trace, Matrix.diag, W_diagonal]

private theorem W_square : W * W = 1 := by
  have h := two_rebit_hidden_orthogonal_states
  change (J ⊗ₖ J)ᵀ = (J ⊗ₖ J) ∧ (J ⊗ₖ J) * (J ⊗ₖ J) = 1 ∧ _ at h
  rw [W, ← map_mul, neg_mul_neg, h.2.1, map_one]

private theorem P_square (bit : Fin 2) : P bit * P bit = P bit := by
  rw [P, Matrix.diagonal_mul_diagonal]
  congr
  funext i
  by_cases h : i = bit <;> simp [h]

private theorem P_trace (bit : Fin 2) : (P bit).trace = 1 := by
  fin_cases bit <;> norm_num [P, Matrix.trace, Matrix.diag, Pi.single_apply, Fin.sum_univ_two]

private theorem P_psd (bit : Fin 2) : (P bit).PosSemidef := by
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i => by
    by_cases h : i = bit <;> simp [h])

private theorem P_complement (bit : Fin 2) : P bit + P (1 - bit) = 1 := by
  ext i j
  fin_cases bit <;> fin_cases i <;> fin_cases j <;>
    norm_num [P, Matrix.diagonal, Pi.single_apply, Matrix.one_apply]

private theorem W_psd : ((1 : Pair) + W).PosSemidef := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hy, _⟩ := two_rebit_hidden_orthogonal_states
  have hy' : ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - (J ⊗ₖ J)).PosSemidef := by
    have hscale := hy.smul (show (0 : ℝ) ≤ 4 by norm_num)
    simpa [J, smul_smul] using hscale
  have hp := hy'.submatrix pairIndex.symm
  change (pack (1 - J ⊗ₖ J)).PosSemidef at hp
  rw [sub_eq_add_neg, map_add, map_one] at hp
  exact hp

private theorem witness_psd (bit : Fin 2) : (witness bit).PosSemidef := by
  have h₁ := (P_psd bit).kronecker W_psd
  have h₂ := (P_psd (1-bit)).kronecker (Matrix.PosSemidef.one : (1 : Pair).PosSemidef)
  have hsum := (h₁.add h₂).smul (show (0 : ℝ) ≤ 1/8 by norm_num)
  rw [Matrix.kronecker_add, add_assoc, add_comm (P bit ⊗ₖ W), ← add_assoc,
    ← Matrix.add_kronecker, P_complement, Matrix.one_kronecker_one] at hsum
  exact hsum

private theorem hidden_trace (bit : Fin 2) : (hidden bit).trace = 0 := by
  simp [hidden, trace_kronecker, W_trace]

private theorem frame_trace_one : (1 : Frame).trace = 8 := by
  norm_num [Matrix.trace_one, Fintype.card_prod]

private theorem witness_trace (bit : Fin 2) : (witness bit).trace = 1 := by
  norm_num [witness, Matrix.trace_smul, Matrix.trace_add, frame_trace_one, hidden_trace]

private theorem hidden_invisible (bit : Fin 2) (A B C : Local)
    (hA : Aᵀ = A) (hB : Bᵀ = B) : (hidden bit * productTest A B C).trace = 0 := by
  have h := (real_skew_kron_orthogonal_to_symmetric_products J A J B J_skew J_skew hA hB).2
  rw [hidden, productTest, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    W, ← map_mul, pack_trace, Matrix.neg_mul, Matrix.trace_neg, h]
  ring

private theorem witness_statistics_mixed (bit : Fin 2) :
    sameProductStatistics (witness bit) ((1 / 8 : ℝ) • (1 : Frame)) := by
  intro A B C hA hB _
  simp only [witness, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    one_mul, hidden_invisible _ A B C hA hB, add_zero]

private theorem hidden_diagonal (bit : Fin 2) (i : Slot) : hidden bit i i = 0 := by
  change P bit i.1 i.1 * W i.2 i.2 = 0
  simp [W_diagonal]

private theorem witness_diagonal (bit : Fin 2) :
    Matrix.diagonal (witness bit).diag = (1 / 8 : ℝ) • (1 : Frame) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [witness, Matrix.diag, Matrix.diagonal, hidden_diagonal]
  · simp [Matrix.diagonal, h]

private theorem retained_witness (c : ℝ) (bit : Fin 2) :
    retain c (witness bit) = (1 / 8 : ℝ) • (1 + c • hidden bit) := by
  rw [retain, witness_diagonal, witness]
  module

private theorem hidden_square (bit : Fin 2) : hidden bit * hidden bit = block bit := by
  simp only [hidden, block, ← Matrix.mul_kronecker_mul, W_square, P_square]

private theorem retained_square (c : ℝ) (bit : Fin 2) :
    retain c (witness bit) * retain c (witness bit) =
      (1 / 64 : ℝ) • (1 + (2 * c) • hidden bit + c^2 • block bit) := by
  rw [retained_witness]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one,
    hidden_square]
  module

private theorem block_trace (bit : Fin 2) : (block bit).trace = 4 := by
  norm_num [block, Matrix.trace_kronecker, P_trace, Matrix.trace_one]

private theorem witness_normalization (c : ℝ) (bit : Fin 2) :
    normalization c (witness bit) = (2 + c^2) / 16 := by
  rw [normalization, retained_square]
  simp only [Matrix.trace_smul, Matrix.trace_add, frame_trace_one, hidden_trace, block_trace,
    smul_eq_mul]
  ring

private theorem thirdZ_form : thirdZ = Z ⊗ₖ (1 : Pair) := by
  rw [thirdZ, productTest, Matrix.one_kronecker_one, map_one]

private theorem thirdZ_trace : thirdZ.trace = 0 := by
  rw [thirdZ_form, Matrix.trace_kronecker]
  norm_num [Z, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private theorem block_Z_trace (bit : Fin 2) :
    (block bit * thirdZ).trace = if bit = 0 then 4 else -4 := by
  rw [block, thirdZ_form, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, mul_one]
  fin_cases bit <;> norm_num [Matrix.trace_one, P, Z, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Pi.single_apply]

private theorem hidden_Z_trace (bit : Fin 2) : (hidden bit * thirdZ).trace = 0 := by
  rw [hidden, thirdZ_form, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, mul_one, W_trace]
  ring

private theorem observation (c : ℝ) (bit : Fin 2) :
    (nextFrame c (witness bit) * thirdZ).trace =
      (if bit = 0 then c^2 else -c^2) / (2 + c^2) := by
  rw [nextFrame, witness_normalization, retained_square]
  simp only [Matrix.smul_mul, Matrix.add_mul, one_mul, Matrix.trace_smul, Matrix.trace_add,
    thirdZ_trace, hidden_Z_trace, smul_eq_mul, mul_zero, add_zero, zero_add, block_Z_trace]
  have hn : (2 + c^2) ≠ 0 := by nlinarith [sq_nonneg c]
  fin_cases bit <;> norm_num <;> field_simp <;> ring

/-- Two three-rebit density inputs in one product-statistics fiber separate after retention and squaring. -/
private theorem three_rebit_witness (c : ℝ) :
    (witness 0).PosSemidef ∧ (witness 1).PosSemidef ∧
    (witness 0).trace = 1 ∧ (witness 1).trace = 1 ∧
    (∀ bit, sameProductStatistics (witness bit) ((1 / 8 : ℝ) • (1 : Frame))) ∧
    (nextFrame c (witness 0) * thirdZ).trace - (nextFrame c (witness 1) * thirdZ).trace =
      2 * c^2 / (2 + c^2) := by
  refine ⟨witness_psd 0, witness_psd 1, witness_trace 0, witness_trace 1,
    witness_statistics_mixed, ?_⟩
  rw [observation, observation]
  norm_num
  rw [← sub_div]
  ring

private theorem P_symmetric (i : Fin 2) : (P i)ᵀ = P i := by
  simp [P]

private theorem productTest_coordinate (a b c : Fin 2) :
    productTest (P a) (P b) (P c) =
      diagonal (Pi.single (c, pairIndex (a,b)) 1) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  obtain ⟨⟨u,v⟩,huv⟩ := pairIndex.surjective j
  obtain ⟨⟨x,y⟩,hxy⟩ := pairIndex.surjective l
  subst j
  subst l
  change (P c i k) * ((P a ⊗ₖ P b) (pairIndex.symm (pairIndex (u,v)))
    (pairIndex.symm (pairIndex (x,y)))) = _
  simp only [Equiv.symm_apply_apply, kronecker_apply, P, Matrix.diagonal_apply,
    Prod.mk.injEq, Equiv.apply_eq_iff_eq, Pi.single_apply]
  split_ifs <;> simp_all

/-- At zero retention the update is determined by the initial product statistics. -/
private theorem zero_of_same_product_statistics {A B : Frame} (h : sameProductStatistics A B) :
    nextFrame 0 A = nextFrame 0 B := by
  have hd : A.diag = B.diag := by
    funext i
    obtain ⟨a,ha⟩ := pairIndex.surjective i.2
    have htest := h (P a.1) (P a.2) (P i.1) (P_symmetric _) (P_symmetric _) (P_symmetric _)
    rw [productTest_coordinate, ha] at htest
    have ht (M : Frame) :
        (M * diagonal (Pi.single (i.1,i.2) 1)).trace = M i i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Pi.single_apply]
    exact (ht A).symm.trans (htest.trans (ht B))
  have hr : retain 0 A = retain 0 B := by simp [retain, hd]
  simp only [nextFrame, normalization, hr]

abbrev Site := Fin 2
abbrev PairIndex := Site × Site
abbrev Joint := Matrix PairIndex PairIndex ℝ

private def flip : Local := !![0, 1; 1, 0]

private def hiddenPair : Joint := J ⊗ₖ J

private def productTrace (M : Joint) (A B : Local) : ℝ :=
  (M * (A ⊗ₖ B)).trace

private theorem flip_symmetric : flipᵀ = flip := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem product_kernel (M : Joint) (hM : Mᵀ = M)
    (h : ∀ A B : Local, Aᵀ = A → Bᵀ = B → productTrace M A B = 0) :
    M = M (0, 0) (1, 1) • hiddenPair := by
  have hsym (a b : PairIndex) : M b a = M a b :=
    congrFun (congrFun hM a) b
  have hdiag (r s : Site) : M (r, s) (r, s) = 0 := by
    have ht := h (P r) (P s)
      (P_symmetric r) (P_symmetric s)
    fin_cases r <;> fin_cases s <;>
      simpa [productTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, P,
        Matrix.kronecker_apply, Matrix.diagonal_apply, Pi.single_apply, Fin.isValue] using ht
  have hrow (r : Site) : M (r, 0) (r, 1) = 0 := by
    have ht := h (P r) flip (P_symmetric r) flip_symmetric
    fin_cases r <;>
      norm_num [productTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, P, flip,
        Matrix.kronecker_apply, Matrix.diagonal_apply, Pi.single_apply] at ht
    · change M (0, 0) (0, 1) = 0
      linarith only [ht, hsym (0, 0) (0, 1)]
    · change M (1, 0) (1, 1) = 0
      linarith only [ht, hsym (1, 0) (1, 1)]
  have hcol (s : Site) : M (0, s) (1, s) = 0 := by
    have ht := h flip (P s) flip_symmetric (P_symmetric s)
    fin_cases s <;>
      norm_num [productTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, P, flip,
        Matrix.kronecker_apply, Matrix.diagonal_apply, Pi.single_apply] at ht
    · change M (0, 0) (1, 0) = 0
      linarith only [ht, hsym (0, 0) (1, 0)]
    · change M (0, 1) (1, 1) = 0
      linarith only [ht, hsym (0, 1) (1, 1)]
  have hcross : M (0, 1) (1, 0) = -M (0, 0) (1, 1) := by
    have ht := h flip flip flip_symmetric flip_symmetric
    norm_num [productTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, flip, Matrix.kronecker_apply] at ht
    linarith only [ht, hsym (0, 0) (1, 1), hsym (0, 1) (1, 0)]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [hiddenPair, J, Matrix.kronecker_apply, hdiag, hrow, hcol, hcross,
      hsym (0, 0) (0, 1), hsym (0, 0) (1, 0), hsym (0, 0) (1, 1),
      hsym (0, 1) (1, 0), hsym (0, 1) (1, 1), hsym (1, 0) (1, 1)]

/-- Positivity on two states supported on opposite corners controls the hiddenPair coefficient. -/
private theorem hiddenPair_coefficient_abs_le_one (u : ℝ)
    (hu : ((1 : Joint) + u • hiddenPair).PosSemidef) :
    |u| ≤ 1 := by
  let plus : PairIndex → ℝ := fun i => if i = (0, 0) ∨ i = (1, 1) then 1 else 0
  let minus : PairIndex → ℝ := fun i => if i = (0, 0) then 1 else if i = (1, 1) then -1 else 0
  have hp := hu.dotProduct_mulVec_nonneg plus
  have hm := hu.dotProduct_mulVec_nonneg minus
  norm_num [plus, minus, hiddenPair, J, Matrix.kronecker_apply, Matrix.mulVec, dotProduct,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hp hm
  exact abs_le.2 ⟨by linarith only [hp], by linarith only [hm]⟩

/-- Bound the normalized third-site signal, allowing arbitrary cross-block energy. -/
private theorem normalized_signal_abs_le (c u v energy : ℝ) (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) (he : 0 ≤ energy) :
    |(c^2 * (u^2 - v^2)) / (2 + c^2 * (u^2 + v^2) + 32 * c^2 * energy)| ≤
      c^2 / (2 + c^2) := by
  have hcs : 0 ≤ c^2 := sq_nonneg c
  have hus : u^2 ≤ 1 := by
    have hu' := abs_le.mp hu
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu'.2) (by linarith only [hu'.1] : 0 ≤ 1 + u)]
  have hvs : v^2 ≤ 1 := by
    have hv' := abs_le.mp hv
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv'.2) (by linarith only [hv'.1] : 0 ≤ 1 + v)]
  have hdiff : |u^2 - v^2| ≤ 1 := abs_le.2
    ⟨by linarith only [hvs, sq_nonneg u], by linarith only [hus, sq_nonneg v]⟩
  have hsum : |u^2 - v^2| ≤ u^2 + v^2 := abs_le.2
    ⟨by linarith only [sq_nonneg u], by linarith only [sq_nonneg v]⟩
  have he' : 0 ≤ 32 * c^2 * energy := by positivity
  have hpos : 0 < 2 + c^2 * (u^2 + v^2) + 32 * c^2 * energy := by positivity
  have hcpos : 0 < 2 + c^2 := by positivity
  rw [abs_div, abs_mul, abs_of_nonneg hcs, abs_of_pos hpos]
  apply (div_le_div_iff₀ hpos hcpos).2
  calc
    c^2 * |u^2 - v^2| * (2 + c^2) = c^2 * (2 * |u^2 - v^2| + c^2 * |u^2 - v^2|) := by ring
    _ ≤ c^2 * (2 + c^2 * (u^2 + v^2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (by linarith only [hdiff]) (mul_le_mul_of_nonneg_left hsum hcs)) hcs
    _ ≤ c^2 * (2 + c^2 * (u^2 + v^2) + 32 * c^2 * energy) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he') hcs

private def sector (A : Frame) (bit : Site) : Joint :=
  A.submatrix (fun i => (bit, finProdFinEquiv i)) (fun i => (bit, finProdFinEquiv i))

private def energy (A : Frame) (left right : Site) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (A (left, i) (right, j))^2

private theorem eq_transposed {A : Frame} (hA : Aᵀ = A) (i j : Slot) : A j i = A i j :=
  congrFun (congrFun hA i) j

private theorem energy_comm {A : Frame} (hA : Aᵀ = A) (left right : Site) :
    energy A left right = energy A right left := by
  unfold energy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [eq_transposed hA]

private theorem sector_trace (A : Frame) (bit : Site) :
    (sector A bit).trace = ∑ i : Fin 4, A (bit, i) (bit, i) :=
  (finProdFinEquiv : PairIndex ≃ Fin 4).sum_comp (fun i => A (bit, i) (bit, i))

private theorem trace_block_square {A : Frame} (hA : Aᵀ = A) (bit : Site) :
    (sector (A * A) bit).trace = energy A bit 0 + energy A bit 1 := by
  rw [sector_trace]
  have hatom (i j : Slot) : A i j * A j i = (A i j)^2 := by
    rw [eq_transposed hA i j, pow_two]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hatom,
    Finset.sum_add_distrib, energy]

private theorem trace_split (A : Frame) :
    A.trace = (sector A 0).trace + (sector A 1).trace := by
  rw [sector_trace, sector_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem pack_sector (A : Frame) (bit : Site) :
    pack (sector A bit) = A.submatrix (fun i => (bit, i)) (fun i => (bit, i)) := by
  ext i j
  change A (bit, finProdFinEquiv ((finProdFinEquiv : PairIndex ≃ Fin 4).symm i))
    (bit, finProdFinEquiv ((finProdFinEquiv : PairIndex ≃ Fin 4).symm j)) = A (bit, i) (bit, j)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem project_read (A : Frame) (B C : Local) (bit : Site) :
    (A * productTest B C (P bit)).trace = productTrace (sector A bit) B C := by
  unfold productTrace
  rw [← pack_trace (sector A bit * (B ⊗ₖ C)), map_mul, pack_sector]
  simp only [productTest, P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply, Matrix.diagonal_apply, Pi.single_apply,
    Matrix.submatrix_apply]
  by_cases hz : bit = 0
  · subst bit
    norm_num [show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
  · have ho : bit = 1 := by
      apply Fin.ext
      have hlt := bit.isLt
      have hn : bit.val ≠ 0 := fun hz' => hz (Fin.ext hz')
      change bit.val = 1
      omega
    subst bit
    norm_num [show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]

private theorem sector_one (bit : Site) : sector (1 : Frame) bit = 1 := by
  apply Matrix.submatrix_one
  intro i j hij
  exact finProdFinEquiv.injective (congrArg Prod.snd hij)

private theorem sector_smul (x : ℝ) (A : Frame) (bit : Site) :
    sector (x • A) bit = x • sector A bit := rfl

private theorem product_trace_smul (x : ℝ) (A : Joint) (B C : Local) :
    productTrace (x • A) B C = x * productTrace A B C := by
  simp [productTrace, Matrix.trace_smul, smul_eq_mul]

private theorem product_trace_sub (A B : Joint) (C D : Local) :
    productTrace (A - B) C D = productTrace A C D - productTrace B C D := by
  simp [productTrace, Matrix.sub_mul, Matrix.trace_sub]

private theorem sector_transpose (A : Frame) (bit : Site) :
    (sector A bit)ᵀ = sector Aᵀ bit := rfl

private theorem sector_formula (A : Frame) (hPSD : A.PosSemidef)
    (hstats : sameProductStatistics A ((1/8 : ℝ) • (1 : Frame))) (bit : Site) :
    ∃ u : ℝ, |u| ≤ 1 ∧ sector A bit = (1/8 : ℝ) • (1 + u • hiddenPair) := by
  let M := (8 : ℝ) • sector A bit - 1
  have hA : Aᵀ = A := by
    ext i j
    exact (show star (A j i) = A i j from congrFun (congrFun hPSD.isHermitian.eq i) j)
  have hM : Mᵀ = M := by
    simp only [M, Matrix.transpose_sub, Matrix.transpose_smul, sector_transpose, hA,
      Matrix.transpose_one]
  have hproduct (B C : Local) (hB : Bᵀ = B) (hC : Cᵀ = C) :
      productTrace M B C = 0 := by
    have h := hstats B C (P bit) hB hC (P_symmetric bit)
    rw [project_read, project_read, sector_smul, sector_one, product_trace_smul] at h
    change productTrace ((8 : ℝ) • sector A bit - 1) B C = 0
    rw [product_trace_sub, product_trace_smul, h]
    ring
  let u := M (0,0) (1,1)
  have hk : M = u • hiddenPair := product_kernel M hM hproduct
  have hscaled : (8 : ℝ) • sector A bit = 1 + u • hiddenPair := by
    simpa only [add_comm] using sub_eq_iff_eq_add.mp hk
  have hs : ((8 : ℝ) • sector A bit).PosSemidef := by
    exact (hPSD.submatrix (fun i : PairIndex => (bit, finProdFinEquiv i))).smul (by norm_num)
  rw [hscaled] at hs
  refine ⟨u, hiddenPair_coefficient_abs_le_one u hs, ?_⟩
  rw [← hscaled, smul_smul]
  norm_num

private theorem hiddenPair_diagonal (i : PairIndex) : hiddenPair i i = 0 := by
  obtain ⟨a,b⟩ := i
  fin_cases a <;> fin_cases b <;> norm_num [hiddenPair, J, Matrix.kronecker_apply]

private theorem hiddenPair_trace : hiddenPair.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, hiddenPair_diagonal]

private theorem hiddenPair_square : hiddenPair * hiddenPair = 1 := by
  rw [hiddenPair, ← Matrix.mul_kronecker_mul]
  have h : J * J = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  rw [h, ← Matrix.one_kronecker_one]
  ext i j
  simp

private theorem sector_energy {A : Frame} (hA : Aᵀ = A) (bit : Site) :
    energy A bit bit = (sector A bit * sector A bit).trace := by
  have hmul (i j : Slot) : A i j * A j i = (A i j)^2 := by
    rw [eq_transposed hA i j, pow_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sector, Matrix.submatrix_apply,
    hmul, energy]
  rw [← (finProdFinEquiv : PairIndex ≃ Fin 4).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  exact ((finProdFinEquiv : PairIndex ≃ Fin 4).sum_comp
    (fun j => (A (bit, finProdFinEquiv i) (bit, j))^2)).symm

private theorem sector_standard_square (u : ℝ) :
    let B : Joint := (1/8 : ℝ) • (1 + u • hiddenPair)
    (B * B).trace = (1 + u^2) / 16 := by
  have hI : (1 : Joint).trace = 4 := by norm_num [Matrix.trace_one, Fintype.card_prod]
  dsimp only
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, one_mul,
    mul_one, hiddenPair_square, Matrix.trace_smul, Matrix.trace_add, hI, hiddenPair_trace, smul_eq_mul]
  ring

private theorem diagonal_of_sectors (A : Frame) (u : Site → ℝ)
    (hsector : ∀ bit, sector A bit = (1/8 : ℝ) • (1 + u bit • hiddenPair)) :
    Matrix.diagonal A.diag = (1/8 : ℝ) • (1 : Frame) := by
  have hdiag (i : Slot) : A i i = 1/8 := by
    obtain ⟨j, hj⟩ := (finProdFinEquiv : PairIndex ≃ Fin 4).surjective i.2
    have h := congrFun (congrFun (hsector i.1) j) j
    change A (i.1, finProdFinEquiv j) (i.1, finProdFinEquiv j) = _ at h
    rw [hj] at h
    simpa [hiddenPair_diagonal] using h
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.diag, hdiag]
  · simp [Matrix.diagonal, h]

private theorem retained_sector (A : Frame) (u : Site → ℝ)
    (hsector : ∀ bit, sector A bit = (1/8 : ℝ) • (1 + u bit • hiddenPair))
    (c : ℝ) (bit : Site) :
    sector (retain c A) bit = (1/8 : ℝ) • (1 + (c * u bit) • hiddenPair) := by
  rw [retain, diagonal_of_sectors A u hsector]
  change c • sector A bit + (1-c) • sector ((1/8 : ℝ) • (1 : Frame)) bit = _
  rw [hsector, sector_smul, sector_one]
  module

private theorem thirdZ_diagonal :
    thirdZ = diagonal (fun i : Slot => if i.1 = 0 then 1 else -1) := by
  have hZ : (!![1, 0; 0, -1] : Local) = diagonal (fun i : Site => if i = 0 then 1 else -1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]
  change productTest 1 1 (!![1, 0; 0, -1] : Local) = _
  rw [hZ, productTest, Matrix.one_kronecker_one, map_one, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal]
  simp

private theorem readout_difference (A : Frame) :
    (A * thirdZ).trace = (sector A 0).trace - (sector A 1).trace := by
  rw [thirdZ_diagonal, sector_trace, sector_trace]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Fintype.sum_prod_type,
    Fin.sum_univ_two, sub_eq_add_neg, Finset.sum_neg_distrib]

private theorem observe_with_cross_energy (A : Frame) (hA : Aᵀ = A)
    (c : ℝ) (u : Site → ℝ)
    (hsector : ∀ bit, sector A bit = (1/8 : ℝ) • (1 + u bit • hiddenPair)) :
    (nextFrame c A * thirdZ).trace =
      (c^2 * (u 0 ^ 2 - u 1 ^ 2)) /
        (2 + c^2 * (u 0 ^ 2 + u 1 ^ 2) + 32 * c^2 * energy A 0 1) := by
  let R := retain c A
  have hR : Rᵀ = R := by
    change (retain c A)ᵀ = retain c A
    rw [retain, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hA]
    simp
  have hD (bit : Site) : energy R bit bit = (1 + (c * u bit)^2) / 16 := by
    rw [sector_energy hR, retained_sector A u hsector]
    exact sector_standard_square (c * u bit)
  have hC : energy R 0 1 = c^2 * energy A 0 1 := by
    have hentry (i j : Fin 4) : R (0,i) (1,j) = c * A (0,i) (1,j) := by
      have hne : ((0 : Site), i) ≠ ((1 : Site), j) := by
        intro h
        exact Fin.zero_ne_one (congrArg Prod.fst h)
      simp [R, retain, hne]
    unfold energy
    simp_rw [hentry, mul_pow, ← Finset.mul_sum]
  have h0 := trace_block_square hR 0
  have h1 := trace_block_square hR 1
  rw [hD, hC] at h0
  rw [hD, energy_comm hR 1 0, hC] at h1
  have ht : normalization c A =
      (2 + c^2 * (u 0^2 + u 1^2) + 32 * c^2 * energy A 0 1) / 16 := by
    change (R * R).trace = _
    rw [trace_split, h0, h1]
    ring
  have ho : ((R * R) * thirdZ).trace = c^2 * (u 0^2 - u 1^2) / 16 := by
    rw [readout_difference, h0, h1]
    ring
  change (((normalization c A)⁻¹ • (R * R)) * thirdZ).trace = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ho, ht]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
  ring

private theorem full_fiber_bound (c : ℝ) (A : Frame) (hPSD : A.PosSemidef)
    (hstats : sameProductStatistics A ((1/8 : ℝ) • (1 : Frame))) :
    |(nextFrame c A * thirdZ).trace| ≤ c^2 / (2 + c^2) := by
  choose u hu using fun bit => sector_formula A hPSD hstats bit
  have hA : Aᵀ = A := by
    ext i j
    exact (show star (A j i) = A i j from congrFun (congrFun hPSD.isHermitian.eq i) j)
  rw [observe_with_cross_energy A hA c u (fun bit => (hu bit).2)]
  exact normalized_signal_abs_le c _ _ _ (hu 0).1 (hu 1).1
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (A (0,i) (1,j)))))

theorem sharp_third_Z_tomography_diameter (c : ℝ) :
    let readout := fun A : Frame => (nextFrame c A * thirdZ).trace
    let fiber := fun A : Frame => A.PosSemidef ∧ A.trace = 1 ∧
      sameProductStatistics A ((1/8 : ℝ) • (1 : Frame))
    (∀ A, fiber A → |readout A| ≤ c^2/(2+c^2)) ∧
    (∃ A B, fiber A ∧ fiber B ∧ readout A - readout B = 2*c^2/(2+c^2)) := by
  refine ⟨fun A h => full_fiber_bound c A h.1 h.2.2, ?_⟩
  obtain ⟨h0, h1, ht0, ht1, hf, hg⟩ := three_rebit_witness c
  exact ⟨witness 0, witness 1,
    ⟨h0, ht0, hf 0⟩, ⟨h1, ht1, hf 1⟩, hg⟩

/-- Real local product statistics determine every next density frame exactly at zero retention. -/
theorem nextFrame_factors_iff_zero (c : ℝ) :
    let update := fun A : Frame => nextFrame c A
    (∀ A B : Frame, A.PosSemidef → A.trace = 1 → B.PosSemidef → B.trace = 1 →
      sameProductStatistics A B → update A = update B) ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨hA, hB, htA, htB, hstats, hgap⟩ := three_rebit_witness c
    have hsame : sameProductStatistics (witness 0) (witness 1) := by
      intro A B C hAs hBs hCs
      exact (hstats 0 A B C hAs hBs hCs).trans (hstats 1 A B C hAs hBs hCs).symm
    have heq := h (witness 0) (witness 1) hA htA hB htB hsame
    change nextFrame c (witness 0) = nextFrame c (witness 1) at heq
    rw [heq, sub_self] at hgap
    have hden : 2 + c^2 ≠ 0 := ne_of_gt (by positivity)
    have hc : c^2 = 0 := by
      have hnum := (div_eq_zero_iff.mp hgap.symm).resolve_right hden
      linarith only [hnum]
    by_contra hne
    exact pow_ne_zero 2 hne hc
  · rintro rfl A B _ _ _ _ h
    exact zero_of_same_product_statistics h

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography
