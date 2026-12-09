/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/GramFactors
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/GramFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Squared blocks of a joint matrix are trace pairings of positive Gram factors with the prescribed child rank. -/

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

variable {I H K : Type*} [Fintype I] [Fintype H] [Fintype K]

def block (Y : Matrix (I × H) (I × H) ℂ) (i j : I) : Matrix H H ℂ :=
  Y.submatrix (fun a => (i,a)) (fun b => (j,b))

def blockFactor (B : Matrix (I × H) K ℂ) (i : I) : Matrix H K ℂ :=
  B.submatrix (fun a => (i,a)) id

noncomputable def frobeniusSquare {A C : Type*} [Fintype A] [Fintype C] (M : Matrix A C ℂ) : ℝ :=
  ∑ a, ∑ c, Complex.normSq (M a c)

theorem frobenius_trace {A C : Type*} [Fintype A] [Fintype C] (M : Matrix A C ℂ) :
    (trace (M * Mᴴ)).re = frobeniusSquare M := by
  unfold trace frobeniusSquare
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  change (M a c * conj (M a c)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re]

omit [Fintype I] [Fintype H] in
private theorem block_sandwich (B : Matrix (I × H) K ℂ) (i j : I) :
    block (B*Bᴴ) i j = blockFactor B i * (blockFactor B j)ᴴ := by
  ext a b
  simp [block, blockFactor, Matrix.mul_apply, Matrix.conjTranspose_apply]

noncomputable def gramFactor (B : Matrix (I × H) K ℂ) (i : I) : Matrix K K ℂ :=
  (blockFactor B i)ᴴ * blockFactor B i

omit [Fintype I] in
theorem gramFactor_positive (B : Matrix (I × H) K ℂ) (i : I) :
    (gramFactor B i).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

omit [Fintype I] in
theorem gramFactor_rank (B : Matrix (I × H) K ℂ) (i : I) :
    (gramFactor B i).rank ≤ Fintype.card H := by
  classical
  rw [gramFactor, Matrix.rank_conjTranspose_mul_self]
  exact Matrix.rank_le_card_height _

omit [Fintype I] in
/-- The squared Frobenius norm of every cross block is the trace pairing
of the two retained Gram factors. -/
theorem block_gram_trace (B : Matrix (I × H) K ℂ) (i j : I) :
    frobeniusSquare (block (B*Bᴴ) i j) =
      (trace (gramFactor B i * gramFactor B j)).re := by
  rw [block_sandwich, ← frobenius_trace, gramFactor, gramFactor]
  congr 1
  let A := blockFactor B i
  let D := blockFactor B j
  change trace ((A*Dᴴ)*(A*Dᴴ)ᴴ) = trace ((Aᴴ*A)*(Dᴴ*D))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    trace ((A*Dᴴ)*(D*Aᴴ)) = trace (A*((Dᴴ*D)*Aᴴ)) := by simp [Matrix.mul_assoc]
    _ = trace (((Dᴴ*D)*Aᴴ)*A) := trace_mul_comm _ _
    _ = trace ((Dᴴ*D)*(Aᴴ*A)) := by rw [Matrix.mul_assoc]
    _ = trace ((Aᴴ*A)*(Dᴴ*D)) := trace_mul_comm _ _

theorem squared_blocks_total (Y : Matrix (I × H) (I × H) ℂ) :
    (∑ i, ∑ j, frobeniusSquare (block Y i j)) = frobeniusSquare Y := by
  simp only [frobeniusSquare,block,Matrix.submatrix_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- Stacking square-root factors and measuring their squared blocks preserves
every trace pairing and puts their total into the density-matrix normalizer. -/
theorem total_gram_trace (B : Matrix (I × H) K ℂ) :
    (∑ i, ∑ j, (trace (gramFactor B i * gramFactor B j)).re) = frobeniusSquare (B*Bᴴ) := by
  simp_rw [← block_gram_trace]
  exact squared_blocks_total _

end D5.S3.Quantum.AURICOmega.RetainedChildReadout

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

variable {K H : Type*} [Fintype K] [Fintype H]

/-- A positive semidefinite Gram matrix of rank at most the available
number of child levels has a factor with that number of rows. -/
theorem factor_at_rank (G : Matrix K K ℂ) (psd : G.PosSemidef)
    (capacity : G.rank ≤ Fintype.card H) :
    ∃ B : Matrix H K ℂ, Bᴴ * B = G := by
  classical
  let herm := psd.isHermitian
  let eVal := herm.eigenvalues
  let U : Matrix K K ℂ := herm.eigenvectorUnitary
  let support := {i : K // eVal i ≠ 0}
  have rank_support : Fintype.card support = G.rank := herm.rank_eq_card_non_zero_eigs.symm
  obtain ⟨insertion⟩ := (Function.Embedding.nonempty_iff_card_le).2 (rank_support.trans_le capacity)
  let E : Matrix H K ℂ := fun a i =>
    if eligible : eVal i ≠ 0 then
      if a = insertion ⟨i,eligible⟩ then ((Real.sqrt (eVal i) : ℝ) : ℂ) else 0
    else 0
  have row (a : H) (i : K) (hi : eVal i ≠ 0) :
      E a i = if a = insertion ⟨i,hi⟩ then (Real.sqrt (eVal i) : ℂ) else 0 := by
    unfold E
    rw [dite_eq_left hi]
  have omitted (a : H) (i : K) (hi : eVal i = 0) : E a i = 0 := by
    unfold E
    rw [dite_eq_right (not_not.mpr hi)]
  have diag : Eᴴ * E = Matrix.diagonal (fun i => (eVal i : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ a, star (E a i) * E a j) = _
    by_cases same : i = j
    · subst j
      rw [diagonal_apply_eq]
      by_cases eligible : eVal i ≠ 0
      · calc
          _ = ∑ a, if a = insertion ⟨i,eligible⟩ then (eVal i : ℂ) else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            rw [row a i eligible]
            by_cases at_i : a = insertion ⟨i,eligible⟩
            · simp only [ite_eq_left at_i]
              change conj (Real.sqrt (eVal i) : ℂ) * (Real.sqrt (eVal i) : ℂ) = _
              rw [Complex.conj_ofReal]
              exact_mod_cast Real.mul_self_sqrt (psd.eigenvalues_nonneg i)
            · simp only [ite_eq_right at_i, star_zero, zero_mul]
          _ = _ := by simp
      · have z : eVal i = 0 := not_not.mp eligible
        simp only [omitted _ _ z, star_zero, zero_mul, Finset.sum_const_zero, z, Complex.ofReal_zero]
    · rw [diagonal_apply_ne _ same]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hi : eVal i ≠ 0
      · by_cases hj : eVal j ≠ 0
        · have distinct : insertion ⟨i,hi⟩ ≠ insertion ⟨j,hj⟩ := by
            intro eq
            exact same (congrArg Subtype.val (insertion.injective eq))
          rw [row a i hi, row a j hj]
          by_cases at_i : a = insertion ⟨i,hi⟩
          · have at_j : a ≠ insertion ⟨j,hj⟩ := at_i.trans_ne distinct
            rw [ite_eq_right at_j, mul_zero]
          · rw [ite_eq_right at_i, star_zero, zero_mul]
        · rw [omitted a j (not_not.mp hj), mul_zero]
      · rw [omitted a i (not_not.mp hi), star_zero, zero_mul]
  refine ⟨E*Uᴴ,?_⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_assoc U,
    diag]
  have spec := herm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at spec
  exact spec.symm

end D5.S3.Quantum.AURICOmega.RetainedChildReadout

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

variable {I H : Type*} [Fintype I] [Fintype H]

omit [Fintype I] [Fintype H] in
private theorem blockFactor_stack {K : Type*} (F : I → Matrix H K ℂ) (i : I) :
    blockFactor (fun (v : I × H) k => F v.1 v.2 k) i = F i := by
  ext a k
  rfl

/-- Arbitrary common-size positive Gram factors satisfying the individual
ranks can be replaced by factors of the full parent-child size. -/
theorem compress_gram {K : Type*} [Fintype K] (G : I → Matrix K K ℂ)
    (positive : ∀ i, (G i).PosSemidef) (rank_bound : ∀ i, (G i).rank ≤ Fintype.card H) :
    ∃ G' : I → Matrix (I × H) (I × H) ℂ,
      (∀ i, (G' i).PosSemidef) ∧ (∀ i, (G' i).rank ≤ Fintype.card H) ∧
      ∀ i j, (trace (G' i * G' j)).re = (trace (G i * G j)).re := by
  classical
  choose F hF using fun i => factor_at_rank (H := H) (G i) (positive i) (rank_bound i)
  let B : Matrix (I × H) K ℂ := fun v k => F v.1 v.2 k
  let Y := B * Bᴴ
  have hY : Y.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  obtain ⟨C,hC⟩ := factor_at_rank (H := I × H) Y hY (Matrix.rank_le_card_height Y)
  let D := Cᴴ
  have dY : D*Dᴴ = Y := by dsimp [D]; simpa using hC
  have g_eq (i : I) : gramFactor B i = G i := by
    change (blockFactor B i)ᴴ * blockFactor B i = G i
    change ((blockFactor (fun (v : I × H) k => F v.1 v.2 k) i)ᴴ) *
      blockFactor (fun (v : I × H) k => F v.1 v.2 k) i = G i
    rw [blockFactor_stack F i]
    exact hF i
  refine ⟨gramFactor D, gramFactor_positive D, gramFactor_rank D, fun i j => ?_⟩
  rw [← block_gram_trace D, dY, show Y = B*Bᴴ by rfl, block_gram_trace B, g_eq i, g_eq j]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout
