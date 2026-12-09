/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/SupportProjection
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/SupportProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational projection onto the support compresses the eight parent blocks. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GramRelations
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralLimit
import D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def columnProjector (A : Matrix I J ℚ) : Matrix I I ℚ :=
  A * (Aᵀ * A)⁻¹ * Aᵀ

omit [DecidableEq I] in
private theorem column_projector_fixes (A : Matrix I J ℚ) (h : (Aᵀ * A).det ≠ 0) :
    columnProjector A * A = A := by
  rw [columnProjector, Matrix.mul_assoc (A * (Aᵀ * A)⁻¹) Aᵀ A]
  exact nonsing_inv_mul_cancel_right (Aᵀ * A) A (isUnit_iff_ne_zero.mpr h)

omit [DecidableEq I] in
private theorem column_projector_symmetric (A : Matrix I J ℚ) :
    (columnProjector A)ᵀ = columnProjector A := by
  simp [columnProjector, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

private theorem column_projector_idempotent (A : Matrix I J ℚ) (h : (Aᵀ * A).det ≠ 0) :
    (columnProjector A)^2 = columnProjector A := by
  rw [pow_two]
  conv_lhs =>
    arg 2
    unfold columnProjector
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, column_projector_fixes A h]
  rfl

omit [DecidableEq I] in
private theorem column_projector_rank (A : Matrix I J ℚ) (h : (Aᵀ * A).det ≠ 0) :
    (columnProjector A).rank = A.rank := by
  apply le_antisymm
  · unfold columnProjector
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  · conv_lhs => rw [← column_projector_fixes A h]
    exact Matrix.rank_mul_le_left _ _

private theorem rational_support_projection_of_columns
    (Y : Matrix I I ℚ) (symmetric : Yᵀ = Y)
    (A : Matrix I J ℚ) (C : Matrix J I ℚ)
    (covered : Y = A * C) (independent : (Aᵀ * A).det ≠ 0) :
    ∃ P : Matrix I I ℚ, Pᵀ = P ∧ P^2 = P ∧
      P*Y = Y ∧ Y*P = Y ∧ P.rank = A.rank := by
  let P := columnProjector A
  have hP : Pᵀ = P := column_projector_symmetric A
  have fixed : P*Y = Y := by
    rw [covered, ← Matrix.mul_assoc, column_projector_fixes A independent]
  have rightFixed : Y*P = Y := by
    have transposed := congrArg Matrix.transpose fixed
    rwa [Matrix.transpose_mul, hP, symmetric] at transposed
  exact ⟨P, hP, column_projector_idempotent A independent, fixed, rightFixed,
    column_projector_rank A independent⟩

theorem rational_support_projection (Y : Matrix I I ℚ) (symmetric : Yᵀ = Y) :
    ∃ P : Matrix I I ℚ, Pᵀ = P ∧ P^2 = P ∧ P*Y = Y ∧ Y*P = Y ∧
      P.rank = Y.rank := by
  let V := Submodule.span ℚ (Set.range Y.col)
  let b := Module.finBasis ℚ V
  let J := Fin (Module.finrank ℚ V)
  let col (j : I) : V := ⟨Y.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let A : Matrix I J ℚ := fun i j => (b j).val i
  let C : Matrix J I ℚ := fun j i => b.repr (col i) j
  have covered : Y = A*C := by
    ext i j
    rw [Matrix.mul_apply]
    let eval : V →ₗ[ℚ] ℚ := (LinearMap.proj i).comp V.subtype
    have h := congrArg eval (b.sum_repr (col j))
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    simpa only [A, C, col, eval, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply, Matrix.col_apply, mul_comm] using h.symm
  have independent : Function.Injective A.mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    change LinearIndependent ℚ ((V.subtype : V →ₗ[ℚ] I → ℚ) ∘ b)
    exact b.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  have invertible : (Aᵀ*A).det ≠ 0 := by
    intro zero
    obtain ⟨v, nonzero, kernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Aᵀ*A)).2 zero
    apply nonzero
    apply independent
    rw [Matrix.mulVec_zero]
    have member : v ∈ LinearMap.ker (Aᵀ*A).mulVecLin := kernel
    rw [Matrix.ker_mulVecLin_transpose_mul_self] at member
    exact member
  obtain ⟨P, hP, idem, left, right, rank⟩ :=
    rational_support_projection_of_columns Y symmetric A C covered invertible
  refine ⟨P, hP, idem, left, right, rank.trans ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols Y]
  change A.rank = Module.finrank ℚ V
  simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card, J, Fintype.card_fin] using
    (LinearMap.finrank_range_of_inj (f := A.mulVecLin) independent)

private theorem support_regularization_det {K : Type*} [Field K]
    (Y P : Matrix I I K) (idem : P^2 = P)
    (left : P*Y = Y) (right : Y*P = Y)
    (rk : P.rank = Y.rank) : (Y+1-P).det ≠ 0 := by
  have leKer : LinearMap.ker P.mulVecLin ≤ LinearMap.ker Y.mulVecLin := by
    intro x h
    change P *ᵥ x = 0 at h
    change Y *ᵥ x = 0
    calc
      Y *ᵥ x = (Y*P) *ᵥ x := by rw [right]
      _ = Y *ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h, Matrix.mulVec_zero]
  have yr := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  have pr := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  change Module.finrank K _ + _ = _ at yr pr
  have ranks : Module.finrank K Y.mulVecLin.range = Module.finrank K P.mulVecLin.range := rk.symm
  have kerRanks : Module.finrank K (LinearMap.ker P.mulVecLin) =
      Module.finrank K (LinearMap.ker Y.mulVecLin) := by omega
  have eqKer := Submodule.eq_of_le_of_finrank_eq leKer kerRanks
  intro zero
  obtain ⟨x, nonzero, kernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Y+1-P)).2 zero
  have yi : Y *ᵥ x = 0 := by
    have h : P * (Y+1-P) = Y := by
      rw [mul_sub, mul_add, left, mul_one, ← pow_two, idem]
      abel
    rw [← h, ← Matrix.mulVec_mulVec, kernel, Matrix.mulVec_zero]
  have kerY : x ∈ LinearMap.ker Y.mulVecLin := yi
  rw [← eqKer] at kerY
  change P *ᵥ x = 0 at kerY
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, yi, kerY, Matrix.one_mulVec, zero_add, sub_zero] at kernel
  exact nonzero kernel

theorem support_inverse {K : Type*} [Field K]
    (Y P : Matrix I I K) (idem : P^2 = P)
    (left : P*Y = Y) (right : Y*P = Y) (rk : P.rank = Y.rank) :
    ∃ Q : Matrix I I K, Q*Y = P ∧ Y*Q = P := by
  let M := Y+1-P
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (support_regularization_det Y P idem left right rk)
  have mp : M * P = Y := by
    dsimp [M]
    rw [sub_mul, add_mul, right, one_mul, ← pow_two, idem]
    abel
  have pm : P * M = Y := by
    dsimp [M]
    rw [mul_sub, mul_add, left, mul_one, ← pow_two, idem]
    abel
  refine ⟨P * M⁻¹, ?_, ?_⟩
  · rw [← mp, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ unit, ← pow_two, idem]
  · rw [← Matrix.mul_assoc, right, ← pm, Matrix.mul_nonsing_inv_cancel_right _ _ unit]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
open D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity (zero_trace_mul_eq_zero)

open private projection_law from
  D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralLimit
open private trace_hermitian_product_real from
  D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private theorem tetra_pair_projection (i : Fin 4) :
    pairSum tetraProjection i = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [pairSum, tetraProjection, bloch, tetraDir, sign] <;> ring

private theorem tetra_plus_projection :
    plusSum tetraProjection = (2 : ℝ) • 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [plusSum, tetraProjection, bloch, tetraDir, tetra, sign,
      Matrix.one_apply, Fin.sum_univ_four, Complex.real_smul] <;> ring

private theorem sum_gram_factor {H K : Type*} [Fintype K]
    (B : Matrix (CellLabel × H) K ℂ) [Fintype H] :
    (∑ a : CellLabel, gramFactor B a) = Bᴴ * B := by
  ext x y
  simp only [Matrix.sum_apply, gramFactor, Matrix.mul_apply, blockFactor,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  simp only [Fintype.sum_prod_type, id_eq]

private theorem tetra_gram_recovery {H : Type*} {d : ℕ} [Fintype H]
    (B : Matrix (CellLabel × H) (Fin d) ℂ)
    (hB : densityReading (B*Bᴴ) = parameterTable 0) :
    (∀ i, pairSum (gramFactor B) i = (1/4 : ℝ) • (Bᴴ*B)) ∧
    plusSum (gramFactor B) = (1/2 : ℝ) • (Bᴴ*B) ∧
    (∀ i, gramFactor B (i,false) * gramFactor B (i,true) = 0) := by
  let Y := B*Bᴴ
  let E := (Y*Y).trace.re
  have herm : Y.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
  have eNonneg : 0 ≤ E := by
    have energy := (Matrix.posSemidef_self_mul_conjTranspose Y).trace_nonneg
    rw [herm.eq] at energy
    exact (Complex.nonneg_iff.mp energy).1
  have ePos : 0 < E := by
    apply lt_of_le_of_ne eNonneg
    intro h
    have eq := congrFun₂ hB (0,false) (0,false)
    change frobeniusSquare (block Y (0,false) (0,false)) / E = _ at eq
    norm_num [← h, parameterTable] at eq
  let r := Real.sqrt (E/32)
  have rSq : r^2 = E/32 := Real.sq_sqrt (by positivity)
  have rPos : 0 < r := Real.sqrt_pos.2 (by positivity)
  let C : CellLabel → Matrix (Fin 2) (Fin 2) ℂ := fun a => r • tetraProjection a
  have pairC (i : Fin 4) : pairSum C i = r • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change r • tetraProjection (i,false) + r • tetraProjection (i,true) = _
    rw [← smul_add]
    exact congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => r • X) (tetra_pair_projection i)
  have plusC : plusSum C = (2 : ℝ) • pairSum C 0 := by
    rw [pairC]
    change (∑ i : Fin 4, r • tetraProjection (i,false)) = _
    rw [← Finset.smul_sum]
    change r • plusSum tetraProjection = _
    rw [tetra_plus_projection, smul_comm]
  have nonzeroC : pairSum C 0 ≠ 0 := by
    rw [pairC]
    exact smul_ne_zero rPos.ne' one_ne_zero
  have hermC (a : CellLabel) : (C a).IsHermitian :=
    (bloch_posSemidef _ _ _ (dir_unit a)).smul rPos.le |>.isHermitian
  have gram (a b : CellLabel) :
      trace (gramFactor B a * gramFactor B b) = trace (C a * C b) := by
    have actual := congrFun₂ hB a b
    change frobeniusSquare (block Y a b) / E = _ at actual
    have cross := (div_eq_iff ePos.ne').1 actual
    rw [trace_hermitian_product_real (gramFactor_positive B a).isHermitian
      (gramFactor_positive B b).isHermitian, ← block_gram_trace, cross]
    change _ = trace ((r • tetraProjection a) * (r • tetraProjection b))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      projection_law]
    simp only [Complex.real_smul, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    calc
      _ = (r^2) * (32 * parameterTable 0 a b) := by rw [rSq]; ring
      _ = _ := by ring
  obtain ⟨same, plus, _⟩ := transport_pair_relations (gramFactor B) C 2
    (fun a => (gramFactor_positive B a).isHermitian) hermC gram
    (fun i => (pairC i).trans (pairC 0).symm) plusC nonzeroC
  have allB : Bᴴ*B = (4 : ℝ) • pairSum (gramFactor B) 0 := by
    rw [← sum_gram_factor B, Fintype.sum_prod_type]
    have collect : ∑ i : Fin 4, ∑ b : Bool, gramFactor B (i,b) =
        ∑ i : Fin 4, pairSum (gramFactor B) i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [pairSum, add_comm]
    rw [collect]
    simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_cast
  have totalPair : pairSum (gramFactor B) 0 = (1/4 : ℝ) • (Bᴴ*B) := by
    rw [allB, smul_smul, show (1/4 : ℝ)*4 = 1 by norm_num, one_smul]
  refine ⟨fun i => (same i).trans totalPair, ?_, ?_⟩
  · rw [plus, totalPair, smul_smul]
    norm_num
  · intro i
    apply zero_trace_mul_eq_zero (gramFactor B (i,false)) (gramFactor B (i,true))
      (gramFactor_positive B (i,false)) (gramFactor_positive B (i,true))
    rw [gram]
    change trace ((r • tetraProjection (i,false)) * (r • tetraProjection (i,true))) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, projection_law]
    simp [parameterTable]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [Fintype H] [DecidableEq H] {d : ℕ}

def parentSelector (a : CellLabel) : Matrix (CellLabel × H) (CellLabel × H) ℂ :=
  diagonal fun i => if i.1 = a then 1 else 0

private theorem selector_gram (B : Matrix (CellLabel × H) (Fin d) ℂ) (a : CellLabel) :
    Bᴴ * (parentSelector a * B) = gramFactor B a := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, gramFactor, Matrix.mul_apply]
  simp_rw [parentSelector, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
    blockFactor, Matrix.submatrix_apply, id_eq]
  calc
    _ = ∑ i : CellLabel, if i = a then (∑ h : H, star (B (i,h) x) * B (i,h) y) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = a <;> simp [h]
    _ = _ := by simp

private theorem sandwiched_gram (B : Matrix (CellLabel × H) (Fin d) ℂ) (a : CellLabel) :
    (B*Bᴴ)*parentSelector a*(B*Bᴴ) = B * gramFactor B a * Bᴴ := by
  rw [← selector_gram B a]
  simp only [Matrix.mul_assoc]

theorem tetra_unscaled_support_relations (B : Matrix (CellLabel × H) (Fin d) ℂ)
    (hB : densityReading (B*Bᴴ) = parameterTable 0) :
    let Y := B*Bᴴ
    (∀ i : Fin 4, Y*(parentSelector (i,false) + parentSelector (i,true))*Y =
      (1/4 : ℝ) • (Y*Y)) ∧
    (∀ a : CellLabel, Commute (Y*parentSelector a*Y) Y) ∧
    (∀ i : Fin 4, Y*parentSelector (i,false)*Y*parentSelector (i,true)*Y = 0) ∧
    (∑ i : Fin 4, Y*parentSelector (i,false)*Y) = (1/2 : ℝ) • (Y*Y) := by
  dsimp
  let Y := B*Bᴴ
  let F := gramFactor B
  let T := Bᴴ*B
  obtain ⟨pair, plus, orth⟩ := tetra_gram_recovery B hB
  have pair' (i : Fin 4) : F (i,false) + F (i,true) = (1/4 : ℝ) • T := pair i
  have orth' (i : Fin 4) : F (i,true) * F (i,false) = 0 := by
    have h := congrArg Matrix.conjTranspose (orth i)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
      (gramFactor_positive B (i,false)).isHermitian.eq,
      (gramFactor_positive B (i,true)).isHermitian.eq] using h
  have Tfour (i : Fin 4) : T = (4 : ℝ) • (F (i,false) + F (i,true)) := by
    rw [pair', smul_smul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [Matrix.mul_add, Matrix.add_mul, sandwiched_gram, sandwiched_gram]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    change B * (F (i,false) + F (i,true)) * Bᴴ = _
    rw [pair', Matrix.mul_smul, Matrix.smul_mul]
    simp only [T, Matrix.mul_assoc]
  · rintro ⟨i, sign⟩
    rw [sandwiched_gram]
    have orth'' : F (i,false) * F (i,true) = 0 := orth i
    have commutes : F (i,sign) * T = T * F (i,sign) := by
      rw [Tfour i, Matrix.mul_smul, Matrix.smul_mul]
      cases sign <;> simp [mul_add, add_mul, orth'', orth' i]
    unfold Commute SemiconjBy
    calc
      _ = B * (F (i,sign)*T) * Bᴴ := by simp only [T, Matrix.mul_assoc, F]
      _ = B * (T*F (i,sign)) * Bᴴ := by rw [commutes]
      _ = _ := by simp only [T, Matrix.mul_assoc, F]
  · intro i
    calc
      _ = B * (F (i,false) * F (i,true)) * Bᴴ := by
        simp only [F, ← selector_gram, Matrix.mul_assoc]
      _ = _ := by
        change B * (gramFactor B (i,false) * gramFactor B (i,true)) * Bᴴ = _
        rw [orth, Matrix.mul_zero, Matrix.zero_mul]
  · simp_rw [sandwiched_gram]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    change B*plusSum F*Bᴴ = _
    rw [plus, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped ComplexOrder ComplexConjugate
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [Fintype H] [DecidableEq H] {d : ℕ}

private theorem parent_pair_rank (i : Fin 4) :
    (parentSelector (H := H) (i,false) + parentSelector (i,true)).rank = 2 * Fintype.card H := by
  classical
  let f : CellLabel × H → ℂ := fun x =>
    (if x.1 = (i,false) then 1 else 0) + (if x.1 = (i,true) then 1 else 0)
  unfold parentSelector
  rw [Matrix.diagonal_add]
  change (diagonal f).rank = _
  rw [Matrix.rank_diagonal]
  have selected (a : CellLabel × H) : f a ≠ 0 ↔ a.1.1 = i := by
    rcases a with ⟨⟨j,b⟩,h⟩
    cases b <;> by_cases same : j = i <;> simp [f, same]
  let e : {a // f a ≠ 0} ≃ Bool × H :=
    { toFun := fun a => (a.val.1.2,a.val.2)
      invFun := fun a => ⟨((i,a.1),a.2), (selected _).2 rfl⟩
      left_inv := by
        rintro ⟨⟨⟨j,b⟩,h⟩, hf⟩
        have same : j = i := (selected ((j,b),h)).1 hf
        subst j
        rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]

private theorem tetra_support_rank (B : Matrix (CellLabel × H) (Fin d) ℂ)
    (hB : densityReading (B*Bᴴ) = parameterTable 0) :
    (B*Bᴴ).rank ≤ 2 * Fintype.card H := by
  let Y := B*Bᴴ
  let D := parentSelector (H := H) (0,false) + parentSelector (0,true)
  obtain ⟨pair, _, _, _⟩ := tetra_unscaled_support_relations B hB
  have eq : Y*D*Y = ((1/4 : ℂ) • (Y*Y)) := by
    have h := pair 0
    change Y*D*Y = (1/4 : ℝ) • (Y*Y) at h
    rw [h]
    ext i j
    simp [Complex.real_smul, smul_eq_mul]
  have hY : Y.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
  have rYY : (Y*Y).rank = Y.rank := by
    simpa only [hY.eq] using Matrix.rank_conjTranspose_mul_self Y
  have scaledRank : (((1/4 : ℂ)) • (Y*Y)).rank = Y.rank := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1/4 : ℂ) ≠ 0)), rYY]
  change Y.rank ≤ _
  rw [← scaledRank, ← eq]
  exact (Matrix.rank_mul_le_left _ _).trans <|
    (Matrix.rank_mul_le_right _ _).trans_eq (parent_pair_rank (H := H) 0)

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

section
variable {R : Type*} [Ring R]

private theorem compression_linear_relation (Y P Q D₁ D₂ : R)
    (inverseLeft : Q*Y = P) (inverseRight : Y*Q = P)
    (relation : Y*D₁*Y = Y*D₂*Y) :
    P*D₁*P = P*D₂*P := by
  calc
    _ = (Q*Y)*D₁*(Y*Q) := by rw [inverseLeft, inverseRight]
    _ = Q*(Y*D₁*Y)*Q := by noncomm_ring
    _ = Q*(Y*D₂*Y)*Q := by rw [relation]
    _ = (Q*Y)*D₂*(Y*Q) := by noncomm_ring
    _ = _ := by rw [inverseLeft, inverseRight]

private theorem compression_commutes (Y P Q D : R)
    (supportedLeft : P*Y = Y) (supportedRight : Y*P = Y)
    (inverseLeft : Q*Y = P) (inverseRight : Y*Q = P)
    (commutation : (Y*D*Y)*Y = Y*(Y*D*Y)) :
    Commute (P*D*P) Y := by
  show (P*D*P)*Y = Y*(P*D*P)
  calc
    _ = P*D*Y := by rw [mul_assoc, supportedLeft]
    _ = Q*((Y*D*Y)*Y)*Q := by
      rw [← inverseLeft]
      calc
        _ = (Q*Y)*D*(Y*(Y*Q)) := by rw [inverseRight, supportedRight]
        _ = _ := by noncomm_ring
    _ = Q*(Y*(Y*D*Y))*Q := by rw [commutation]
    _ = Y*(P*D*P) := by
      calc
        _ = ((Q*Y)*Y)*D*(Y*Q) := by noncomm_ring
        _ = (Y*D)*P := by rw [inverseLeft, inverseRight, supportedLeft]
        _ = (Y*P)*D*P := by rw [supportedRight]
        _ = _ := by noncomm_ring

private theorem compression_orthogonal (Y P Q D₁ D₂ : R)
    (idem : P*P = P) (supportedLeft : P*Y = Y) (supportedRight : Y*P = Y)
    (inverseLeft : Q*Y = P) (inverseRight : Y*Q = P)
    (commutes : Commute (P*D₂*P) Y)
    (orthogonal : Y*D₁*Y*D₂*Y = 0) :
    (P*D₁*P)*(P*D₂*P) = 0 := by
  have multiplied : P*D₁*Y*D₂*P = 0 := by
    calc
      _ = (Q*Y)*D₁*Y*D₂*(Y*Q) := by rw [inverseLeft, inverseRight]
      _ = Q*(Y*D₁*Y*D₂*Y)*Q := by noncomm_ring
      _ = 0 := by rw [orthogonal, mul_zero, zero_mul]
  have onSupport : (P*D₁*P)*(P*D₂*P)*Y = 0 := by
    calc
      _ = (P*D₁*P)*((P*D₂*P)*Y) := by rw [mul_assoc]
      _ = (P*D₁*P)*(Y*(P*D₂*P)) := by rw [commutes.eq]
      _ = (P*D₁)*((P*Y)*P)*D₂*P := by noncomm_ring
      _ = _ := by rw [supportedLeft, supportedRight, multiplied]
  calc
    _ = (P*D₁*P)*((P*D₂)*(P*P)) := by rw [idem]
    _ = ((P*D₁*P)*(P*D₂*P))*P := by noncomm_ring
    _ = ((P*D₁*P)*(P*D₂*P))*(Y*Q) :=
      congrArg (fun x => ((P*D₁*P)*(P*D₂*P))*x) inverseRight.symm
    _ = _ := by rw [← mul_assoc, onSupport, zero_mul]

end

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped BigOperators ComplexConjugate
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [Fintype H] [DecidableEq H] {d : ℕ}

theorem compressed_tetrahedral_projectors
    (B : Matrix (CellLabel × H) (Fin d) ℂ)
    (P Q : Matrix (CellLabel × H) (CellLabel × H) ℂ)
    (hB : densityReading (B*Bᴴ) = parameterTable 0)
    (idem : P*P = P) (hP : P.IsHermitian)
    (supportedL : P*(B*Bᴴ) = B*Bᴴ) (supportedR : (B*Bᴴ)*P = B*Bᴴ)
    (hQleft : Q*(B*Bᴴ) = P) (hQright : (B*Bᴴ)*Q = P) :
    let E := fun a : CellLabel => (4 : ℝ) • (P*parentSelector a*P)
    (∀ a, (E a).IsHermitian ∧ (E a)^2 = E a ∧ Commute (E a) (B*Bᴴ)) ∧
    (∀ i : Fin 4, E (i,false) + E (i,true) = P) ∧
    (∑ i : Fin 4, E (i,false)) = (2 : ℝ) • P := by
  dsimp only
  let Y := B*Bᴴ
  let X := fun a : CellLabel => P*parentSelector a*P
  let E := fun a : CellLabel => (4 : ℝ) • X a
  obtain ⟨pair, comm, orth, plus⟩ := tetra_unscaled_support_relations B hB
  have hermX (a : CellLabel) : (X a).IsHermitian := by
    have selectorHermitian : (parentSelector (H := H) a)ᴴ = parentSelector a := by
      unfold parentSelector
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      by_cases h : i.1 = a <;> simp [h]
    unfold X Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq,
      selectorHermitian, Matrix.mul_assoc]
  have commuteX (a : CellLabel) : Commute (X a) Y :=
    compression_commutes Y P Q _ supportedL supportedR hQleft hQright (comm a).eq
  have orthX (i : Fin 4) : X (i,false) * X (i,true) = 0 :=
    compression_orthogonal Y P Q _ _ idem supportedL supportedR hQleft hQright
      (commuteX (i,true)) (orth i)
  have orthX' (i : Fin 4) : X (i,true) * X (i,false) = 0 := by
    have h := congrArg Matrix.conjTranspose (orthX i)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, (hermX (i,true)).eq,
      (hermX (i,false)).eq] using h
  have compress (t : ℝ) : Q*(t • (Y*Y))*Q = t • P := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      _ = (Q*Y)*(Y*Q) := by noncomm_ring
      _ = _ := by rw [hQleft, hQright, idem]
  have transfer (a : CellLabel) : X a = Q*(Y*parentSelector a*Y)*Q := by
    calc
      _ = (Q*Y)*parentSelector a*(Y*Q) := by rw [hQleft,hQright]
      _ = _ := by noncomm_ring
  have pairX (i : Fin 4) : E (i,false) + E (i,true) = P := by
    change 4 • X (i,false) + (4 : ℝ) • X (i,true) = P
    rw [← smul_add, transfer, transfer, ← Matrix.add_mul, ← Matrix.mul_add,
      ← Matrix.add_mul, ← Matrix.mul_add, pair, compress, smul_smul]
    norm_num
  have supported (a : CellLabel) : E a * P = E a := by
    change ((4 : ℝ) • (P*parentSelector a*P))*P = _
    rw [Matrix.smul_mul, Matrix.mul_assoc, idem]
  have idemE (i : Fin 4) : E (i,false)^2 = E (i,false) ∧ E (i,true)^2 = E (i,true) := by
    have forward : E (i,false) * E (i,true) = 0 := by
      change ((4 : ℝ) • X (i,false)) * ((4 : ℝ) • X (i,true)) = 0
      simp [orthX]
    have backward : E (i,true) * E (i,false) = 0 := by
      change ((4 : ℝ) • X (i,true)) * ((4 : ℝ) • X (i,false)) = 0
      simp [orthX']
    constructor
    · calc
        _ = E (i,false) * (E (i,false) + E (i,true)) := by rw [mul_add, forward, add_zero, pow_two]
        _ = _ := by rw [pairX, supported]
    · calc
        _ = E (i,true) * (E (i,false) + E (i,true)) := by rw [mul_add, backward, zero_add, pow_two]
        _ = _ := by rw [pairX, supported]
  refine ⟨?_, pairX, ?_⟩
  · rintro ⟨i,b⟩
    refine ⟨(hermX (i,b)).smul (show IsSelfAdjoint (4 : ℝ) from rfl), ?_, ?_⟩
    · cases b
      · exact (idemE i).1
      · exact (idemE i).2
    · show ((4 : ℝ) • X (i,b)) * Y = Y * ((4 : ℝ) • X (i,b))
      rw [Matrix.smul_mul, Matrix.mul_smul, (commuteX (i,b)).eq]
  · change (∑ i : Fin 4, (4 : ℝ) • X (i,false)) = _
    simp_rw [transfer]
    rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, plus, compress, smul_smul]
    norm_num

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped BigOperators ComplexConjugate
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [Fintype H] [DecidableEq H] {d : ℕ}

theorem tetra_weighted_pairing
    (B : Matrix (CellLabel × H) (Fin d) ℂ)
    (P : Matrix (CellLabel × H) (CellLabel × H) ℂ)
    (hB : densityReading (B*Bᴴ) = parameterTable 0)
    (supportedL : P*(B*Bᴴ) = B*Bᴴ) (supportedR : (B*Bᴴ)*P = B*Bᴴ)
    (E : CellLabel → Matrix (CellLabel × H) (CellLabel × H) ℂ)
    (compressed : ∀ a, E a = (4 : ℝ) • (P*parentSelector a*P))
    (comm : ∀ a, Commute (E a) (B*Bᴴ))
    (a b : CellLabel) :
    let Y := B*Bᴴ
    (trace (Y*Y*E a*E b)).re = 16 * (trace (Y*Y)).re * parameterTable 0 a b := by
  dsimp only
  let Y := B*Bᴴ
  let D := parentSelector (H := H)
  have norm : frobeniusSquare (block Y a b) = parameterTable 0 a b * (trace (Y*Y)).re := by
    have measure := congrFun₂ hB a b
    change frobeniusSquare (block Y a b) / (trace (Y*Y)).re = _ at measure
    have en : (trace (Y*Y)).re ≠ 0 := by
      intro zero
      have base := congrFun₂ hB (0,false) (0,false)
      change frobeniusSquare (block Y (0,false) (0,false)) / (trace (Y*Y)).re = _ at base
      rw [zero, div_zero] at base
      norm_num [parameterTable] at base
    exact (div_eq_iff en).1 measure
  have Eleft (d : CellLabel) : Y*E d = (4 : ℝ) • (Y*D d*P) := by
    rw [compressed, Matrix.mul_smul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, supportedR]
  have factor (d : CellLabel) : gramFactor B d = Bᴴ*(D d*B) := (selector_gram B d).symm
  have cyclic : trace (Y*D a*Y*D b) = trace (gramFactor B a * gramFactor B b) := by
    rw [factor, factor]
    calc
      _ = trace (B * (Bᴴ * (D a * (B * (Bᴴ * D b))))) := by simp only [Y, Matrix.mul_assoc]
      _ = trace ((Bᴴ * (D a * (B * (Bᴴ * D b)))) * B) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  calc
    _ = (trace ((Y * E a)*(Y * E b))).re := by
      congr 2
      calc
        Y*Y*E a*E b = (Y*(Y*E a))*E b := by noncomm_ring
        _ = (Y*(E a*Y))*E b := by rw [(comm a).eq]
        _ = _ := by noncomm_ring
    _ = 16 * (trace (Y*D a*Y*D b)).re := by
      rw [Eleft, Eleft, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      change (4 * 4) * (trace ((Y*D a*P)*(Y*D b*P))).re = _
      have move : (Y*D a*P)*(Y*D b*P) = (Y*D a*Y*D b)*P := by
        calc
          _ = (Y*D a)*(P*Y)*D b*P := by noncomm_ring
          _ = _ := by rw [supportedL]
      have traceDrop : trace ((Y*D a*Y*D b)*P) = trace (Y*D a*Y*D b) := by
        calc
          _ = trace (P*(Y*D a*Y*D b)) := Matrix.trace_mul_comm _ _
          _ = trace ((P*Y)*D a*Y*D b) := by noncomm_ring
          _ = _ := by rw [show P*Y=Y from supportedL]
      rw [move, traceDrop]
      norm_num
    _ = _ := by
      rw [cyclic, ← block_gram_trace]
      change 16 * frobeniusSquare (block Y a b) = _
      rw [norm]
      ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end
