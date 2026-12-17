/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/RankTwoAxisObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/RankTwoAxisObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rank-two axis would force a forbidden rational norm ratio. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.Axes
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.FullAxisObstruction
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.SupportProjection
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Trace

section

open scoped InnerProductSpace Function
open Module.End

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev AxisOp (H : Type*) [AddCommGroup H] [Module ℝ H] := H →ₗ[ℝ] H

def axisFamily (A B C T : AxisOp H) : Fin 4 → AxisOp H := ![A^2,B^2,C^2,T]

def jointAxisSpace (A B C T : AxisOp H) (s : Fin 4 → ℝ) : Submodule ℝ H :=
  ⨅ i, eigenspace (axisFamily A B C T i) (s i)

private theorem square_commute_right {A B : AxisOp H} (h : A*B+B*A = 0) :
    Commute A (B^2) := by
  exact (anticommute_square_commutes B A (by rwa [add_comm])).symm

private theorem axis_squares_commute (A B C T : AxisOp H)
    (ab : A*B+B*A=0) (ac : A*C+C*A=0) (bc : B*C+C*B=0)
    (ta : Commute T A) (tb : Commute T B) (tc : Commute T C) :
    Pairwise (Commute on axisFamily A B C T) := by
  have ab' := (anticommute_square_commutes A B ab).pow_right 2
  have ac' := (anticommute_square_commutes A C ac).pow_right 2
  have bc' := (anticommute_square_commutes B C bc).pow_right 2
  have ta' := ta.pow_right 2
  have tb' := tb.pow_right 2
  have tc' := tc.pow_right 2
  intro i j diff
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (diff rfl).elim
    | exact ab'
    | exact ab'.symm
    | exact ac'
    | exact ac'.symm
    | exact bc'
    | exact bc'.symm
    | exact ta'
    | exact ta'.symm
    | exact tb'
    | exact tb'.symm
    | exact tc'
    | exact tc'.symm

theorem axis_preserves_joint_space [FiniteDimensional ℝ H] (A B C T : AxisOp H)
    (ab : A*B+B*A=0) (ac : A*C+C*A=0) (ta : Commute T A)
    (s : Fin 4 → ℝ) :
    ∀ x ∈ jointAxisSpace A B C T s, A x ∈ jointAxisSpace A B C T s := by
  apply joint_eigenspace_invariant
  intro i
  fin_cases i
  · exact Commute.pow_right rfl 2
  · exact square_commute_right ab
  · exact square_commute_right ac
  · exact ta.symm

private theorem vanishes_at_zero_square (A : AxisOp H) (symm : A.IsSymmetric)
    (x : H) (h : A (A x) = 0) : A x = 0 := by
  have pair := symm (A x) x
  rw [h,inner_zero_left] at pair
  exact inner_self_eq_zero.mp pair.symm

/-- If every joint axis space misses at least one axis, their triple product
vanishes on the full space. This passes to every common invariant subspace. -/
theorem triple_vanishes_without_full_axis [FiniteDimensional ℝ H] (A B C T : AxisOp H)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hC : C.IsSymmetric) (hT : T.IsSymmetric)
    (ab : A*B+B*A=0) (ac : A*C+C*A=0) (bc : B*C+C*B=0)
    (ta : Commute T A) (tb : Commute T B) (tc : Commute T C)
    (noFull : ∀ s, s 0 ≠ 0 → s 1 ≠ 0 → s 2 ≠ 0 → jointAxisSpace A B C T s = ⊥) :
    A*B*C = 0 := by
  have symmetric (i : Fin 4) : (axisFamily A B C T i).IsSymmetric := by
    fin_cases i
    · exact hA.pow 2
    · exact hB.pow 2
    · exact hC.pow 2
    · exact hT
  have covered : (⨆ s, jointAxisSpace A B C T s) = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute symmetric
      (axis_squares_commute A B C T ab ac bc ta tb tc)
  have preservingB (s : Fin 4 → ℝ) :
      ∀ x ∈ jointAxisSpace A B C T s, B x ∈ jointAxisSpace A B C T s := by
    apply joint_eigenspace_invariant
    intro i
    fin_cases i
    · exact (anticommute_square_commutes A B ab).symm
    · exact Commute.pow_right rfl 2
    · exact square_commute_right bc
    · exact tb.symm
  have preservingC (s : Fin 4 → ℝ) :
      ∀ x ∈ jointAxisSpace A B C T s, C x ∈ jointAxisSpace A B C T s := by
    apply joint_eigenspace_invariant
    intro i
    fin_cases i
    · exact (anticommute_square_commutes A C ac).symm
    · exact (anticommute_square_commutes B C bc).symm
    · exact Commute.pow_right rfl 2
    · exact tc.symm
  have inKer (s : Fin 4 → ℝ) : jointAxisSpace A B C T s ≤ LinearMap.ker (A*B*C) := by
    intro x hx
    change A (B (C x)) = 0
    have eig (i : Fin 4) (y : H) (hy : y ∈ jointAxisSpace A B C T s) :
        axisFamily A B C T i y = s i • y := by
      change y ∈ (⨅ j, eigenspace (axisFamily A B C T j) (s j)) at hy
      rw [Submodule.mem_iInf] at hy
      exact mem_eigenspace_iff.mp (hy i)
    by_cases a : s 0 = 0
    · have e := eig 0 (B (C x)) (preservingB s _ (preservingC s _ hx))
      change A (A (B (C x))) = _ at e
      rw [a,zero_smul] at e
      exact vanishes_at_zero_square A hA _ e
    · by_cases b : s 1 = 0
      · have e := eig 1 (C x) (preservingC s _ hx)
        change B (B (C x)) = _ at e
        rw [b,zero_smul] at e
        rw [vanishes_at_zero_square B hB _ e, map_zero]
      · by_cases c : s 2 = 0
        · have e := eig 2 x hx
          change C (C x) = _ at e
          rw [c,zero_smul] at e
          rw [vanishes_at_zero_square C hC _ e, map_zero,map_zero]
        · rw [noFull s a b c, Submodule.mem_bot] at hx
          rw [hx,map_zero,map_zero,map_zero]
  have topLe : (⊤ : Submodule ℝ H) ≤ LinearMap.ker (A*B*C) := by
    rw [← covered]
    exact iSup_le inKer
  exact LinearMap.ker_eq_top.mp (top_unique topLe)

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open scoped InnerProductSpace
open Module.End

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem comp_rank_lower (X Y : V →ₗ[K] V) :
    Module.finrank K (LinearMap.range X) + Module.finrank K (LinearMap.range Y) ≤
      Module.finrank K V + Module.finrank K (LinearMap.range (X*Y)) := by
  let R := X.domRestrict Y.range
  have range_eq : R.range = (X*Y).range := by
    ext x
    constructor
    · rintro ⟨⟨v,z,hz⟩,e⟩
      refine ⟨z,?_⟩
      change X v = x at e
      change X (Y z) = x
      rwa [hz]
    · rintro ⟨z,rfl⟩
      exact ⟨⟨Y z,z,rfl⟩, rfl⟩
  let kernelMap : R.ker →ₗ[K] X.ker :=
    (Y.range.subtype.comp R.ker.subtype).codRestrict X.ker (fun v => v.property)
  have inj : Function.Injective kernelMap := by
    intro u v e
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : X.ker => (w : V)) e
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have rx := X.finrank_range_add_finrank_ker
  have rr := R.finrank_range_add_finrank_ker
  rw [range_eq] at rr
  omega

private theorem triple_zero_rank_bound (A B C : V →ₗ[K] V) (zero : A*B*C = 0) :
    Module.finrank K A.range + Module.finrank K B.range + Module.finrank K C.range ≤
      2 * Module.finrank K V := by
  have ab := comp_rank_lower A B
  have abc := comp_rank_lower (A*B) C
  rw [zero, LinearMap.range_zero, finrank_bot] at abc
  omega

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private theorem endomorphism_dim_one_trace_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (dimension : Module.finrank ℝ W = 1) (M : W →ₗ[ℝ] W)
    (tr : LinearMap.trace ℝ W M = 0) : M = 0 := by
  let b := Module.finBasisOfFinrankEq ℝ W dimension
  apply (LinearMap.toMatrix b b).injective
  rw [map_zero]
  rw [LinearMap.trace_eq_matrix_trace ℝ b] at tr
  simp only [Matrix.trace, Fin.sum_univ_one] at tr
  ext i j
  fin_cases i
  fin_cases j
  exact tr

private theorem symmetric_trace_zero_rank_lower (A : AxisOp H) (symm : A.IsSymmetric)
    (tr : LinearMap.trace ℝ H A = 0) (nonzero : A ≠ 0) : 2 ≤ Module.finrank ℝ A.range := by
  by_contra! small
  have positive : 0 < Module.finrank ℝ A.range := by
    have nz : ¬ ∀ x, A x = 0 := fun hz => nonzero (LinearMap.ext hz)
    obtain ⟨x,hx⟩ := not_forall.mp nz
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨A.rangeRestrict x, fun e => hx (congrArg Subtype.val e)⟩
  have exactOne : Module.finrank ℝ A.range = 1 := by omega
  let R := A.rangeRestrict.comp A.range.subtype
  have trR : LinearMap.trace ℝ A.range R = 0 := by
    change LinearMap.trace ℝ A.range (A.rangeRestrict.comp A.range.subtype) = 0
    rw [LinearMap.trace_comp_comm']
    exact tr
  have null := endomorphism_dim_one_trace_zero exactOne R trR
  apply nonzero
  ext x
  have sq : A (A x) = 0 := congrArg Subtype.val (DFunLike.congr_fun null (A.rangeRestrict x))
  exact vanishes_at_zero_square A symm x sq

theorem weighted_zero_rank_lower (A T : AxisOp H) (hA : A.IsSymmetric) (hT : T.IsSymmetric)
    (tc : Commute T A) (tInj : Function.Injective T)
    (mean : LinearMap.trace ℝ H (T^2*A) = 0) (nonzero : A ≠ 0) :
    2 ≤ Module.finrank ℝ A.range := by
  have commute : T^2*A = A*T^2 := (tc.pow_left 2).eq
  have tsurj : Function.Surjective ((T^2 : AxisOp H) : H → H) := by
    have tSurj := LinearMap.injective_iff_surjective.mp tInj
    exact tSurj.comp tSurj
  have range_eq : LinearMap.range (T^2*A) = A.range := by
    rw [commute]
    exact LinearMap.range_comp_of_range_eq_top A (LinearMap.range_eq_top.mpr tsurj)
  have symmetric : (T^2*A).IsSymmetric := by
    intro x y
    change ⟪(T^2 : AxisOp H) (A x), y⟫_ℝ = ⟪x, (T^2*A) y⟫_ℝ
    rw [(hT.pow 2) (A x) y, hA, ← Module.End.mul_apply, ← commute]
  rw [← range_eq]
  apply symmetric_trace_zero_rank_lower _ symmetric mean
  intro zero
  apply nonzero
  exact LinearMap.range_eq_bot.mp (range_eq.symm.trans (by rw [zero, LinearMap.range_zero]))

theorem rank_two_axis_of_triple_zero (A B C : AxisOp H)
    (a : 2 ≤ Module.finrank ℝ A.range) (b : 2 ≤ Module.finrank ℝ B.range)
    (c : 2 ≤ Module.finrank ℝ C.range)
    (capacity : Module.finrank ℝ H ≤ 4) (zero : A*B*C = 0) :
    Module.finrank ℝ A.range = 2 ∨ Module.finrank ℝ B.range = 2 ∨
      Module.finrank ℝ C.range = 2 := by
  have sumBound := triple_zero_rank_bound A B C zero
  omega

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open scoped InnerProductSpace

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private theorem rank_two_axis_overlap_bound (A E F T : AxisOp H)
    (symm : A.IsSymmetric) (eIdem : E*E = E) (fIdem : F*F = F)
    (pair : A = E+F-1)
    (preserve : ∀ x ∈ A.range, E x ∈ A.range)
    (rankA : Module.finrank ℝ A.range = 2)
    (mean : LinearMap.trace ℝ H (T^2*A) = 0)
    (sqMoment : LinearMap.trace ℝ H (T^2*A^2) ≠ 0) :
    Module.finrank ℝ (E*A).range ≤ 1 := by
  have inclusion : (E*A).range ≤ A.range := by
    rintro _ ⟨v,rfl⟩
    exact preserve _ ⟨v,rfl⟩
  by_contra! high
  have equality : (E*A).range = A.range := by
    apply Submodule.eq_of_le_of_finrank_le inclusion
    omega
  have eActs : E*A = A := by
    ext x
    obtain ⟨v,hv⟩ := equality.ge (show A x ∈ A.range from ⟨x,rfl⟩)
    have left : E (A x) = A x := by
      change E (A v) = A x at hv
      rw [← hv]
      exact DFunLike.congr_fun eIdem (A v)
    exact left
  have fActs : F*A = A^2 := by
    calc
      _ = (E+F-1)*A := by rw [sub_mul,add_mul,one_mul,eActs]; abel
      _ = A^2 := by rw [← pair,pow_two]
  have cube : A*A*A = A*A := by
    have eq := congrArg (fun X : AxisOp H => X*A) fIdem
    rw [mul_assoc, fActs, pow_two, ← mul_assoc, fActs, pow_two] at eq
    exact eq
  have aIdem : A^2 = A := by
    ext x
    change A (A x) = A x
    suffices diff : A (A x - x) = 0 by
      simpa only [pow_two, map_sub, sub_eq_zero] using diff
    apply vanishes_at_zero_square A symm
    have eval : A (A (A x)) = A (A x) := DFunLike.congr_fun cube x
    simp only [map_sub, eval, sub_self]
  exact sqMoment (by rw [aIdem,mean])

omit [FiniteDimensional ℝ H] in
private theorem axis_range_preserved_by_anticommute (A B : AxisOp H) (anti : A*B+B*A=0) :
    ∀ x ∈ A.range, B x ∈ A.range := by
  rintro _ ⟨v,rfl⟩
  refine ⟨-B v,?_⟩
  have relation : A (B v) + B (A v) = 0 := DFunLike.congr_fun anti v
  rw [map_neg]
  exact neg_eq_iff_add_eq_zero.mpr relation

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rational_rank_eq_real_rank (M : Matrix ι ι ℚ) :
    (realMatrix M).rank = M.rank := by
  obtain ⟨V,U,e,hV,hU,normal⟩ := Matrix.exists_rank_normal_form M
  have hVR := Matrix.isUnit_iff_isUnit_det _ |>.mp (hV.map realMatrix)
  have hUR := Matrix.isUnit_iff_isUnit_det _ |>.mp (hU.map realMatrix)
  have lifted : realMatrix V * realMatrix M * realMatrix U =
      ((fromBlocks 1 0 0 0 : Matrix _ _ ℝ).submatrix e e) := by
    rw [← map_mul, ← map_mul,normal]
    ext i j
    change ((fromBlocks 1 0 0 0 (e i) (e j) : ℚ) : ℝ) =
      fromBlocks 1 0 0 0 (e i) (e j)
    cases ei : e i <;> cases ej : e j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    split_ifs <;> norm_num
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det (realMatrix V) _ hVR,
    ← Matrix.rank_mul_eq_left_of_isUnit_det (realMatrix U) _ hUR, lifted]
  rw [Matrix.rank_submatrix, ← Matrix.diagonal_one, ← Matrix.diagonal_zero,
    Matrix.fromBlocks_diagonal, Matrix.rank_diagonal]
  let n := M.rank
  let m := Fintype.card ι - M.rank
  let takeLeft : {i : Fin n ⊕ Fin m // (Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) i) ≠ 0} ≃ Fin n :=
    { toFun := fun i => match i with
      | ⟨Sum.inl j,_⟩ => j
      | ⟨Sum.inr _,hj⟩ => (hj rfl).elim
      invFun := fun j => ⟨Sum.inl j,one_ne_zero⟩
      left_inv := by
        rintro ⟨i,hi⟩
        cases i with
        | inl j => rfl
        | inr j => exact (hi rfl).elim
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr takeLeft).trans (Fintype.card_fin n)

private theorem restricted_rational_rank (P M : Matrix ι ι ℚ) (pm : P*M=M) (mp : M*P=M) :
    Module.finrank ℝ (LinearMap.range (realOnSupport P M pm)) = M.rank := by
  have range_eq :
      (LinearMap.range (realOnSupport P M pm)).map (realSupport P).subtype =
      (realEnd M).range := by
    ext x
    constructor
    · rintro ⟨y,⟨v,rfl⟩,rfl⟩
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      refine ⟨realOnSupport P M pm ⟨realEnd P v,⟨v,rfl⟩⟩,⟨_,rfl⟩,?_⟩
      change realEnd M (realEnd P v) = realEnd M v
      exact DFunLike.congr_fun (by rw [← realEnd_mul,mp] : realEnd M * realEnd P = realEnd M) v
  calc
    _ = Module.finrank ℝ ((LinearMap.range (realOnSupport P M pm)).map (realSupport P).subtype) :=
      (Submodule.equivMapOfInjective _ (realSupport P).subtype_injective _).finrank_eq
    _ = Module.finrank ℝ (LinearMap.range (realEnd M)) := by rw [range_eq]
    _ = (realMatrix M).rank := (Matrix.rank_eq_finrank_range_toLin (realMatrix M)
      (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis).symm
    _ = M.rank := rational_rank_eq_real_rank M

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem rational_eigenvector_from_rank_one (Y R : Matrix ι ι ℚ)
    (commutes : Commute Y R) (rank : R.rank = 1) :
    ∃ (v : ι → ℚ) (t : ℚ), v ≠ 0 ∧ v ∈ R.mulVecLin.range ∧ Y *ᵥ v = t • v := by
  let W := R.mulVecLin.range
  have hW : Module.finrank ℚ W = 1 := rank
  obtain ⟨v,hv,spans⟩ := finrank_eq_one_iff'.mp hW
  have stable : Y *ᵥ (v : ι → ℚ) ∈ W := by
    obtain ⟨w,hw⟩ := v.property
    refine ⟨Y *ᵥ w,?_⟩
    change R *ᵥ w = (v : ι → ℚ) at hw
    change R *ᵥ (Y *ᵥ w) = Y *ᵥ (v : ι → ℚ)
    rw [Matrix.mulVec_mulVec,commutes.eq.symm, ← Matrix.mulVec_mulVec, hw]
  obtain ⟨t,ht⟩ := spans ⟨Y *ᵥ (v : ι → ℚ),stable⟩
  exact ⟨v,t,fun e => hv (Subtype.ext e),v.property,(congrArg Subtype.val ht).symm⟩

private theorem diagonal_block_has_rational_eigenvalue (C : Matrix (Fin 2) ι ℚ)
    (Y E R : Matrix ι ι ℚ) (cg : Cᵀ*C = (1/4 : ℚ) • E) (er : E*R = R)
    (yr : Commute Y R) (rank : R.rank = 1) :
    ∃ (w : Fin 2 → ℚ) (t : ℚ), w ≠ 0 ∧ (C*Y*Cᵀ) *ᵥ w = t • w := by
  obtain ⟨v,t,nonzero,member,eigen⟩ := rational_eigenvector_from_rank_one Y R yr rank
  have eActs : E *ᵥ v = v := by
    obtain ⟨u,hu⟩ := member
    change R *ᵥ u = v at hu
    rw [← hu, Matrix.mulVec_mulVec,er]
  have gram : (Cᵀ*C) *ᵥ v = (1/4 : ℚ) • v := by
    rw [cg, Matrix.smul_mulVec, eActs]
  refine ⟨C *ᵥ v, t/4, fun e => ?_, ?_⟩
  · have zero : (Cᵀ*C) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec,e,Matrix.mulVec_zero]
    rw [gram, smul_eq_zero] at zero
    exact (zero.resolve_left (by norm_num)) |> nonzero
  · calc
      _ = C *ᵥ (Y *ᵥ ((Cᵀ*C) *ᵥ v)) := by
        simp only [Matrix.mulVec_mulVec]
        rw [Matrix.mul_assoc C Y Cᵀ, Matrix.mul_assoc C (Y*Cᵀ) C, Matrix.mul_assoc Y Cᵀ C]
      _ = _ := by
        simp only [gram, Matrix.mulVec_smul, eigen, smul_smul]
        rw [show (1/4 : ℚ)*t = t/4 by ring]

private theorem symmetric_two_diagonal_norm_of_rational_eigenvalue (K : Matrix (Fin 2) (Fin 2) ℚ)
    (symm : Kᵀ = K) (w : Fin 2 → ℚ) (t : ℚ) (nonzero : w ≠ 0) (eigen : K *ᵥ w = t • w) :
    K 0 0^2 + K 0 1^2 + K 1 0^2 + K 1 1^2 = t^2 + (K 0 0 + K 1 1 - t)^2 := by
  have n : (K - t • (1 : Matrix (Fin 2) (Fin 2) ℚ)) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,eigen,sub_self]
  have detZero : (K - t • (1 : Matrix (Fin 2) (Fin 2) ℚ)).det = 0 := by
    by_contra hd
    exact nonzero ((Matrix.mulVec_injective_of_det_ne_zero hd) (n.trans (Matrix.mulVec_zero _).symm))
  rw [Matrix.det_fin_two] at detZero
  norm_num [Matrix.one_apply, Matrix.smul_apply] at detZero
  have off : K 1 0 = K 0 1 := congrFun₂ symm 0 1
  rw [off] at detZero ⊢
  linear_combination -2 * detZero

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped ComplexOrder
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

noncomputable abbrev RationalTetraRead :
    TetraJoint (Fin 2) ℚ →+* TetraJoint (Fin 2) ℂ := (Rat.castHom ℂ).mapMatrix

def rationalBlockEnergy (X : Matrix (Fin 2) (Fin 2) ℚ) : ℚ :=
  X 0 0^2 + X 0 1^2 + X 1 0^2 + X 1 1^2

private theorem tetra_complex_block_energy (Y : TetraJoint (Fin 2) ℚ) (a b : CellLabel) :
    frobeniusSquare (block (RationalTetraRead Y) a b) =
      ((rationalBlockEnergy (Y.submatrix (fun h => (a,h)) (fun h => (b,h))) : ℚ) : ℝ) := by
  simp only [frobeniusSquare, block, Matrix.submatrix_apply, Fin.sum_univ_two, rationalBlockEnergy]
  change (Complex.normSq ((Y (a,0) (b,0) : ℚ) : ℂ) +
      Complex.normSq ((Y (a,0) (b,1) : ℚ) : ℂ)) +
      (Complex.normSq ((Y (a,1) (b,0) : ℚ) : ℂ) +
      Complex.normSq ((Y (a,1) (b,1) : ℚ) : ℂ)) = _
  simp [Complex.normSq_apply, sq]
  ring

private theorem tetra_block_ratio (Y : TetraJoint (Fin 2) ℚ)
    (read : densityReading (RationalTetraRead Y) = parameterTable 0)
    (i : Fin 4) (hi : i ≠ 0) :
    let a : CellLabel := (0,false)
    let b : CellLabel := (i,false)
    let L := Y.submatrix (fun h => (a,h)) (fun h => (b,h))
    let K := Y.submatrix (fun h => (a,h)) (fun h => (a,h))
    rationalBlockEnergy L = rationalBlockEnergy K / 3 ∧ rationalBlockEnergy L ≠ 0 := by
  dsimp only
  let a : CellLabel := (0,false)
  let b : CellLabel := (i,false)
  let K := Y.submatrix (fun h => (a,h)) (fun h => (a,h))
  let L := Y.submatrix (fun h => (a,h)) (fun h => (b,h))
  let d := (trace (RationalTetraRead Y * RationalTetraRead Y)).re
  have dAA : ((rationalBlockEnergy K : ℚ) : ℝ) / d = (1/32 : ℝ) := by
    have eq := congrFun₂ read a a
    rw [densityReading, tetra_complex_block_energy] at eq
    norm_num [a, K, d, parameterTable] at eq ⊢
    exact eq
  have dAB : ((rationalBlockEnergy L : ℚ) : ℝ) / d = (1/96 : ℝ) := by
    have eq := congrFun₂ read a b
    rw [densityReading, tetra_complex_block_energy] at eq
    norm_num [a, b, L, d, parameterTable, Ne.symm hi] at eq ⊢
    exact eq
  have dn : d ≠ 0 := by
    rintro eq
    rw [eq,div_zero] at dAB
    norm_num at dAB
  have rawK := (div_eq_iff dn).mp dAA
  have rawL := (div_eq_iff dn).mp dAB
  change rationalBlockEnergy L = rationalBlockEnergy K / 3 ∧ rationalBlockEnergy L ≠ 0
  constructor
  · apply Rat.cast_injective (α := ℝ)
    push_cast
    linarith
  · intro zero
    simp [zero] at dAB

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped ComplexOrder
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private theorem rational_matrix_rank_positive {m n : Type*} [Fintype m] [Fintype n]
    (L : Matrix m n ℚ) (h : L ≠ 0) : 0 < L.rank := by
  rw [Matrix.rank_eq_finrank_span_cols]
  obtain ⟨i,hi⟩ : ∃ i, L.col i ≠ 0 := by
    by_contra! oz
    apply h
    ext a b
    exact congrFun (oz b) a
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨L.col i, Submodule.subset_span ⟨i,rfl⟩⟩, ?_⟩
  exact fun zero => hi (congrArg Subtype.val zero)

private theorem rank_one_physical_cross_impossible (Y P E F A : TetraJoint (Fin 2) ℚ)
    (i : Fin 4) (hi : i ≠ 0) (ys : Yᵀ = Y)
    (read : densityReading (RationalTetraRead Y) = parameterTable 0)
    (ps : Pᵀ = P) (pp : P*P = P) (py : P*Y = Y) (yp : Y*P = Y)
    (ec : E = (4:ℚ) • (P*rationalParentSelector (0,false)*P))
    (fc : F = (4:ℚ) • (P*rationalParentSelector (i,false)*P))
    (es : Eᵀ = E) (ee : E*E = E) (ff : F*F = F)
    (ey : Commute E Y) (ay : Commute A Y) (axis : A = E+F-P)
    (rank : (E*A).rank ≤ 1) : False := by
  let a : CellLabel := (0,false)
  let b : CellLabel := (i,false)
  let C := parentRows P a
  let D := parentRows P b
  let L := C*Y*Dᵀ
  let K := C*Y*Cᵀ
  have cg : Cᵀ*C = (1/4 : ℚ) • E := by
    unfold C a
    rw [parentRows_gram, ps, ec, smul_smul]
    norm_num
  have dg : Dᵀ*D = (1/4 : ℚ) • F := by
    unfold D b
    rw [parentRows_gram, ps, fc, smul_smul]
    norm_num
  have pe : P*E = E := by
    rw [ec, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp]
  have ep : E*P = E := by
    rw [ec, Matrix.smul_mul, Matrix.mul_assoc (P*rationalParentSelector a), pp]
  have pf : P*F = F := by
    rw [fc, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp]
  have fp : F*P = F := by
    rw [fc, Matrix.smul_mul, Matrix.mul_assoc (P*rationalParentSelector b), pp]
  have tight : E*A^2*E = E*F*E := by
    rw [axis]
    exact axis_square_compression P E F (by rwa [pow_two]) (by rwa [pow_two])
      (by rwa [pow_two]) ep pe fp pf
  have rankL : L.rank ≤ (E*A).rank := by
    apply (weighted_cross_rank_le C D Y E F ys es ee cg dg ey.symm).trans
    rw [← tight, pow_two, ← mul_assoc]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  have blockL : L = Y.submatrix (fun h => (a,h)) (fun h => (b,h)) :=
    parentRows_cross P Y a b ps py yp
  have blockK : K = Y.submatrix (fun h => (a,h)) (fun h => (a,h)) :=
    parentRows_cross P Y a a ps py yp
  obtain ⟨ratio,nz⟩ := tetra_block_ratio Y read i hi
  change rationalBlockEnergy (Y.submatrix (fun h => (a,h)) (fun h => (b,h))) =
    rationalBlockEnergy (Y.submatrix (fun h => (a,h)) (fun h => (a,h))) / 3 at ratio
  change rationalBlockEnergy (Y.submatrix (fun h => (a,h)) (fun h => (b,h))) ≠ 0 at nz
  rw [← blockL, ← blockK] at ratio
  rw [← blockL] at nz
  have Lnz : L ≠ 0 := by
    intro zero
    simp [zero,rationalBlockEnergy] at nz
  have lor : (E*A).rank = 1 := by
    have positive := rational_matrix_rank_positive L Lnz
    omega
  have dd : L.det = 0 := by
    by_contra hd
    have dim := Matrix.rank_of_det_ne_zero hd
    simp only [Fintype.card_fin] at dim
    omega
  have er : E*(E*A) = E*A := by rw [← mul_assoc,ee]
  obtain ⟨w,t,wnz,we⟩ := diagonal_block_has_rational_eigenvalue C Y E (E*A) cg er
    (ey.symm.mul_right ay.symm) lor
  have kt : Kᵀ = K := by
    simp only [K,Matrix.transpose_mul,Matrix.transpose_transpose,ys,Matrix.mul_assoc]
  have normK : rationalBlockEnergy K = t^2 + (K 0 0 + K 1 1 - t)^2 :=
    symmetric_two_diagonal_norm_of_rational_eigenvalue K kt w t wnz we
  have normNonzero : t^2 + (K 0 0 + K 1 1 - t)^2 ≠ 0 := by
    intro eq
    rw [normK,eq,zero_div] at ratio
    exact nz ratio
  apply rational_singular_cross_obstruction L dd t (K 0 0 + K 1 1 - t) normNonzero
  rw [normK] at ratio
  exact ratio

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A generalized inverse on the ambient coordinates makes the restriction
of the density to its support injective. -/
theorem real_support_injective (P Y Q : Matrix ι ι ℚ) (pp : P*P = P) (py : P*Y = Y)
    (inverse : Q*Y = P) : Function.Injective (realOnSupport P Y py) := by
  intro v w eq
  have ambient : realEnd Y (v : EuclideanSpace ℝ ι) = realEnd Y (w : EuclideanSpace ℝ ι) :=
    congrArg Subtype.val eq
  have onSupport (x : realSupport P) :
      realEnd P (x : EuclideanSpace ℝ ι) = (x : EuclideanSpace ℝ ι) := by
    exact congrArg Subtype.val (DFunLike.congr_fun (realOnSupport_proj P pp) x)
  have product : realEnd Q * realEnd Y = realEnd P := by rw [← realEnd_mul,inverse]
  have e := congrArg (realEnd Q) ambient
  change (realEnd Q * realEnd Y) (v : EuclideanSpace ℝ ι) =
    (realEnd Q * realEnd Y) (w : EuclideanSpace ℝ ι) at e
  rw [product,onSupport v,onSupport w] at e
  exact Subtype.ext e

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped ComplexOrder InnerProductSpace
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private theorem projection_pair_preserves_axis_range
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A E F : AxisOp H) (symm : A.IsSymmetric) (eIdem : E*E = E) (fIdem : F*F = F)
    (pair : A = E+F-1) : ∀ x ∈ A.range, E x ∈ A.range := by
  let B : AxisOp H := A^2
  have cubeEq : B = 1-E-F+E*F+F*E := by
    change A^2 = _
    rw [pair]
    calc
      (E+F-1)^2 = E*E+F*F+1-E-E-F-F+E*F+F*E := by noncomm_ring
      _ = _ := by rw [eIdem,fIdem]; abel
  have commute : Commute E B := by
    show E*B = B*E
    rw [cubeEq]
    simp only [mul_sub, mul_add, mul_one, one_mul, add_mul, sub_mul, ← mul_assoc, eIdem]
    rw [mul_assoc F E E, eIdem]
    abel
  have kerEq : B.ker = A.ker := by
    ext x
    change A (A x) = 0 ↔ A x = 0
    exact ⟨vanishes_at_zero_square A symm x, fun h => by rw [h,map_zero]⟩
  have rangeEq : B.range = A.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact ⟨A x,rfl⟩
    · have b := B.finrank_range_add_finrank_ker
      have a := A.finrank_range_add_finrank_ker
      rw [kerEq] at b
      omega
  rw [← rangeEq]
  rintro _ ⟨x,rfl⟩
  exact ⟨E x, (DFunLike.congr_fun commute.eq x).symm⟩

private theorem support_pair_axis (P E F A : TetraJoint (Fin 2) ℚ)
    (pp : P*P = P) (pe : P*E = E) (pf : P*F = F) (pa : P*A = A) (axis : A = E+F-P) :
    realOnSupport P A pa = realOnSupport P E pe + realOnSupport P F pf - 1 := by
  rw [← realOnSupport_proj P pp]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change realEnd A (x : EuclideanSpace ℝ (CellLabel × Fin 2)) =
    realEnd E x + realEnd F x - realEnd P x
  rw [axis]
  simp only [realEnd, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]

theorem physical_rank_two_axis_is_impossible
    (Y P : TetraJoint (Fin 2) ℚ) (ys : Yᵀ = Y)
    (read : densityReading (RationalTetraRead Y) = parameterTable 0)
    (ps : Pᵀ = P) (pp : P*P = P) (py : P*Y = Y) (yp : Y*P = Y)
    (i : Fin 4) (hi : i ≠ 0)
    (E : CellLabel → TetraJoint (Fin 2) ℚ)
    (comp : ∀ a, E a = (4:ℚ) • (P*rationalParentSelector a*P))
    (prop : ∀ a, (E a)ᵀ = E a ∧ (E a)^2 = E a ∧ Commute (E a) Y)
    (A : TetraJoint (Fin 2) ℚ) (axis : A = E (0,false) + E (i,false) - P)
    (pa : P*A = A) (ap : A*P = A) (sym : Aᵀ = A) (ay : Commute A Y)
    (rankA : Module.finrank ℝ (realOnSupport P A pa).range = 2)
    (mean : LinearMap.trace ℝ (realSupport P)
      ((realOnSupport P Y py)^2 * realOnSupport P A pa) = 0)
    (sqMoment : LinearMap.trace ℝ (realSupport P)
      ((realOnSupport P Y py)^2 * (realOnSupport P A pa)^2) ≠ 0) : False := by
  let E₀ := E (0,false)
  let Eᵢ := E (i,false)
  have pe (a : CellLabel) : P*E a = E a := by
    rw [comp, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp]
  have ep (a : CellLabel) : E a*P = E a := by
    rw [comp, Matrix.smul_mul, Matrix.mul_assoc (P*rationalParentSelector a), pp]
  let R := realOnSupport P E₀ (pe _)
  let S := realOnSupport P Eᵢ (pe _)
  let U := realOnSupport P A pa
  let T := realOnSupport P Y py
  have ee : E₀*E₀ = E₀ := by simpa only [pow_two] using (prop (0,false)).2.1
  have ff : Eᵢ*Eᵢ = Eᵢ := by simpa only [pow_two] using (prop (i,false)).2.1
  have rr : R*R = R := by
    rw [← realOnSupport_mul]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (congrArg realEnd ee) (x : EuclideanSpace ℝ (CellLabel × Fin 2))
  have ss : S*S = S := by
    rw [← realOnSupport_mul]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (congrArg realEnd ff) (x : EuclideanSpace ℝ (CellLabel × Fin 2))
  have role : U = R+S-1 := support_pair_axis P E₀ Eᵢ A pp (pe _) (pe _) pa axis
  have hU := realOnSupport_symmetric P A pa sym
  have preserve := projection_pair_preserves_axis_range U R S hU rr ss role
  have bound := rank_two_axis_overlap_bound U R S T hU rr ss role preserve rankA mean sqMoment
  have rank : (E₀*A).rank ≤ 1 := by
    rw [← restricted_rational_rank P (E₀*A) (by rw [← mul_assoc, pe]) (by rw [mul_assoc,ap]),
      realOnSupport_mul]
    exact bound
  exact rank_one_physical_cross_impossible Y P E₀ Eᵢ A i hi ys read ps pp py yp
    (comp _) (comp _) (prop _).1 ee ff (prop _).2.2 ay axis rank

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end
