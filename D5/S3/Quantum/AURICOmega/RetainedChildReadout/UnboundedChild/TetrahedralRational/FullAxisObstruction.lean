/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/FullAxisObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/FullAxisObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three active axes cannot occur on a joint eigenspace of a real two-level exact realization. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GaussianTetrahedralLower
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.Axes
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

section

open Matrix
open scoped InnerProductSpace

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def realEnd (M : Matrix ι ι ℚ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (realMatrix M).toEuclideanLin

theorem realEnd_mul (M N : Matrix ι ι ℚ) :
    realEnd (M*N) = realEnd M * realEnd N := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  change Matrix.toLin b b (realMatrix (M*N)) = _
  rw [map_mul,Matrix.toLin_mul b b b]
  rfl

private theorem realEnd_symmetric (M : Matrix ι ι ℚ) (symm : Mᵀ = M) : (realEnd M).IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  show (realMatrix M)ᴴ = realMatrix M
  ext i j
  change star ((M j i : ℚ) : ℝ) = (M i j : ℝ)
  simpa using congrArg (fun A : Matrix ι ι ℚ => (A i j : ℝ)) symm

noncomputable def realSupport (P : Matrix ι ι ℚ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (realEnd P).range

theorem real_support_finrank (P : Matrix ι ι ℚ) (idem : P*P = P) :
    Module.finrank ℝ (realSupport P) = P.rank := by
  calc
    _ = (realMatrix P).rank := (Matrix.rank_eq_finrank_range_toLin (realMatrix P)
      (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis).symm
    _ = P.rank := real_idempotent_rank P idem

noncomputable def realOnSupport (P M : Matrix ι ι ℚ) (pm : P*M = M) :
    realSupport P →ₗ[ℝ] realSupport P :=
  (realEnd M).restrict (fun x _ => ⟨realEnd M x, by
    have prod := congrArg realEnd pm
    rw [realEnd_mul] at prod
    exact DFunLike.congr_fun prod x⟩)

theorem realOnSupport_symmetric (P M : Matrix ι ι ℚ) (pm : P*M = M) (mt : Mᵀ = M) :
    (realOnSupport P M pm).IsSymmetric :=
  fun x y => realEnd_symmetric M mt (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι)

theorem realOnSupport_mul (P M N : Matrix ι ι ℚ) (pm : P*M = M) (pn : P*N = N) :
    realOnSupport P (M*N) (by rw [← mul_assoc,pm]) =
      realOnSupport P M pm * realOnSupport P N pn := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change realEnd (M*N) (x : EuclideanSpace ℝ ι) =
    (realEnd M * realEnd N) (x : EuclideanSpace ℝ ι)
  rw [realEnd_mul]

theorem realOnSupport_proj (P : Matrix ι ι ℚ) (idem : P*P = P) :
    realOnSupport P P idem = 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have ⟨v,ev⟩ := x.property
  change realEnd P (x : EuclideanSpace ℝ ι) = (x : EuclideanSpace ℝ ι)
  change realEnd P v = (x : EuclideanSpace ℝ ι) at ev
  rw [← ev]
  have e := congrArg realEnd idem
  rw [realEnd_mul] at e
  exact DFunLike.congr_fun e v

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem end_add_apply (M N : Matrix ι ι ℚ) (x : EuclideanSpace ℝ ι) :
    realEnd (M+N) x = realEnd M x + realEnd N x := by
  have add : realEnd (M+N) = realEnd M + realEnd N := by
    simp only [realEnd, map_add]
  exact DFunLike.congr_fun add x

private theorem end_eq_zero (x : EuclideanSpace ℝ ι) :
    realEnd (0 : Matrix ι ι ℚ) x = 0 := by
  simp only [realEnd, map_zero, LinearMap.zero_apply]

private theorem end_mul_apply (M N : Matrix ι ι ℚ) (x : EuclideanSpace ℝ ι) :
    realEnd (M*N) x = realEnd M (realEnd N x) :=
  DFunLike.congr_fun (realEnd_mul M N) x

theorem realOnSupport_anticommutes (P M N : Matrix ι ι ℚ)
    (pm : P*M = M) (pn : P*N = N) (mn : M*N + N*M = 0) :
    realOnSupport P M pm * realOnSupport P N pn +
      realOnSupport P N pn * realOnSupport P M pm = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change realEnd M (realEnd N x) + realEnd N (realEnd M x) = 0
  rw [← end_mul_apply, ← end_mul_apply, ← end_add_apply, mn, end_eq_zero]

theorem realOnSupport_commutes (P M N : Matrix ι ι ℚ)
    (pm : P*M = M) (pn : P*N = N) (commutes : Commute M N) :
    Commute (realOnSupport P M pm) (realOnSupport P N pn) := by
  show realOnSupport P M pm * realOnSupport P N pn =
    realOnSupport P N pn * realOnSupport P M pm
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change realEnd M (realEnd N x) = realEnd N (realEnd M x)
  rw [← end_mul_apply, ← end_mul_apply, commutes.eq]

private theorem realOnSupport_square_sum (P U V W : Matrix ι ι ℚ)
    (pp : P*P = P) (pu : P*U = U) (pv : P*V = V) (pw : P*W = W)
    (squares : U^2 + V^2 + W^2 = P) :
    (realOnSupport P U pu)^2 + (realOnSupport P V pv)^2 + (realOnSupport P W pw)^2 = 1 := by
  rw [← realOnSupport_proj P pp]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change realEnd U (realEnd U x) + realEnd V (realEnd V x) + realEnd W (realEnd W x) =
    realEnd P x
  rw [← end_mul_apply, ← end_mul_apply, ← end_mul_apply, ← end_add_apply, ← end_add_apply]
  exact congrArg (fun X => realEnd X (x : EuclideanSpace ℝ ι)) (by simpa only [pow_two] using squares)

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem support_trace (P M : Matrix ι ι ℚ) (pm : P*M = M) :
    LinearMap.trace ℝ (realSupport P) (realOnSupport P M pm) = ((trace M : ℚ) : ℝ) := by
  let V := EuclideanSpace ℝ ι
  let S := realSupport P
  let C : V →ₗ[ℝ] S := (realEnd M).codRestrict S (fun x =>
    ⟨realEnd M x, by
      have e := congrArg realEnd pm
      rw [realEnd_mul] at e
      exact DFunLike.congr_fun e x⟩)
  have onSupport : C.comp S.subtype = realOnSupport P M pm := by
    apply LinearMap.ext
    intro x
    rfl
  have onAmbient : S.subtype.comp C = realEnd M := by
    apply LinearMap.ext
    intro x
    rfl
  calc
    _ = LinearMap.trace ℝ S (C.comp S.subtype) := by rw [onSupport]
    _ = LinearMap.trace ℝ V (S.subtype.comp C) := LinearMap.trace_comp_comm' _ _
    _ = LinearMap.trace ℝ V (realEnd M) := by rw [onAmbient]
    _ = trace (realMatrix M) := by
      let b := (EuclideanSpace.basisFun ι ℝ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℝ b]
      change trace (LinearMap.toMatrix b b (Matrix.toLin b b (realMatrix M))) = _
      exact congrArg trace ((LinearMap.toMatrix b b).apply_symm_apply (realMatrix M))
    _ = ((trace M : ℚ) : ℝ) := by
      change (∑ i, (M i i : ℝ)) = ((∑ i, M i i : ℚ) : ℝ)
      push_cast
      rfl

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem transpose_self_zero {A : Matrix κ ι ℚ} (zero : Aᵀ*A = 0) : A = 0 := by
  ext k i
  have entry := congrFun₂ zero i i
  have total : (∑ j, (A j i)^2) = 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, pow_two] using entry
  have bound : (A k i)^2 ≤ ∑ j, (A j i)^2 :=
    Finset.single_le_sum (f := fun j => (A j i)^2) (fun j _ => sq_nonneg (A j i)) (Finset.mem_univ k)
  rw [total] at bound
  by_contra nonzero
  have pos : (0 : ℚ) < (A k i)^2 := sq_pos_of_ne_zero nonzero
  linarith

/-- A compressed coordinate map factors through its quarter-scaled support projector. -/
private theorem coordinate_factors_through (C : Matrix κ ι ℚ) (E : Matrix ι ι ℚ)
    (symmetric : Eᵀ = E) (idem : E*E = E)
    (gram : Cᵀ*C = (1/4 : ℚ) • E) : C*E = C := by
  apply sub_eq_zero.mp
  apply transpose_self_zero
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, symmetric]
  have left : E*Cᵀ*C = (1/4 : ℚ) • E := by
    rw [Matrix.mul_assoc,gram,Matrix.mul_smul,idem]
  have right : Cᵀ*(C*E) = (1/4 : ℚ) • E := by
    rw [← Matrix.mul_assoc,gram,Matrix.smul_mul,idem]
  have both : (E*Cᵀ)*(C*E) = (1/4 : ℚ) • E := by
    rw [← Matrix.mul_assoc,left,Matrix.smul_mul,idem]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, both,left,right,gram]
  abel

/-- Scalar overlap of two compressed supports controls the corresponding
cross block by the diagonal block on its first side. -/
private theorem scalar_overlap_cross (C D : Matrix κ ι ℚ) (E F : Matrix ι ι ℚ) (r : ℚ)
    (symmetric : Eᵀ = E) (idem : E*E = E)
    (cg : Cᵀ*C = (1/4 : ℚ) • E) (dg : Dᵀ*D = (1/4 : ℚ) • F)
    (overlap : E*F*E = r • E) :
    (C*Dᵀ)*(C*Dᵀ)ᵀ = (r/4) • (C*Cᵀ) := by
  have ce := coordinate_factors_through C E symmetric idem cg
  have ec : E*Cᵀ = Cᵀ := by
    have eq := congrArg Matrix.transpose ce
    rw [Matrix.transpose_mul,symmetric] at eq
    exact eq
  have cut : C*F*Cᵀ = r • (C*Cᵀ) := by
    calc
      _ = (C*E)*F*(E*Cᵀ) := by rw [ce,ec]
      _ = C*(E*F*E)*Cᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [overlap,Matrix.mul_smul,Matrix.smul_mul,ce]
  calc
    _ = C*(Dᵀ*D)*Cᵀ := by simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    _ = (1/4 : ℚ) • (C*F*Cᵀ) := by rw [dg,Matrix.mul_smul,Matrix.smul_mul]
    _ = _ := by rw [cut,smul_smul]; ring_nf

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The cross block's rank is bounded by the intersection pairing of its compressed supports. -/
theorem weighted_cross_rank_le (C D : Matrix κ ι ℚ) (Y E F : Matrix ι ι ℚ)
    (ys : Yᵀ = Y) (es : Eᵀ = E) (ee : E*E = E)
    (cg : Cᵀ*C = (1/4 : ℚ) • E) (dg : Dᵀ*D = (1/4 : ℚ) • F)
    (commutes : Commute Y E) :
    (C*Y*Dᵀ).rank ≤ (E*F*E).rank := by
  have ce := coordinate_factors_through C E es ee cg
  have ec : E*Cᵀ = Cᵀ := by
    have eq := congrArg Matrix.transpose ce
    rw [Matrix.transpose_mul,es] at eq
    exact eq
  have trimLeft : C*Y*E = C*Y := by
    rw [Matrix.mul_assoc,commutes.eq,← Matrix.mul_assoc,ce]
  have trimRight : E*(Y*Cᵀ) = Y*Cᵀ := by
    rw [← Matrix.mul_assoc,← commutes.eq,Matrix.mul_assoc,ec]
  let L := C*Y*Dᵀ
  have expanded : L*Lᵀ = (1/4 : ℚ) • ((C*Y)*(E*F*E)*(Y*Cᵀ)) := by
    calc
      _ = (C*Y)*(Dᵀ*D)*(Y*Cᵀ) := by
        simp only [L, Matrix.transpose_mul, Matrix.transpose_transpose, ys, Matrix.mul_assoc]
      _ = (1/4 : ℚ) • ((C*Y)*F*(Y*Cᵀ)) := by rw [dg, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by
        congr 1
        calc
          _ = ((C*Y)*E)*F*(E*(Y*Cᵀ)) := by rw [trimLeft,trimRight]
          _ = _ := by simp only [Matrix.mul_assoc]
  rw [← Matrix.rank_self_mul_transpose L, expanded,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1/4 : ℚ) ≠ 0))]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped BigOperators
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [Fintype H] [DecidableEq H]

def parentRows (P : TetraJoint H ℚ) (a : CellLabel) :
    Matrix H (CellLabel × H) ℚ := P.submatrix (fun h => (a,h)) id

theorem parentRows_gram (P : TetraJoint H ℚ) (a : CellLabel) :
    (parentRows P a)ᵀ * parentRows P a = Pᵀ * rationalParentSelector a * P := by
  ext i j
  simp only [parentRows, Matrix.transpose_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have selector (k : CellLabel × H) :
      ∑ t, P t i * rationalParentSelector a t k =
        P k i * (if k.1 = a then 1 else 0) := by
    simp [rationalParentSelector, Matrix.diagonal_apply]
  simp_rw [selector]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, mul_one, zero_mul, mul_ite, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp [eq_comm]

theorem parentRows_cross (P Y : TetraJoint H ℚ) (a b : CellLabel)
    (symm : Pᵀ = P) (py : P*Y = Y) (yp : Y*P = Y) :
    parentRows P a * Y * (parentRows P b)ᵀ =
      Y.submatrix (fun h => (a,h)) (fun h => (b,h)) := by
  have ambient : P*Y*Pᵀ = Y := by rw [symm,py,yp]
  ext i j
  change (∑ k, (parentRows P a * Y) i k * (parentRows P b) j k) = Y (a,i) (b,j)
  have eq := congrFun₂ ambient (a,i) (b,j)
  simpa only [parentRows, Matrix.transpose_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using eq

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private theorem rational_cross_row_obstruction (x y t : ℚ) (ht : t ≠ 0) :
    x^2 + y^2 ≠ t^2/3 := by
  intro equality
  apply D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.rational_norm_cannot_be_one_third (x/t) (y/t)
  field_simp
  linarith

/-- The squared Frobenius norm of a singular two-by-two rational matrix
is the squared norm of a two-dimensional rational vector. -/
private theorem singular_two_matrix_norm (A : Matrix (Fin 2) (Fin 2) ℚ) (h : A.det = 0) :
    ∃ x y : ℚ, x^2 + y^2 = A 0 0^2 + A 0 1^2 + A 1 0^2 + A 1 1^2 := by
  rw [Matrix.det_fin_two, sub_eq_zero] at h
  by_cases a0 : A 0 0 = 0
  · rw [a0, zero_mul, eq_comm, mul_eq_zero] at h
    rcases h with b0 | c0
    · exact ⟨A 1 0, A 1 1, by simp [a0, b0]⟩
    · exact ⟨A 0 1, A 1 1, by simp [a0, c0]⟩
  · have d : A 1 1 = A 0 1 * A 1 0 / A 0 0 := (eq_div_iff a0).2 (by simpa [mul_comm] using h)
    use A 0 0 - A 1 1, A 0 1 + A 1 0
    rw [d]
    field_simp
    ring

theorem rational_singular_cross_obstruction (A : Matrix (Fin 2) (Fin 2) ℚ)
    (h : A.det = 0) (t₁ t₂ : ℚ) (ht : t₁^2 + t₂^2 ≠ 0) :
    A 0 0^2 + A 0 1^2 + A 1 0^2 + A 1 1^2 ≠ (t₁^2 + t₂^2)/3 := by
  intro equality
  obtain ⟨x, y, norm⟩ := singular_two_matrix_norm A h
  rw [equality] at norm
  apply D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.rational_norm_cannot_be_one_third
    ((x*t₁ + y*t₂)/(t₁^2 + t₂^2)) ((y*t₁ - x*t₂)/(t₁^2 + t₂^2))
  field_simp
  linear_combination 3*(t₁^2 + t₂^2)*norm

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem coordinate_square_of_full_rank (C : Matrix κ ι ℚ) (E : Matrix ι ι ℚ)
    (symm : Eᵀ = E) (idem : E*E = E)
    (gram : Cᵀ*C = (1/4 : ℚ) • E) (rank : E.rank = Fintype.card κ) :
    C*Cᵀ = (1/4 : ℚ) • (1 : Matrix κ κ ℚ) := by
  have cRank : C.rank = Fintype.card κ := by
    rw [← Matrix.rank_transpose_mul_self C, gram,
      Matrix.rank_smul_of_mem_nonZeroDivisors E
        (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1/4 : ℚ) ≠ 0))]
    exact rank
  have surj := Matrix.mulVec_surjective_iff_rank_eq_card.mpr cRank
  have fixed : (C*Cᵀ)*C = (1/4 : ℚ) • C := by
    rw [Matrix.mul_assoc,gram,Matrix.mul_smul,coordinate_factors_through C E symm idem gram]
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨v,rfl⟩ := surj x
  rw [Matrix.mulVec_mulVec v (C*Cᵀ) C,fixed,Matrix.smul_mulVec,Matrix.smul_mulVec,one_mulVec]

/-- A scalar overlap of one third on a full two-dimensional support cannot
come from rational coordinate maps. -/
private theorem full_plane_cross_obstruction
    (C D : Matrix (Fin 2) ι ℚ) (E F : Matrix ι ι ℚ)
    (symm : Eᵀ = E) (idem : E*E = E)
    (cg : Cᵀ*C = (1/4 : ℚ) • E) (dg : Dᵀ*D = (1/4 : ℚ) • F)
    (overlap : E*F*E = (1/3 : ℚ) • E) (rank : E.rank = 2) : False := by
  have full := coordinate_square_of_full_rank C E symm idem cg (by simpa using rank)
  have cross := scalar_overlap_cross C D E F (1/3) symm idem cg dg overlap
  rw [full,smul_smul] at cross
  let M := C*Dᵀ
  have row : (M 0 0)^2 + (M 0 1)^2 = (1/48 : ℚ) := by
    have diag := congrFun₂ cross (0 : Fin 2) (0 : Fin 2)
    change (M*Mᵀ) 0 0 = _ at diag
    norm_num [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,Matrix.smul_apply,
      smul_eq_mul,Matrix.one_apply,pow_two] at diag ⊢
    exact diag
  have scaled : (4*M 0 0)^2 + (4*M 0 1)^2 = (1/3 : ℚ) := by nlinarith
  exact rational_norm_cannot_be_one_third _ _ scaled

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared axis for the pair of plus projectors compresses to their overlap. -/
theorem axis_square_compression (P A B : QSquare ι)
    (pp : P^2 = P) (aa : A^2 = A) (bb : B^2 = B)
    (ap : A*P = A) (pa : P*A = A) (bp : B*P = B) (pb : P*B = B) :
    A*(A+B-P)^2*A = A*B*A := by
  rw [pow_two] at pp aa bb
  have square : (A+B-P)^2 = A*B+B*A-A-B+P := by
    calc
      _ = A*B+B*A+A*A+B*B-(A*P+P*A+B*P+P*B)+P*P := by noncomm_ring
      _ = _ := by rw [aa,bb,pp,ap,pa,bp,pb]; abel
  rw [square]
  calc
    _ = (A*A)*B*A + A*B*(A*A) - (A*A)*A - A*B*A + (A*P)*A := by noncomm_ring
    _ = _ := by rw [aa,ap,aa]; abel

/-- Complementary projectors have orthogonal ranges. -/
private theorem complementary_axis_zero (P A B : QSquare ι)
    (aa : A^2 = A) (ap : A*P = A) (zero : A+B-P = 0) :
    A*B = 0 := by
  have e : B = P-A := by
    have sum := sub_eq_zero.mp zero
    calc
      B = (A+B)-A := by abel
      _ = _ := by rw [sum]
  rw [e,mul_sub,ap,← pow_two,aa,sub_self]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped ComplexOrder
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private noncomputable def asComplex :
    TetraJoint (Fin 2) ℚ →+* TetraJoint (Fin 2) ℂ := (Rat.castHom ℂ).mapMatrix

private theorem physical_full_triple_cross_obstruction
    (Y P : TetraJoint (Fin 2) ℚ) (Ypos : (asComplex Y).PosSemidef)
    (read : densityReading (asComplex Y) = parameterTable 0)
    (symm : Pᵀ = P) (pp : P*P = P) (py : P*Y = Y) (yp : Y*P = Y)
    (rank : P.rank = 4) (t : ℚ) (nonzero : t ≠ 0) (scalar : Y = t • P)
    (E : CellLabel → TetraJoint (Fin 2) ℚ)
    (comp : ∀ a, E a = (4:ℚ) • (P*rationalParentSelector a*P))
    (prop : ∀ a, (E a)ᵀ = E a ∧ (E a)^2 = E a ∧ Commute (E a) Y)
    (axisSquare : (E (0,false)+E (1,false)-P)^2 = (1/3 : ℚ) • P) : False := by
  let a : CellLabel := (0,false)
  let b : CellLabel := (1,false)
  have pe (c : CellLabel) : P*E c = E c := by
    rw [comp, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp]
  have ep (c : CellLabel) : E c*P = E c := by
    rw [comp, Matrix.smul_mul, Matrix.mul_assoc (P*rationalParentSelector c), pp]
  have powers : Y*Y = (t^2) • P := by
    rw [scalar, Matrix.smul_mul, Matrix.mul_smul, pp, smul_smul, pow_two]
  have traceP : trace P = (4:ℚ) := by
    rw [idempotent_trace_eq_rank P pp, rank]
    norm_num
  have pair := rational_weighted_pairing Y P Ypos read py yp E comp
    (fun c => (prop c).2.2) a a
  have ee : E a*E a = E a := by simpa only [pow_two] using (prop a).2.1
  rw [Matrix.mul_assoc (Y*Y), ee] at pair
  have computed : trace (Y*Y*E a) = trace (Y*Y)/2 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [pair]
    norm_num [a,parameterTable]
    ring
  rw [powers, Matrix.smul_mul, pe, Matrix.trace_smul, Matrix.trace_smul, traceP] at computed
  have traceE : trace (E a) = (2:ℚ) := by
    have h : t^2 * (trace (E a)-2) = 0 := by
      simp only [mul_sub]
      change (t^2)*trace (E a) = (t^2)*(4:ℚ)/2 at computed
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ nonzero))
  have rankE : (E a).rank = 2 := by
    rw [idempotent_trace_eq_rank (E a) ee] at traceE
    exact_mod_cast traceE
  have relation := axis_square_compression P (E a) (E b) (by simpa only [pow_two] using pp)
    (prop a).2.1 (prop b).2.1 (ep a) (pe a) (ep b) (pe b)
  have axis : (E a+E b-P)^2 = (1/3 : ℚ) • P := axisSquare
  rw [axis, Matrix.mul_smul, Matrix.smul_mul, ep a, ee] at relation
  have rowGram (c : CellLabel) : (parentRows P c)ᵀ * parentRows P c = (1/4 : ℚ) • E c := by
    rw [parentRows_gram, symm, comp, smul_smul]
    norm_num
  exact full_plane_cross_obstruction (parentRows P a) (parentRows P b) (E a) (E b)
    (prop a).1 ee (rowGram a) (rowGram b) relation.symm rankE

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem realEnd_injective : Function.Injective (realEnd (ι := ι)) := by
  intro M N same
  have cast := Matrix.toEuclideanLin.injective same
  ext i j
  have eq := congrFun₂ cast i j
  change ((M i j : ℚ) : ℝ) = (N i j : ℝ) at eq
  exact_mod_cast eq

private theorem realEnd_smul (P : Matrix ι ι ℚ) (r : ℚ) :
    realEnd (r • P) = (r : ℝ) • realEnd P := by
  have coefficients : realMatrix (r • P) = (r : ℝ) • realMatrix P := by
    ext i j
    change (((r * P i j : ℚ)) : ℝ) = (r : ℝ) * (P i j : ℝ)
    simp
  simp only [realEnd,coefficients,map_smul]

/-- An equality on the support extends to the ambient rational matrices
when both sides vanish on the complementary space. -/
private theorem extend_scalar_on_support (P M : Matrix ι ι ℚ) (r : ℚ)
    (pm : P*M = M) (mp : M*P = M)
    (scalar : realOnSupport P M pm = (r : ℝ) • (1 : realSupport P →ₗ[ℝ] realSupport P)) :
    M = r • P := by
  apply realEnd_injective
  rw [realEnd_smul]
  apply LinearMap.ext
  intro x
  let v : realSupport P := ⟨realEnd P x, ⟨x,rfl⟩⟩
  have eq : realEnd M (v : EuclideanSpace ℝ ι) = (r : ℝ) • (v : EuclideanSpace ℝ ι) :=
    congrArg Subtype.val (DFunLike.congr_fun scalar v)
  have projection : realEnd M * realEnd P = realEnd M := by rw [← realEnd_mul,mp]
  change (realEnd M * realEnd P) x = _ at eq
  rw [projection] at eq
  exact eq

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The second moment determines the scalar of any axis with scalar square. -/
private theorem square_scalar_from_weight (T A : H →ₗ[ℝ] H)
    (s : ℝ) (square : A^2 = s • (1 : H →ₗ[ℝ] H))
    (trace_ne : LinearMap.trace ℝ H (T^2) ≠ 0)
    (moment : LinearMap.trace ℝ H (T^2*A^2) = LinearMap.trace ℝ H (T^2)/3) :
    s = 1/3 := by
  rw [square, Algebra.mul_smul_comm, mul_one, map_smul, smul_eq_mul] at moment
  have eq : (s-1/3) * LinearMap.trace ℝ H (T^2) = 0 := by
    rw [sub_mul,moment]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right trace_ne)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real scalar action of a rational matrix on its nonzero support
has a rational scalar, recovered by dividing its trace by the dimension. -/
private theorem rational_scalar_from_trace (P M : Matrix ι ι ℚ) (r : ℝ)
    (pp : P*P = P) (pm : P*M = M) (mp : M*P = M)
    (nonzero : P.rank ≠ 0)
    (scalar : realOnSupport P M pm = r • (1 : realSupport P →ₗ[ℝ] realSupport P)) :
    M = (Matrix.trace M / (P.rank : ℚ)) • P := by
  have trace := support_trace P M pm
  rw [scalar, map_smul, LinearMap.trace_one, real_support_finrank P pp, smul_eq_mul] at trace
  have dimension : (P.rank : ℝ) ≠ 0 := by exact_mod_cast nonzero
  have equals : ((Matrix.trace M / (P.rank : ℚ) : ℚ) : ℝ) = r := by
    push_cast
    exact (div_eq_iff dimension).mpr trace.symm
  apply extend_scalar_on_support P M _ pm mp
  rw [equals]
  exact scalar

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped ComplexOrder
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private noncomputable def complexMed :
    TetraJoint (Fin 2) ℚ →+* TetraJoint (Fin 2) ℂ := (Rat.castHom ℂ).mapMatrix

private theorem scalar_tetrahedral_support_is_impossible
    (Y P : TetraJoint (Fin 2) ℚ) (Ypos : (complexMed Y).PosSemidef)
    (read : densityReading (complexMed Y) = parameterTable 0)
    (traceOne : trace Y = 1)
    (symm : Pᵀ = P) (pp : P*P = P) (py : P*Y = Y) (yp : Y*P = Y)
    (rank : P.rank = 4)
    (E : CellLabel → TetraJoint (Fin 2) ℚ)
    (comp : ∀ a, E a = (4:ℚ) • (P*rationalParentSelector a*P))
    (prop : ∀ a, (E a)ᵀ = E a ∧ (E a)^2 = E a ∧ Commute (E a) Y)
    (U : TetraJoint (Fin 2) ℚ) (hU : U = E (0,false)+E (1,false)-P)
    (pu : P*U = U) (up : U*P = U)
    (d a : ℝ)
    (scalar : realOnSupport P Y py = d • (1 : realSupport P →ₗ[ℝ] realSupport P))
    (axisScalar : (realOnSupport P U pu)^2 = a • (1 : realSupport P →ₗ[ℝ] realSupport P))
    (moment : LinearMap.trace ℝ (realSupport P)
      ((realOnSupport P Y py)^2 * (realOnSupport P U pu)^2) =
      LinearMap.trace ℝ (realSupport P) ((realOnSupport P Y py)^2)/3) : False := by
  have rankPos : P.rank ≠ 0 := by omega
  have t := rational_scalar_from_trace P Y d pp py yp rankPos scalar
  rw [traceOne,rank] at t
  have traceSymm := support_trace P Y py
  rw [scalar,map_smul,LinearMap.trace_one,real_support_finrank P pp,rank,traceOne] at traceSymm
  simp only [Nat.cast_ofNat, Rat.cast_one, smul_eq_mul] at traceSymm
  have dNonzero : d ≠ 0 := by intro zero; rw [zero,zero_mul] at traceSymm; norm_num at traceSymm
  have mass : LinearMap.trace ℝ (realSupport P) ((realOnSupport P Y py)^2) ≠ 0 := by
    rw [scalar, smul_pow, one_pow, map_smul, LinearMap.trace_one, real_support_finrank P pp, rank]
    simp [smul_eq_mul, dNonzero]
  have aThird := square_scalar_from_weight (realOnSupport P Y py) (realOnSupport P U pu) a
    axisScalar mass moment
  have pu2 : P * U^2 = U^2 := by rw [pow_two, ← mul_assoc,pu]
  have up2 : U^2 * P = U^2 := by rw [pow_two,mul_assoc,up]
  have lift : U^2 = (1/3 : ℚ) • P := by
    apply extend_scalar_on_support P _ _ pu2 up2
    calc
      _ = (realOnSupport P U pu)^2 := by
        simpa only [pow_two] using realOnSupport_mul P U U pu pu
      _ = a • (1 : realSupport P →ₗ[ℝ] realSupport P) := axisScalar
      _ = _ := by rw [aThird]; push_cast; rfl
  rw [hU] at lift
  exact physical_full_triple_cross_obstruction Y P Ypos read symm pp py yp rank
    (1/4) (by norm_num) t E comp prop lift

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped ComplexOrder
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private noncomputable def complexRead :
    TetraJoint (Fin 2) ℚ →+* TetraJoint (Fin 2) ℂ := (Rat.castHom ℂ).mapMatrix

/-- A two-level real-rational endpoint readout has no joint block
on which all three axes are active. -/
theorem no_full_joint_axis
    (Y P : TetraJoint (Fin 2) ℚ) (pos : (complexRead Y).PosSemidef)
    (read : densityReading (complexRead Y) = parameterTable 0)
    (traceOne : trace Y = 1)
    (pSymm : Pᵀ = P) (pp : P*P = P) (py : P*Y = Y) (yp : Y*P = Y) (cap : P.rank ≤ 4)
    (E : CellLabel → TetraJoint (Fin 2) ℚ)
    (comp : ∀ a, E a = (4:ℚ) • (P*rationalParentSelector a*P))
    (prop : ∀ a, (E a)ᵀ = E a ∧ (E a)^2 = E a ∧ Commute (E a) Y)
    (U : TetraJoint (Fin 2) ℚ) (hU : U = E (0,false)+E (1,false)-P)
    (pu : P*U = U) (up : U*P = U)
    (B C : realSupport P →ₗ[ℝ] realSupport P)
    (hU' : (realOnSupport P U pu).IsSymmetric) (hB : B.IsSymmetric) (hC : C.IsSymmetric)
    (UB : realOnSupport P U pu * B + B * realOnSupport P U pu = 0)
    (UC : realOnSupport P U pu * C + C * realOnSupport P U pu = 0)
    (BC : B*C+C*B = 0)
    (YB : Commute (realOnSupport P Y py) B) (YC : Commute (realOnSupport P Y py) C)
    (moment : LinearMap.trace ℝ (realSupport P)
      ((realOnSupport P Y py)^2 * (realOnSupport P U pu)^2) =
      LinearMap.trace ℝ (realSupport P) ((realOnSupport P Y py)^2)/3)
    (S : Submodule ℝ (realSupport P)) (a b c d : ℝ)
    (stable : ∀ x ∈ S, realOnSupport P U pu x ∈ S)
    (axes : ∀ x ∈ S,
      realOnSupport P U pu (realOnSupport P U pu x) = a • x ∧
      B (B x) = b • x ∧ C (C x) = c • x ∧ realOnSupport P Y py x = d • x)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : S = ⊥ := by
  by_contra occupied
  have ppRank := real_support_finrank P pp
  have dim : Module.finrank ℝ (realSupport P) ≤ 4 := ppRank.le.trans cap
  obtain ⟨dimension,uScalar,_,_,yScalar⟩ := full_axis_block_forces_scalars
    (realOnSupport P U pu) B C (realOnSupport P Y py) S a b c d dim hU' hB hC
    UB UC BC YB YC occupied stable axes ha hb hc
  exact scalar_tetrahedral_support_is_impossible Y P pos read traceOne pSymm pp py yp
    (ppRank.symm.trans dimension) E comp prop U hU pu up d a yScalar uScalar moment

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end
