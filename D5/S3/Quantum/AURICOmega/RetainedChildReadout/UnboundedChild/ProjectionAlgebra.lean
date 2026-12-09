/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ProjectionAlgebra
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ProjectionAlgebra
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complementing the stacked row isometries extends the symmetric family of projections. -/

import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.GramFactors

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

theorem trace_of_idempotent {A : Type*} [Fintype A] [DecidableEq A] {M : Matrix A A ℂ}
    (idem : M * M = M) : trace M = (M.rank : ℂ) := by
  have lin_idem : IsIdempotentElem M.toLin' := by
    change M.toLin'.comp M.toLin' = M.toLin'
    rw [← Matrix.toLin'_mul, idem]
  have projection := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr lin_idem
  have out := projection.trace
  rw [Matrix.trace_toLin'_eq, Matrix.toLin'_apply'] at out
  exact out

variable {A B : Type*} [Fintype A] [Fintype B]

theorem projection_complement {P : Matrix A A ℂ} [DecidableEq A]
    (idem : P*P=P) : (1-P)*(1-P)=1-P := by
  calc
    _ = 1 - P - P + P*P := by noncomm_ring
    _ = _ := by rw [idem]; abel

theorem positive_of_hermitian_idempotent {P : Matrix A A ℂ}
    (self : P.IsHermitian) (idem : P*P=P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [self.eq, idem] at h

/-- A rectangular factor of a rank-full projection has orthonormal
rows. This includes rank zero with an empty row space. -/
theorem coisometry_of_full_projection [DecidableEq A] [DecidableEq B]
    (F : Matrix A B ℂ)
    (idem : (Fᴴ*F)*(Fᴴ*F)=Fᴴ*F)
    (full : (Fᴴ*F).rank = Fintype.card A) :
    F*Fᴴ = 1 := by
  let P := Fᴴ*F
  let R := F*Fᴴ
  have pself : P.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self F
  have rself : R.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self F
  have angle : F*(1-P)=0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      pself.eq]
    change ((1-P)*Fᴴ)*(F*(1-P))=0
    calc
      _ = (1-P)*(P*(1-P)) := by unfold P; simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [mul_sub, mul_one, show P*P=P from idem, sub_self, mul_zero]
  have absorb : F*P=F := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at angle
    exact angle.symm
  have ridem : R*R=R := by
    unfold R
    calc
       (F*Fᴴ)*(F*Fᴴ) = (F*P)*Fᴴ := by unfold P; simp only [Matrix.mul_assoc]
       _ = F*Fᴴ := by rw [absorb]
  have rank : R.rank = Fintype.card A := by
    unfold R
    rw [Matrix.rank_self_mul_conjTranspose]
    rwa [Matrix.rank_conjTranspose_mul_self] at full
  have traceOne : trace R = trace (1 : Matrix A A ℂ) := by
    rw [trace_of_idempotent ridem, rank, Matrix.trace_one]
  have cself : (1-R).IsHermitian := Matrix.isHermitian_one.sub rself
  have cpos := positive_of_hermitian_idempotent cself (projection_complement ridem)
  have cz : 1-R=0 := cpos.trace_eq_zero_iff.mp (by rw [Matrix.trace_sub, traceOne, sub_self])
  exact (sub_eq_zero.mp cz).symm

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {I A B C : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype C]

def stackRows (F : I → Matrix A B ℂ) : Matrix (I×A) B ℂ :=
  fun ia b => F ia.1 ia.2 b

def columns (G : Matrix C (I×A) ℂ) (i : I) : Matrix C A ℂ :=
  G.submatrix id (Prod.mk i)

def projectionBlock (W : Matrix (I×A) (I×A) ℂ) (i j : I) : Matrix A A ℂ :=
  W.submatrix (Prod.mk i) (Prod.mk j)

omit [Fintype C] [Fintype I] [Fintype A] in
theorem stack_cross (F : I → Matrix A B ℂ) (i j : I) :
    projectionBlock (stackRows F * (stackRows F)ᴴ) i j = F i * (F j)ᴴ := by
  ext a b
  rfl

omit [Fintype B] [Fintype I] [Fintype A] in
theorem columns_cross (G : Matrix C (I×A) ℂ) (i j : I) :
    (columns G i)ᴴ * columns G j = projectionBlock (Gᴴ*G) i j := by
  ext a b
  rfl

omit [Fintype B] [Fintype C] in
theorem columns_total (G : Matrix C (I×A) ℂ) :
    (∑ i, columns G i * (columns G i)ᴴ) = G*Gᴴ := by
  ext c d
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, columns]

omit [Fintype C] [Fintype B] in
theorem stack_gram (F : I → Matrix A B ℂ) :
    (stackRows F)ᴴ * stackRows F = ∑ i, (F i)ᴴ*F i := by
  ext a b
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, stackRows]

omit [Fintype B] in
theorem rectangular_pairing (X Y : Matrix C A ℂ) :
    trace ((X*Xᴴ)*(Y*Yᴴ)) = trace ((Xᴴ*Y)*(Yᴴ*X)) := by
  calc
    _ = trace (X*((Xᴴ*Y)*Yᴴ)) := by simp only [Matrix.mul_assoc]
    _ = trace (((Xᴴ*Y)*Yᴴ)*X) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open D5.S3.Quantum.AURICOmega.RetainedChildReadout (factor_at_rank)
open scoped ComplexConjugate ComplexOrder

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {A B C : Type*}
variable [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- An isometry has a coisometric row frame for its orthogonal complement,
with exactly the remaining number of dimensions. -/
theorem complement_frame (V : Matrix A B ℂ) (isometry : Vᴴ*V=1)
    (dimensions : Fintype.card A = Fintype.card B + Fintype.card C) :
    ∃ G : Matrix C A ℂ, Gᴴ*G = 1-V*Vᴴ ∧ G*Gᴴ=1 := by
  let P := V*Vᴴ
  let W := 1-P
  have idem : P*P=P := by
    unfold P
    calc
      (V*Vᴴ)*(V*Vᴴ) = V*((Vᴴ*V)*Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = V*Vᴴ := by rw [isometry, Matrix.one_mul]
  have Widem : W*W=W := projection_complement idem
  have Pself : P.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self V
  have Wpositive : W.PosSemidef :=
    positive_of_hermitian_idempotent (Matrix.isHermitian_one.sub Pself) Widem
  have rank : W.rank = Fintype.card C := by
    have trP : trace P = (Fintype.card B : ℂ) := by
      unfold P
      rw [Matrix.trace_mul_comm, isometry, Matrix.trace_one]
    have trW : trace W = (Fintype.card C : ℂ) := by
      unfold W
      rw [Matrix.trace_sub, trP, Matrix.trace_one, dimensions, Nat.cast_add]
      ring
    rw [trace_of_idempotent Widem] at trW
    exact_mod_cast trW
  obtain ⟨G, factor⟩ := factor_at_rank (H := C) W Wpositive rank.le
  refine ⟨G, factor, coisometry_of_full_projection G ?_ ?_⟩
  · rw [factor, Widem]
  · rwa [factor]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {I A B C : Type*}
variable [Fintype I] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Orthogonal complement of the stacked row factors. Its diagonal
Gram blocks are scalar identities and its off-diagonal blocks are
the negated cross-Gram blocks of the input rows. -/
theorem complement_blocks
    (F : I → Matrix A B ℂ) (β : ℝ) (βpos : 0 < β)
    (sum : (∑ i, (F i)ᴴ*F i) = β • (1 : Matrix B B ℂ))
    (rows : ∀ i, F i * (F i)ᴴ = 1)
    (dimensions : Fintype.card (I×A)=Fintype.card B+Fintype.card C) :
    ∃ G : Matrix C (I×A) ℂ, G*Gᴴ=1 ∧
       (∀ i, (columns G i)ᴴ*columns G i = (1-β⁻¹) • (1 : Matrix A A ℂ)) ∧
       (∀ i j, i ≠ j → (columns G i)ᴴ*columns G j = (-β⁻¹) • (F i*(F j)ᴴ)) := by
  let u : ℝ := (Real.sqrt β)⁻¹
  let V := u • stackRows F
  have u2 : u*u = β⁻¹ := by
    unfold u
    rw [← pow_two, inv_pow, Real.sq_sqrt βpos.le]
  have Vu : Vᴴ*V=1 := by
    unfold V
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      u2, stack_gram, sum, smul_smul, inv_mul_cancel₀ βpos.ne', one_smul]
  have vv : V*Vᴴ = β⁻¹ • (stackRows F * (stackRows F)ᴴ) := by
    unfold V
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, u2]
  obtain ⟨G, gram, coiso⟩ := complement_frame (C := C) V Vu dimensions
  have block (i j : I) :
      (columns G i)ᴴ*columns G j =
        projectionBlock (1 : Matrix (I×A) (I×A) ℂ) i j - β⁻¹ • (F i * (F j)ᴴ) := by
    rw [columns_cross, gram, vv]
    change ((1 - β⁻¹ • (stackRows F * (stackRows F)ᴴ)).submatrix (Prod.mk i) (Prod.mk j)) = _
    rw [Matrix.submatrix_sub, Matrix.submatrix_smul]
    change projectionBlock _ i j - β⁻¹ • projectionBlock _ i j = _
    rw [stack_cross]
  refine ⟨G, coiso, ?_, ?_⟩
  · intro i
    have identity : projectionBlock (1 : Matrix (I×A) (I×A) ℂ) i i = 1 := by
      ext a b
      simp [projectionBlock, Matrix.one_apply]
    rw [block, identity, rows, sub_smul, one_smul]
  · intro i j distinct
    have zero : projectionBlock (1 : Matrix (I×A) (I×A) ℂ) i j = 0 := by
      ext a b
      simp [projectionBlock, distinct]
    rw [block, zero, zero_sub, neg_smul]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {I A B C : Type*}
variable [Fintype I] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Extend a symmetric projection family through a complement of stacked
coisometries. The off-diagonal trace pairings remain constant. -/
theorem symmetric_extension
    (F : I → Matrix A B ℂ) (β : ℝ) (βlarge : 1 < β)
    (sum : (∑ i, (F i)ᴴ*F i) = β • (1 : Matrix B B ℂ))
    (rows : ∀ i, F i * (F i)ᴴ = 1)
    (dimensions : Fintype.card (I×A)=Fintype.card B+Fintype.card C)
    (t : ℂ) (cross : ∀ i j, i ≠ j →
      trace (((F i)ᴴ*F i)*((F j)ᴴ*F j))=t) :
    ∃ P : I → Matrix C C ℂ,
      (∀ i, (P i).IsHermitian) ∧
      (∀ i, P i*P i=P i) ∧
      (∀ i, (P i).rank=Fintype.card A) ∧
      (∑ i, P i)=((1-β⁻¹)⁻¹ : ℝ) • (1 : Matrix C C ℂ) ∧
      ∃ t' : ℂ, ∀ i j, i ≠ j → trace (P i*P j)=t' := by
  have βpos : 0 < β := lt_trans zero_lt_one βlarge
  obtain ⟨G, coiso, main, other⟩ := complement_blocks (C := C) F β βpos sum rows dimensions
  let γ : ℝ := 1-β⁻¹
  have γpos : 0 < γ := sub_pos.mpr ((inv_lt_one₀ βpos).2 βlarge)
  have scale : γ⁻¹*γ=1 := inv_mul_cancel₀ γpos.ne'
  let X (i : I) := columns G i
  let P (i : I) : Matrix C C ℂ := γ⁻¹ • (X i*(X i)ᴴ)
  have main' (i : I) : (X i)ᴴ*X i=γ • (1 : Matrix A A ℂ) := main i
  have self (i : I) : (P i).IsHermitian :=
    (Matrix.isHermitian_mul_conjTranspose_self (X i)).smul (IsSelfAdjoint.all _)
  have idem (i : I) : P i*P i=P i := by
    have square : (X i*(X i)ᴴ)*(X i*(X i)ᴴ)=γ • (X i*(X i)ᴴ) := by
      calc
        _ = X i*(((X i)ᴴ*X i)*(X i)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [main', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    change (γ⁻¹ • (X i*(X i)ᴴ))*(γ⁻¹ • (X i*(X i)ᴴ))=_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, square, smul_smul]
    change ((γ⁻¹*γ⁻¹)*γ) • (X i*(X i)ᴴ)=γ⁻¹ • (X i*(X i)ᴴ)
    rw [mul_assoc, scale, mul_one]
  have ranks (i : I) : (P i).rank=Fintype.card A := by
    have trP : trace (P i)=(Fintype.card A : ℂ) := by
      change trace (γ⁻¹ • (X i*(X i)ᴴ))=_
      rw [Matrix.trace_smul, Matrix.trace_mul_comm, main', Matrix.trace_smul,
        smul_smul, scale, one_smul, Matrix.trace_one]
    rw [trace_of_idempotent (idem i)] at trP
    exact_mod_cast trP
  refine ⟨P,self,idem,ranks,?_,?_⟩
  · unfold P X
    rw [← Finset.smul_sum, columns_total, coiso]
  · use (γ⁻¹*γ⁻¹*((-β⁻¹)*(-β⁻¹))) • t
    intro i j ne
    have hcross : trace ((F i*(F j)ᴴ)*(F j*(F i)ᴴ))=t := by
      have h := rectangular_pairing (F i)ᴴ (F j)ᴴ
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
      exact h.symm.trans (cross i j ne)
    change trace ((γ⁻¹ • (X i*(X i)ᴴ))*(γ⁻¹ • (X j*(X j)ᴴ)))=_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, rectangular_pairing]
    change (γ⁻¹*γ⁻¹) • trace (((columns G i)ᴴ*columns G j)*((columns G j)ᴴ*columns G i))=_
    rw [other i j ne, other j i ne.symm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, smul_smul, hcross]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
