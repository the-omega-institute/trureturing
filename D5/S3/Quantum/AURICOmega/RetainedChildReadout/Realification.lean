/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/Realification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Doubling the real child dimension preserves every normalized complex cell reading. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading
import D5.S3.LinearAlgebra.Matrix.ComplexRealification

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

private def scalarReal (z : ℂ) (i j : Bool) : ℝ :=
  match i,j with
  | false,false => z.re
  | false,true => -z.im
  | true,false => z.im
  | true,true => z.re

def realify {A B : Type*} (M : Matrix A B ℂ) : Matrix (A × Bool) (B × Bool) ℝ :=
  fun a b => scalarReal (M a.1 b.1) a.2 b.2

private theorem two_entries {R : Type*} [AddCommMonoid R] (f : Bool → R) :
    ∑ b, f b = f false + f true := by
  have univ_eq : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [univ_eq,Finset.sum_insert]
  · simp
  · decide

private def coordinateSplit (A : Type*) : A × Bool ≃ A ⊕ A where
  toFun := fun (a,b) => if b then .inr a else .inl a
  invFun := fun
    | .inl a => (a,false)
    | .inr a => (a,true)
  left_inv := by rintro ⟨a,b⟩; cases b <;> rfl
  right_inv := by intro a; cases a <;> rfl

private theorem realify_from_blocks {A : Type*} (M : Matrix A A ℂ) :
    realify M =
      (OmegaMath.ComplexRealification.realification M).submatrix
        (coordinateSplit A) (coordinateSplit A) := by
  ext i j
  obtain ⟨a,bitA⟩ := i
  obtain ⟨b,bitB⟩ := j
  cases bitA <;> cases bitB <;> rfl

private theorem realify_transpose {A : Type*} (M : Matrix A A ℂ) :
    realify Mᴴ = (realify M)ᵀ := by
  rw [realify_from_blocks, OmegaMath.ComplexRealification.realification_conjTranspose,
    realify_from_blocks, Matrix.transpose_submatrix]

private theorem realify_mul {A : Type*} [Fintype A] (M N : Matrix A A ℂ) :
    realify (M*N) = realify M * realify N := by
  rw [realify_from_blocks, OmegaMath.ComplexRealification.realification_mul,
    realify_from_blocks M, realify_from_blocks N, Matrix.submatrix_mul_equiv]

private theorem realify_trace {A : Type*} [Fintype A] (M : Matrix A A ℂ) :
    trace (realify M) = 2 * (trace M).re := by
  unfold trace Matrix.diag
  rw [Fintype.sum_prod_type]
  simp only [two_entries, realify, scalarReal, Complex.re_sum, two_mul, Finset.sum_add_distrib]

private theorem realify_energy {A B : Type*} [Fintype A] [Fintype B] (M : Matrix A B ℂ) :
    (∑ a, ∑ b, (realify M a b)^2) = 2 * frobeniusSquare M := by
  unfold frobeniusSquare
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [two_entries, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [two_entries, two_entries]
  simp only [realify, scalarReal, Complex.normSq_apply]
  ring

private theorem realify_psd {A : Type*} [Fintype A] (M : Matrix A A ℂ) (positive : M.PosSemidef) :
    (realify M).PosSemidef := by
  classical
  obtain ⟨B, hB⟩ := factor_at_rank (H := A) M positive (Matrix.rank_le_card_height M)
  rw [← hB, realify_mul, realify_transpose]
  exact Matrix.posSemidef_conjTranspose_mul_self (realify B)

end D5.S3.Quantum.AURICOmega.RetainedChildReadout

open Matrix
open scoped BigOperators ComplexOrder

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

variable {I H : Type*} [Fintype I] [Fintype H]

noncomputable def realDensityReading (Y : Matrix (I × H) (I × H) ℝ) (i j : I) : ℝ :=
  (∑ a : H, ∑ b : H, (Y (i,a) (j,b))^2) / trace (Y*Y)

private theorem trace_relabel {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℝ) (view : B ≃ A) :
    trace (M.submatrix view view) = trace M := by
  unfold trace
  exact Equiv.sum_comp view (fun a => M a a)

/-- Twice as many real child levels preserve the normalized reading of
every complex density matrix. -/
theorem realify_density {p : I → I → ℝ} (h : DensityAttainable (H := H) p) :
    ∃ Y : Matrix (I × (H × Bool)) (I × (H × Bool)) ℝ,
      Y.PosSemidef ∧ trace Y = 1 ∧ ∀ i j, realDensityReading Y i j = p i j := by
  classical
  obtain ⟨M,hM,traceM,reads⟩ := h
  let view := (Equiv.prodAssoc I H Bool).symm
  let lifted := (realify M).submatrix view view
  let Y := (1/2:ℝ) • lifted
  have pos : Y.PosSemidef := ((realify_psd M hM).submatrix view).smul (by norm_num)
  have tr : trace Y = 1 := by
    unfold Y lifted
    rw [trace_smul,trace_relabel,realify_trace,traceM]
    norm_num
  have denominator : trace (Y*Y) = (1/2:ℝ) * (trace (M*M)).re := by
    unfold Y lifted
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.submatrix_mul_equiv _ _ _ view,
      trace_smul, trace_relabel, ← realify_mul, realify_trace]
    simp only [smul_eq_mul]
    ring
  have block_entries (i j : I) (a b : H × Bool) :
      Y (i,a) (j,b) = (1/2:ℝ) * realify (block M i j) a b := rfl
  refine ⟨Y,pos,tr,fun i j => ?_⟩
  rw [realDensityReading,denominator]
  simp_rw [block_entries, mul_pow, ← Finset.mul_sum]
  rw [realify_energy, ← reads i j, densityReading]
  ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout
