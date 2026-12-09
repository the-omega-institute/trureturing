/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GramRelations
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GramRelations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every Hermitian factorization with the same trace Gram matrix preserves its real linear relations. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RationalDistance
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {I K L : Type*} [Fintype I] [Fintype K] [Fintype L]

noncomputable def linearCombination (A : I → Matrix K K ℂ) (c : I → ℝ) : Matrix K K ℂ :=
  ∑ i, c i • A i

omit [Fintype K] in
private theorem combined_hermitian (A : I → Matrix K K ℂ) (c : I → ℝ)
    (self : ∀ i, (A i).IsHermitian) : (linearCombination A c).IsHermitian := by
  unfold linearCombination Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial, (self _).eq]

private theorem trace_combined_square (A : I → Matrix K K ℂ) (c : I → ℝ) :
    trace ((linearCombination A c)*(linearCombination A c)) =
      ∑ i, ∑ j, (c i * c j) • trace (A i * A j) := by
  unfold linearCombination
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_smul]

/-- A real linear relation among one family of Hermitian matrices also
holds in every Hermitian family with the same trace Gram matrix. -/
theorem preserve_gram_relation
    (A : I → Matrix K K ℂ) (B : I → Matrix L L ℂ)
    (c : I → ℝ) (self : ∀ i, (A i).IsHermitian)
    (pairing : ∀ i j, trace (A i * A j) = trace (B i * B j))
    (relation : linearCombination B c = 0) :
    linearCombination A c = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [(combined_hermitian A c self).eq, trace_combined_square]
  simp_rw [pairing]
  rw [← trace_combined_square B c, relation, Matrix.zero_mul, Matrix.trace_zero]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {K L : Type*} [Fintype K] [Fintype L]

def pairSum (A : CellLabel → Matrix K K ℂ) (i : Fin 4) : Matrix K K ℂ :=
  A (i,false) + A (i,true)

def plusSum (A : CellLabel → Matrix K K ℂ) : Matrix K K ℂ :=
  ∑ i : Fin 4, A (i,false)

omit [Fintype K] in
private theorem select_pair (A : CellLabel → Matrix K K ℂ) (i : Fin 4) :
    linearCombination A (fun a => if a.1=i then 1 else 0) = pairSum A i := by
  unfold linearCombination pairSum
  simp only [Fintype.sum_prod_type]
  simp [ite_smul, add_comm]

omit [Fintype K] in
private theorem select_plus (A : CellLabel → Matrix K K ℂ) :
    linearCombination A (fun a => if a.2 then 0 else 1) = plusSum A := by
  unfold linearCombination plusSum
  simp [Fintype.sum_prod_type]

omit [Fintype K] in
private theorem combine_sub (A : CellLabel → Matrix K K ℂ) (c d : CellLabel → ℝ) :
    linearCombination A (fun a => c a-d a) =
      linearCombination A c-linearCombination A d := by
  simp [linearCombination, sub_smul, Finset.sum_sub_distrib]

omit [Fintype K] in
private theorem combine_smul (A : CellLabel → Matrix K K ℂ) (r : ℝ) (c : CellLabel → ℝ) :
    linearCombination A (fun a => r*c a) = r • linearCombination A c := by
  simp [linearCombination,mul_smul,Finset.smul_sum]

/-- The common pair sum and scalar sum of the four positive factors
can be recovered from any Hermitian factorization of the same table. -/
theorem transport_pair_relations
    (A : CellLabel → Matrix K K ℂ) (B : CellLabel → Matrix L L ℂ) (r : ℝ)
    (selfA : ∀ a, (A a).IsHermitian) (selfB : ∀ a, (B a).IsHermitian)
    (gram : ∀ a b, trace (A a*A b)=trace (B a*B b))
    (pairB : ∀ i, pairSum B i = pairSum B 0)
    (relationB : plusSum B = r • pairSum B 0)
    (nonzeroB : pairSum B 0 ≠ 0) :
    (∀ i, pairSum A i = pairSum A 0) ∧
    plusSum A = r • pairSum A 0 ∧ pairSum A 0 ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := preserve_gram_relation A B
      (fun a => (if a.1=i then 1 else 0) - (if a.1=0 then 1 else 0))
      selfA gram (by rw [combine_sub, select_pair, select_pair, pairB, sub_self])
    rwa [combine_sub, select_pair, select_pair, sub_eq_zero] at h
  · have h := preserve_gram_relation A B
        (fun a => (if a.2 then 0 else 1) - r*(if a.1=0 then 1 else 0))
        selfA gram (by rw [combine_sub, select_plus, combine_smul, select_pair, relationB, sub_self])
    rwa [combine_sub, select_plus, combine_smul, select_pair, sub_eq_zero] at h
  · intro bad
    have h := preserve_gram_relation B A
      (fun a => if a.1=0 then 1 else 0) selfB (fun a b => (gram a b).symm)
      (by rwa [select_pair])
    apply nonzeroB
    rwa [select_pair] at h

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
