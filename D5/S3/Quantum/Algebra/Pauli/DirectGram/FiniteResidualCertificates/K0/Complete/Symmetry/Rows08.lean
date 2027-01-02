/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Symmetry/Rows08
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite complete_gram_symmetric_row08 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Symmetry/Rows08.complete_gram_symmetric_row08
   digest: Exact complete_gram_symmetric_row08 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.All

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row08 (j : Index) :
    IntegerResidualGenerated.K0.gnum 8 j = IntegerResidualGenerated.K0.gnum j 8 := by
  refine (complete_gram_query 8 j).trans
    (Eq.trans ?_ (complete_gram_query j 8).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row08 (j : Index) :
    IntegerResidualGenerated.K0.rnum 8 j = IntegerResidualGenerated.K0.rnum j 8 := by
  refine (complete_residual_query 8 j).trans
    (Eq.trans ?_ (complete_residual_query j 8).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row09 (j : Index) :
    IntegerResidualGenerated.K0.gnum 9 j = IntegerResidualGenerated.K0.gnum j 9 := by
  refine (complete_gram_query 9 j).trans
    (Eq.trans ?_ (complete_gram_query j 9).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row09 (j : Index) :
    IntegerResidualGenerated.K0.rnum 9 j = IntegerResidualGenerated.K0.rnum j 9 := by
  refine (complete_residual_query 9 j).trans
    (Eq.trans ?_ (complete_residual_query j 9).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row10 (j : Index) :
    IntegerResidualGenerated.K0.gnum 10 j = IntegerResidualGenerated.K0.gnum j 10 := by
  refine (complete_gram_query 10 j).trans
    (Eq.trans ?_ (complete_gram_query j 10).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row10 (j : Index) :
    IntegerResidualGenerated.K0.rnum 10 j = IntegerResidualGenerated.K0.rnum j 10 := by
  refine (complete_residual_query 10 j).trans
    (Eq.trans ?_ (complete_residual_query j 10).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row11 (j : Index) :
    IntegerResidualGenerated.K0.gnum 11 j = IntegerResidualGenerated.K0.gnum j 11 := by
  refine (complete_gram_query 11 j).trans
    (Eq.trans ?_ (complete_gram_query j 11).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row11 (j : Index) :
    IntegerResidualGenerated.K0.rnum 11 j = IntegerResidualGenerated.K0.rnum j 11 := by
  refine (complete_residual_query 11 j).trans
    (Eq.trans ?_ (complete_residual_query j 11).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row12 (j : Index) :
    IntegerResidualGenerated.K0.gnum 12 j = IntegerResidualGenerated.K0.gnum j 12 := by
  refine (complete_gram_query 12 j).trans
    (Eq.trans ?_ (complete_gram_query j 12).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row12 (j : Index) :
    IntegerResidualGenerated.K0.rnum 12 j = IntegerResidualGenerated.K0.rnum j 12 := by
  refine (complete_residual_query 12 j).trans
    (Eq.trans ?_ (complete_residual_query j 12).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row13 (j : Index) :
    IntegerResidualGenerated.K0.gnum 13 j = IntegerResidualGenerated.K0.gnum j 13 := by
  refine (complete_gram_query 13 j).trans
    (Eq.trans ?_ (complete_gram_query j 13).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row13 (j : Index) :
    IntegerResidualGenerated.K0.rnum 13 j = IntegerResidualGenerated.K0.rnum j 13 := by
  refine (complete_residual_query 13 j).trans
    (Eq.trans ?_ (complete_residual_query j 13).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row14 (j : Index) :
    IntegerResidualGenerated.K0.gnum 14 j = IntegerResidualGenerated.K0.gnum j 14 := by
  refine (complete_gram_query 14 j).trans
    (Eq.trans ?_ (complete_gram_query j 14).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row14 (j : Index) :
    IntegerResidualGenerated.K0.rnum 14 j = IntegerResidualGenerated.K0.rnum j 14 := by
  refine (complete_residual_query 14 j).trans
    (Eq.trans ?_ (complete_residual_query j 14).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row15 (j : Index) :
    IntegerResidualGenerated.K0.gnum 15 j = IntegerResidualGenerated.K0.gnum j 15 := by
  refine (complete_gram_query 15 j).trans
    (Eq.trans ?_ (complete_gram_query j 15).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row15 (j : Index) :
    IntegerResidualGenerated.K0.rnum 15 j = IntegerResidualGenerated.K0.rnum j 15 := by
  refine (complete_residual_query 15 j).trans
    (Eq.trans ?_ (complete_residual_query j 15).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
