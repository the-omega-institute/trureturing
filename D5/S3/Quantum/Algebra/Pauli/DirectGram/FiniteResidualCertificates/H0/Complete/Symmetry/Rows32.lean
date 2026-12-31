/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Symmetry/Rows32
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite complete_gram_symmetric_row32 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Symmetry/Rows32.complete_gram_symmetric_row32
   digest: Exact complete_gram_symmetric_row32 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.All

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row32 (j : Index) :
    IntegerResidualGenerated.H0.gnum 32 j = IntegerResidualGenerated.H0.gnum j 32 := by
  refine (complete_gram_query 32 j).trans
    (Eq.trans ?_ (complete_gram_query j 32).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row32 (j : Index) :
    IntegerResidualGenerated.H0.rnum 32 j = IntegerResidualGenerated.H0.rnum j 32 := by
  refine (complete_residual_query 32 j).trans
    (Eq.trans ?_ (complete_residual_query j 32).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row33 (j : Index) :
    IntegerResidualGenerated.H0.gnum 33 j = IntegerResidualGenerated.H0.gnum j 33 := by
  refine (complete_gram_query 33 j).trans
    (Eq.trans ?_ (complete_gram_query j 33).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row33 (j : Index) :
    IntegerResidualGenerated.H0.rnum 33 j = IntegerResidualGenerated.H0.rnum j 33 := by
  refine (complete_residual_query 33 j).trans
    (Eq.trans ?_ (complete_residual_query j 33).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row34 (j : Index) :
    IntegerResidualGenerated.H0.gnum 34 j = IntegerResidualGenerated.H0.gnum j 34 := by
  refine (complete_gram_query 34 j).trans
    (Eq.trans ?_ (complete_gram_query j 34).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row34 (j : Index) :
    IntegerResidualGenerated.H0.rnum 34 j = IntegerResidualGenerated.H0.rnum j 34 := by
  refine (complete_residual_query 34 j).trans
    (Eq.trans ?_ (complete_residual_query j 34).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row35 (j : Index) :
    IntegerResidualGenerated.H0.gnum 35 j = IntegerResidualGenerated.H0.gnum j 35 := by
  refine (complete_gram_query 35 j).trans
    (Eq.trans ?_ (complete_gram_query j 35).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row35 (j : Index) :
    IntegerResidualGenerated.H0.rnum 35 j = IntegerResidualGenerated.H0.rnum j 35 := by
  refine (complete_residual_query 35 j).trans
    (Eq.trans ?_ (complete_residual_query j 35).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row36 (j : Index) :
    IntegerResidualGenerated.H0.gnum 36 j = IntegerResidualGenerated.H0.gnum j 36 := by
  refine (complete_gram_query 36 j).trans
    (Eq.trans ?_ (complete_gram_query j 36).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row36 (j : Index) :
    IntegerResidualGenerated.H0.rnum 36 j = IntegerResidualGenerated.H0.rnum j 36 := by
  refine (complete_residual_query 36 j).trans
    (Eq.trans ?_ (complete_residual_query j 36).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row37 (j : Index) :
    IntegerResidualGenerated.H0.gnum 37 j = IntegerResidualGenerated.H0.gnum j 37 := by
  refine (complete_gram_query 37 j).trans
    (Eq.trans ?_ (complete_gram_query j 37).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row37 (j : Index) :
    IntegerResidualGenerated.H0.rnum 37 j = IntegerResidualGenerated.H0.rnum j 37 := by
  refine (complete_residual_query 37 j).trans
    (Eq.trans ?_ (complete_residual_query j 37).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row38 (j : Index) :
    IntegerResidualGenerated.H0.gnum 38 j = IntegerResidualGenerated.H0.gnum j 38 := by
  refine (complete_gram_query 38 j).trans
    (Eq.trans ?_ (complete_gram_query j 38).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row38 (j : Index) :
    IntegerResidualGenerated.H0.rnum 38 j = IntegerResidualGenerated.H0.rnum j 38 := by
  refine (complete_residual_query 38 j).trans
    (Eq.trans ?_ (complete_residual_query j 38).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row39 (j : Index) :
    IntegerResidualGenerated.H0.gnum 39 j = IntegerResidualGenerated.H0.gnum j 39 := by
  refine (complete_gram_query 39 j).trans
    (Eq.trans ?_ (complete_gram_query j 39).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row39 (j : Index) :
    IntegerResidualGenerated.H0.rnum 39 j = IntegerResidualGenerated.H0.rnum j 39 := by
  refine (complete_residual_query 39 j).trans
    (Eq.trans ?_ (complete_residual_query j 39).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
