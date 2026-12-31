/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Symmetry/Rows56
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite complete_gram_symmetric_row56 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Symmetry/Rows56.complete_gram_symmetric_row56
   digest: Exact complete_gram_symmetric_row56 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.All

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row56 (j : Index) :
    IntegerResidualGenerated.H0.gnum 56 j = IntegerResidualGenerated.H0.gnum j 56 := by
  refine (complete_gram_query 56 j).trans
    (Eq.trans ?_ (complete_gram_query j 56).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row56 (j : Index) :
    IntegerResidualGenerated.H0.rnum 56 j = IntegerResidualGenerated.H0.rnum j 56 := by
  refine (complete_residual_query 56 j).trans
    (Eq.trans ?_ (complete_residual_query j 56).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row57 (j : Index) :
    IntegerResidualGenerated.H0.gnum 57 j = IntegerResidualGenerated.H0.gnum j 57 := by
  refine (complete_gram_query 57 j).trans
    (Eq.trans ?_ (complete_gram_query j 57).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row57 (j : Index) :
    IntegerResidualGenerated.H0.rnum 57 j = IntegerResidualGenerated.H0.rnum j 57 := by
  refine (complete_residual_query 57 j).trans
    (Eq.trans ?_ (complete_residual_query j 57).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row58 (j : Index) :
    IntegerResidualGenerated.H0.gnum 58 j = IntegerResidualGenerated.H0.gnum j 58 := by
  refine (complete_gram_query 58 j).trans
    (Eq.trans ?_ (complete_gram_query j 58).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row58 (j : Index) :
    IntegerResidualGenerated.H0.rnum 58 j = IntegerResidualGenerated.H0.rnum j 58 := by
  refine (complete_residual_query 58 j).trans
    (Eq.trans ?_ (complete_residual_query j 58).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row59 (j : Index) :
    IntegerResidualGenerated.H0.gnum 59 j = IntegerResidualGenerated.H0.gnum j 59 := by
  refine (complete_gram_query 59 j).trans
    (Eq.trans ?_ (complete_gram_query j 59).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row59 (j : Index) :
    IntegerResidualGenerated.H0.rnum 59 j = IntegerResidualGenerated.H0.rnum j 59 := by
  refine (complete_residual_query 59 j).trans
    (Eq.trans ?_ (complete_residual_query j 59).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row60 (j : Index) :
    IntegerResidualGenerated.H0.gnum 60 j = IntegerResidualGenerated.H0.gnum j 60 := by
  refine (complete_gram_query 60 j).trans
    (Eq.trans ?_ (complete_gram_query j 60).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row60 (j : Index) :
    IntegerResidualGenerated.H0.rnum 60 j = IntegerResidualGenerated.H0.rnum j 60 := by
  refine (complete_residual_query 60 j).trans
    (Eq.trans ?_ (complete_residual_query j 60).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row61 (j : Index) :
    IntegerResidualGenerated.H0.gnum 61 j = IntegerResidualGenerated.H0.gnum j 61 := by
  refine (complete_gram_query 61 j).trans
    (Eq.trans ?_ (complete_gram_query j 61).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row61 (j : Index) :
    IntegerResidualGenerated.H0.rnum 61 j = IntegerResidualGenerated.H0.rnum j 61 := by
  refine (complete_residual_query 61 j).trans
    (Eq.trans ?_ (complete_residual_query j 61).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row62 (j : Index) :
    IntegerResidualGenerated.H0.gnum 62 j = IntegerResidualGenerated.H0.gnum j 62 := by
  refine (complete_gram_query 62 j).trans
    (Eq.trans ?_ (complete_gram_query j 62).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row62 (j : Index) :
    IntegerResidualGenerated.H0.rnum 62 j = IntegerResidualGenerated.H0.rnum j 62 := by
  refine (complete_residual_query 62 j).trans
    (Eq.trans ?_ (complete_residual_query j 62).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row63 (j : Index) :
    IntegerResidualGenerated.H0.gnum 63 j = IntegerResidualGenerated.H0.gnum j 63 := by
  refine (complete_gram_query 63 j).trans
    (Eq.trans ?_ (complete_gram_query j 63).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row63 (j : Index) :
    IntegerResidualGenerated.H0.rnum 63 j = IntegerResidualGenerated.H0.rnum j 63 := by
  refine (complete_residual_query 63 j).trans
    (Eq.trans ?_ (complete_residual_query j 63).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
