/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Symmetry/Rows40
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite complete_gram_symmetric_row40 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Symmetry/Rows40.complete_gram_symmetric_row40
   digest: Exact complete_gram_symmetric_row40 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.All

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row40 (j : Index) :
    IntegerResidualGenerated.H0.gnum 40 j = IntegerResidualGenerated.H0.gnum j 40 := by
  refine (complete_gram_query 40 j).trans
    (Eq.trans ?_ (complete_gram_query j 40).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row40 (j : Index) :
    IntegerResidualGenerated.H0.rnum 40 j = IntegerResidualGenerated.H0.rnum j 40 := by
  refine (complete_residual_query 40 j).trans
    (Eq.trans ?_ (complete_residual_query j 40).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row41 (j : Index) :
    IntegerResidualGenerated.H0.gnum 41 j = IntegerResidualGenerated.H0.gnum j 41 := by
  refine (complete_gram_query 41 j).trans
    (Eq.trans ?_ (complete_gram_query j 41).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row41 (j : Index) :
    IntegerResidualGenerated.H0.rnum 41 j = IntegerResidualGenerated.H0.rnum j 41 := by
  refine (complete_residual_query 41 j).trans
    (Eq.trans ?_ (complete_residual_query j 41).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row42 (j : Index) :
    IntegerResidualGenerated.H0.gnum 42 j = IntegerResidualGenerated.H0.gnum j 42 := by
  refine (complete_gram_query 42 j).trans
    (Eq.trans ?_ (complete_gram_query j 42).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row42 (j : Index) :
    IntegerResidualGenerated.H0.rnum 42 j = IntegerResidualGenerated.H0.rnum j 42 := by
  refine (complete_residual_query 42 j).trans
    (Eq.trans ?_ (complete_residual_query j 42).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row43 (j : Index) :
    IntegerResidualGenerated.H0.gnum 43 j = IntegerResidualGenerated.H0.gnum j 43 := by
  refine (complete_gram_query 43 j).trans
    (Eq.trans ?_ (complete_gram_query j 43).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row43 (j : Index) :
    IntegerResidualGenerated.H0.rnum 43 j = IntegerResidualGenerated.H0.rnum j 43 := by
  refine (complete_residual_query 43 j).trans
    (Eq.trans ?_ (complete_residual_query j 43).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row44 (j : Index) :
    IntegerResidualGenerated.H0.gnum 44 j = IntegerResidualGenerated.H0.gnum j 44 := by
  refine (complete_gram_query 44 j).trans
    (Eq.trans ?_ (complete_gram_query j 44).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row44 (j : Index) :
    IntegerResidualGenerated.H0.rnum 44 j = IntegerResidualGenerated.H0.rnum j 44 := by
  refine (complete_residual_query 44 j).trans
    (Eq.trans ?_ (complete_residual_query j 44).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row45 (j : Index) :
    IntegerResidualGenerated.H0.gnum 45 j = IntegerResidualGenerated.H0.gnum j 45 := by
  refine (complete_gram_query 45 j).trans
    (Eq.trans ?_ (complete_gram_query j 45).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row45 (j : Index) :
    IntegerResidualGenerated.H0.rnum 45 j = IntegerResidualGenerated.H0.rnum j 45 := by
  refine (complete_residual_query 45 j).trans
    (Eq.trans ?_ (complete_residual_query j 45).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row46 (j : Index) :
    IntegerResidualGenerated.H0.gnum 46 j = IntegerResidualGenerated.H0.gnum j 46 := by
  refine (complete_gram_query 46 j).trans
    (Eq.trans ?_ (complete_gram_query j 46).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row46 (j : Index) :
    IntegerResidualGenerated.H0.rnum 46 j = IntegerResidualGenerated.H0.rnum j 46 := by
  refine (complete_residual_query 46 j).trans
    (Eq.trans ?_ (complete_residual_query j 46).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row47 (j : Index) :
    IntegerResidualGenerated.H0.gnum 47 j = IntegerResidualGenerated.H0.gnum j 47 := by
  refine (complete_gram_query 47 j).trans
    (Eq.trans ?_ (complete_gram_query j 47).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row47 (j : Index) :
    IntegerResidualGenerated.H0.rnum 47 j = IntegerResidualGenerated.H0.rnum j 47 := by
  refine (complete_residual_query 47 j).trans
    (Eq.trans ?_ (complete_residual_query j 47).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
