/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows64
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows64.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_gram_symmetric_row64
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.All

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row64 (j : Index) :
    IntegerResidualGenerated.H0.gnum 64 j = IntegerResidualGenerated.H0.gnum j 64 := by
  refine (complete_gram_query 64 j).trans
    (Eq.trans ?_ (complete_gram_query j 64).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row64 (j : Index) :
    IntegerResidualGenerated.H0.rnum 64 j = IntegerResidualGenerated.H0.rnum j 64 := by
  refine (complete_residual_query 64 j).trans
    (Eq.trans ?_ (complete_residual_query j 64).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row65 (j : Index) :
    IntegerResidualGenerated.H0.gnum 65 j = IntegerResidualGenerated.H0.gnum j 65 := by
  refine (complete_gram_query 65 j).trans
    (Eq.trans ?_ (complete_gram_query j 65).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row65 (j : Index) :
    IntegerResidualGenerated.H0.rnum 65 j = IntegerResidualGenerated.H0.rnum j 65 := by
  refine (complete_residual_query 65 j).trans
    (Eq.trans ?_ (complete_residual_query j 65).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row66 (j : Index) :
    IntegerResidualGenerated.H0.gnum 66 j = IntegerResidualGenerated.H0.gnum j 66 := by
  refine (complete_gram_query 66 j).trans
    (Eq.trans ?_ (complete_gram_query j 66).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row66 (j : Index) :
    IntegerResidualGenerated.H0.rnum 66 j = IntegerResidualGenerated.H0.rnum j 66 := by
  refine (complete_residual_query 66 j).trans
    (Eq.trans ?_ (complete_residual_query j 66).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row64 (j : Index) :
    IntegerResidualGenerated.K0.gnum 64 j = IntegerResidualGenerated.K0.gnum j 64 := by
  refine (complete_gram_query 64 j).trans
    (Eq.trans ?_ (complete_gram_query j 64).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row64 (j : Index) :
    IntegerResidualGenerated.K0.rnum 64 j = IntegerResidualGenerated.K0.rnum j 64 := by
  refine (complete_residual_query 64 j).trans
    (Eq.trans ?_ (complete_residual_query j 64).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row65 (j : Index) :
    IntegerResidualGenerated.K0.gnum 65 j = IntegerResidualGenerated.K0.gnum j 65 := by
  refine (complete_gram_query 65 j).trans
    (Eq.trans ?_ (complete_gram_query j 65).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row65 (j : Index) :
    IntegerResidualGenerated.K0.rnum 65 j = IntegerResidualGenerated.K0.rnum j 65 := by
  refine (complete_residual_query 65 j).trans
    (Eq.trans ?_ (complete_residual_query j 65).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row66 (j : Index) :
    IntegerResidualGenerated.K0.gnum 66 j = IntegerResidualGenerated.K0.gnum j 66 := by
  refine (complete_gram_query 66 j).trans
    (Eq.trans ?_ (complete_gram_query j 66).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row66 (j : Index) :
    IntegerResidualGenerated.K0.rnum 66 j = IntegerResidualGenerated.K0.rnum j 66 := by
  refine (complete_residual_query 66 j).trans
    (Eq.trans ?_ (complete_residual_query j 66).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
