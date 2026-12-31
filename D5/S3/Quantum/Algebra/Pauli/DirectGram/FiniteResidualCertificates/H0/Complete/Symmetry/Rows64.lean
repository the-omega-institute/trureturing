import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.All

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
