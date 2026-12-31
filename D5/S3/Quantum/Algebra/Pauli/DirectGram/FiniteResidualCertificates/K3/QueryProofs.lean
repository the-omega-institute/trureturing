import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K3.QueryData
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.CachedQueries

/- Complete original entry, symmetry and dominance claims from actual lookup facts. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K3Queries

local instance : NeZero IntegerResidualGenerated.K3.dimension := ⟨by decide⟩

theorem entry (i j : Index) : IntegerResidualGenerated.K3.EntryIdentity i j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K3)
    gramValues factorValues residualValues gram_query factor_query residual_query i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem symmetric (i j : Index) :
    IntegerResidualGenerated.K3.rnum i j = IntegerResidualGenerated.K3.rnum j i := by
  simp only [residual_query]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem dominates (i : Index) : IntegerResidualGenerated.K3.RowDominates i := by
  apply CachedQueries.row_of_queries (b := IntegerResidualGenerated.K3) residualValues residual_query i
  fin_cases i <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K3Queries
