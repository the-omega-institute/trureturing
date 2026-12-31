import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_65_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 65 k * IntegerResidualGenerated.H0.cnum 65 k) = 538254968896861 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 65 65
    factorRow65 factorRow65 factor_row65_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_65_65 :
    IntegerResidualGenerated.H0.EntryIdentity 65 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 65 65
    1033860157683250755 1917193059219948939 538254968896861
    (full_gram_row65_query 65) (full_residual_row65_query 65)
    complete_dot_65_65 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
