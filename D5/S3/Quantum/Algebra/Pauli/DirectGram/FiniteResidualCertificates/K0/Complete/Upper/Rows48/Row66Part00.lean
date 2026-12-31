import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row66

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_66_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 66 k * IntegerResidualGenerated.K0.cnum 66 k) = 159745046173535 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 66 66
    fullFactorRow66 fullFactorRow66 full_factor_row66_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_66_66 :
    IntegerResidualGenerated.K0.EntryIdentity 66 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 66 66
    1160542665345899385 7219694098458077445 159745046173535
    (full_gram_row66_query 66) (full_residual_row66_query 66)
    complete_dot_66_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
