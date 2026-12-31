import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row18

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_18_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843235763543 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 66
    fullFactorRow18 fullFactorRow66 full_factor_row18_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_18_66 :
    IntegerResidualGenerated.K0.EntryIdentity 18 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 66
    172142765725633560 15927371424261 23843235763543
    (full_gram_row18_query 66) (full_residual_row18_query 66)
    complete_dot_18_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
