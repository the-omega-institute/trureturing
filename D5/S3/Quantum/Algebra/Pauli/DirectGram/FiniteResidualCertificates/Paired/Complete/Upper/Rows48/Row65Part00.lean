/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row65Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row65Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_65_65
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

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

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_65_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 65 k * IntegerResidualGenerated.K0.cnum 65 k) = 159745047874092 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 65 65
    fullFactorRow65 fullFactorRow65 full_factor_row65_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_65_65 :
    IntegerResidualGenerated.K0.EntryIdentity 65 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 65 65
    1160542665345899385 7219681820822563884 159745047874092
    (full_gram_row65_query 65) (full_residual_row65_query 65)
    complete_dot_65_65 (by decide +kernel)

theorem complete_dot_65_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 65 k * IntegerResidualGenerated.K0.cnum 66 k) = 90385148323829 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 65 66
    fullFactorRow65 fullFactorRow66 full_factor_row65_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_65_66 :
    IntegerResidualGenerated.K0.EntryIdentity 65 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 65 66
    652560175251144105 (-78218231765817) 90385148323829
    (full_gram_row65_query 66) (full_residual_row65_query 66)
    complete_dot_65_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
