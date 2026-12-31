/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row41Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_41_65 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row41Part01.full_entry_41_65
   digest: Exact full_entry_41_65 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row41

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_41_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843237236229 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 65
    fullFactorRow41 fullFactorRow65 full_factor_row41_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_41_65 :
    IntegerResidualGenerated.K0.EntryIdentity 41 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 65
    172142765725633560 5294912803983 23843237236229
    (full_gram_row41_query 65) (full_residual_row41_query 65)
    complete_dot_41_65 (by decide +kernel)

theorem complete_dot_41_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843234461827 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 66
    fullFactorRow41 fullFactorRow66 full_factor_row41_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_41_66 :
    IntegerResidualGenerated.K0.EntryIdentity 41 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 66
    172142765725633560 25325465454729 23843234461827
    (full_gram_row41_query 66) (full_residual_row41_query 66)
    complete_dot_41_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
