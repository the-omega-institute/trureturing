/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row42Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_42_66 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row42Part01.full_entry_42_66
   digest: Exact full_entry_42_66 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row42

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_42_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843234398037 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 66
    fullFactorRow42 fullFactorRow66 full_factor_row42_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_42_66 :
    IntegerResidualGenerated.K0.EntryIdentity 42 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 66
    172142765725633560 25786014774399 23843234398037
    (full_gram_row42_query 66) (full_residual_row42_query 66)
    complete_dot_42_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
