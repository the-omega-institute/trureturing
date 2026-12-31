/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row40Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_40_64 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row40Part01.full_entry_40_64
   digest: Exact full_entry_40_64 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row40

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_40_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843235908104 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 64
    fullFactorRow40 fullFactorRow64 full_factor_row40_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_40_64 :
    IntegerResidualGenerated.K0.EntryIdentity 40 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 64
    172142765725633560 14883673819608 23843235908104
    (full_gram_row40_query 64) (full_residual_row40_query 64)
    complete_dot_40_64 (by decide +kernel)

theorem complete_dot_40_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843230271224 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 65
    fullFactorRow40 fullFactorRow65 full_factor_row40_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_40_65 :
    IntegerResidualGenerated.K0.EntryIdentity 40 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 65
    172142765725633560 55580667847848 23843230271224
    (full_gram_row40_query 65) (full_residual_row40_query 65)
    complete_dot_40_65 (by decide +kernel)

theorem complete_dot_40_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 40 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843229990622 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 40 66
    fullFactorRow40 fullFactorRow66 full_factor_row40_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_40_66 :
    IntegerResidualGenerated.K0.EntryIdentity 40 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 40 66
    172142765725633560 57606550591194 23843229990622
    (full_gram_row40_query 66) (full_residual_row40_query 66)
    complete_dot_40_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
