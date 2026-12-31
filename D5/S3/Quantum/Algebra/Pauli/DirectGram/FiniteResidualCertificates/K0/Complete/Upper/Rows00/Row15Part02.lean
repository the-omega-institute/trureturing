/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row15Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_15_63 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row15Part02.full_entry_15_63
   digest: Exact full_entry_15_63 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row15

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_15_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551928254973 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 63
    fullFactorRow15 fullFactorRow63 full_factor_row15_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_15_63 :
    IntegerResidualGenerated.K0.EntryIdentity 15 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 63
    126720950987036340 13273845158871 17551928254973
    (full_gram_row15_query 63) (full_residual_row15_query 63)
    complete_dot_15_63 (by decide +kernel)

theorem complete_dot_15_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 64 k) = 57589064503156 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 64
    fullFactorRow15 fullFactorRow64 full_factor_row15_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_15_64 :
    IntegerResidualGenerated.K0.EntryIdentity 15 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 64
    415779953383582884 (-19611561219588) 57589064503156
    (full_gram_row15_query 64) (full_residual_row15_query 64)
    complete_dot_15_64 (by decide +kernel)

theorem complete_dot_15_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 65 k) = 57589064503156 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 65
    fullFactorRow15 fullFactorRow65 full_factor_row15_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_15_65 :
    IntegerResidualGenerated.K0.EntryIdentity 15 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 65
    415779953383582884 (-19611561219588) 57589064503156
    (full_gram_row15_query 65) (full_residual_row15_query 65)
    complete_dot_15_65 (by decide +kernel)

theorem complete_dot_15_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 66 k) = 57589064503156 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 66
    fullFactorRow15 fullFactorRow66 full_factor_row15_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_15_66 :
    IntegerResidualGenerated.K0.EntryIdentity 15 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 66
    415779953383582884 (-19611561219588) 57589064503156
    (full_gram_row15_query 66) (full_residual_row15_query 66)
    complete_dot_15_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
