/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row13Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_13_61 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row13Part02.full_entry_13_61
   digest: Exact full_entry_13_61 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row13

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_13_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843237487502 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 61
    fullFactorRow13 fullFactorRow61 full_factor_row13_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_13_61 :
    IntegerResidualGenerated.K0.EntryIdentity 13 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 61
    172142765725633560 3480778782954 23843237487502
    (full_gram_row13_query 61) (full_residual_row13_query 61)
    complete_dot_13_61 (by decide +kernel)

theorem complete_dot_13_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843240407811 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 62
    fullFactorRow13 fullFactorRow62 full_factor_row13_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_13_62 :
    IntegerResidualGenerated.K0.EntryIdentity 13 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 62
    172142765725633560 (-17603189286903) 23843240407811
    (full_gram_row13_query 62) (full_residual_row13_query 62)
    complete_dot_13_62 (by decide +kernel)

theorem complete_dot_13_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551931767909 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 63
    fullFactorRow13 fullFactorRow63 full_factor_row13_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_13_63 :
    IntegerResidualGenerated.K0.EntryIdentity 13 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 63
    126720950987036340 (-12088755324657) 17551931767909
    (full_gram_row13_query 63) (full_residual_row13_query 63)
    complete_dot_13_63 (by decide +kernel)

theorem complete_dot_13_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 64 k) = 57589061827895 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 64
    fullFactorRow13 fullFactorRow64 full_factor_row13_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_13_64 :
    IntegerResidualGenerated.K0.EntryIdentity 13 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 64
    415779953383582884 (-296784083835) 57589061827895
    (full_gram_row13_query 64) (full_residual_row13_query 64)
    complete_dot_13_64 (by decide +kernel)

theorem complete_dot_13_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 65 k) = 57589061827895 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 65
    fullFactorRow13 fullFactorRow65 full_factor_row13_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_13_65 :
    IntegerResidualGenerated.K0.EntryIdentity 13 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 65
    415779953383582884 (-296784083835) 57589061827895
    (full_gram_row13_query 65) (full_residual_row13_query 65)
    complete_dot_13_65 (by decide +kernel)

theorem complete_dot_13_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 66 k) = 57589061827895 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 66
    fullFactorRow13 fullFactorRow66 full_factor_row13_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_13_66 :
    IntegerResidualGenerated.K0.EntryIdentity 13 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 66
    415779953383582884 (-296784083835) 57589061827895
    (full_gram_row13_query 66) (full_residual_row13_query 66)
    complete_dot_13_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
