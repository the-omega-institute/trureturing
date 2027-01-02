/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row10Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_10_58 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row10Part02.full_entry_10_58
   digest: Exact full_entry_10_58 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row10

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_10_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843244672338 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 58
    fullFactorRow10 fullFactorRow58 full_factor_row10_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_10_58 :
    IntegerResidualGenerated.K0.EntryIdentity 10 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 58
    172142765725633560 (-48392106179274) 23843244672338
    (full_gram_row10_query 58) (full_residual_row10_query 58)
    complete_dot_10_58 (by decide +kernel)

theorem complete_dot_10_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 59 k) = 17551923975036 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 59
    fullFactorRow10 fullFactorRow59 full_factor_row10_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_10_59 :
    IntegerResidualGenerated.K0.EntryIdentity 10 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 59
    126720950987036340 44174018753172 17551923975036
    (full_gram_row10_query 59) (full_residual_row10_query 59)
    complete_dot_10_59 (by decide +kernel)

theorem complete_dot_10_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843240955461 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 60
    fullFactorRow10 fullFactorRow60 full_factor_row10_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_10_60 :
    IntegerResidualGenerated.K0.EntryIdentity 10 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 60
    172142765725633560 (-21557097970353) 23843240955461
    (full_gram_row10_query 60) (full_residual_row10_query 60)
    complete_dot_10_60 (by decide +kernel)

theorem complete_dot_10_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843239750530 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 61
    fullFactorRow10 fullFactorRow61 full_factor_row10_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_10_61 :
    IntegerResidualGenerated.K0.EntryIdentity 10 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 61
    172142765725633560 (-12857769669690) 23843239750530
    (full_gram_row10_query 61) (full_residual_row10_query 61)
    complete_dot_10_61 (by decide +kernel)

theorem complete_dot_10_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 62 k) = 17551926671395 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 62
    fullFactorRow10 fullFactorRow62 full_factor_row10_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_10_62 :
    IntegerResidualGenerated.K0.EntryIdentity 10 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 62
    126720950987036340 24706918846665 17551926671395
    (full_gram_row10_query 62) (full_residual_row10_query 62)
    complete_dot_10_62 (by decide +kernel)

theorem complete_dot_10_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843237675139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 63
    fullFactorRow10 fullFactorRow63 full_factor_row10_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_10_63 :
    IntegerResidualGenerated.K0.EntryIdentity 10 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 63
    172142765725633560 2126082236553 23843237675139
    (full_gram_row10_query 63) (full_residual_row10_query 63)
    complete_dot_10_63 (by decide +kernel)

theorem complete_dot_10_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 64 k) = 57589060861872 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 64
    fullFactorRow10 fullFactorRow64 full_factor_row10_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_10_64 :
    IntegerResidualGenerated.K0.EntryIdentity 10 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 64
    415779953383582884 6677682688944 57589060861872
    (full_gram_row10_query 64) (full_residual_row10_query 64)
    complete_dot_10_64 (by decide +kernel)

theorem complete_dot_10_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 65 k) = 57589060861872 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 65
    fullFactorRow10 fullFactorRow65 full_factor_row10_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_10_65 :
    IntegerResidualGenerated.K0.EntryIdentity 10 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 65
    415779953383582884 6677682688944 57589060861872
    (full_gram_row10_query 65) (full_residual_row10_query 65)
    complete_dot_10_65 (by decide +kernel)

theorem complete_dot_10_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 66 k) = 57589060861872 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 66
    fullFactorRow10 fullFactorRow66 full_factor_row10_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_10_66 :
    IntegerResidualGenerated.K0.EntryIdentity 10 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 66
    415779953383582884 6677682688944 57589060861872
    (full_gram_row10_query 66) (full_residual_row10_query 66)
    complete_dot_10_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
