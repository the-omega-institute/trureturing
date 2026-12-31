/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row14Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_14_62 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row14Part02.full_entry_14_62
   digest: Exact full_entry_14_62 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row14

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_14_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843235074668 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 62
    fullFactorRow14 fullFactorRow62 full_factor_row14_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_14_62 :
    IntegerResidualGenerated.K0.EntryIdentity 14 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 62
    172142765725633560 20900892549636 23843235074668
    (full_gram_row14_query 62) (full_residual_row14_query 62)
    complete_dot_14_62 (by decide +kernel)

theorem complete_dot_14_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551927144038 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 63
    fullFactorRow14 fullFactorRow63 full_factor_row14_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_14_63 :
    IntegerResidualGenerated.K0.EntryIdentity 14 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 63
    126720950987036340 21294543676626 17551927144038
    (full_gram_row14_query 63) (full_residual_row14_query 63)
    complete_dot_14_63 (by decide +kernel)

theorem complete_dot_14_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 64 k) = 57589065189446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 64
    fullFactorRow14 fullFactorRow64 full_factor_row14_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_14_64 :
    IntegerResidualGenerated.K0.EntryIdentity 14 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 64
    415779953383582884 (-24566419231758) 57589065189446
    (full_gram_row14_query 64) (full_residual_row14_query 64)
    complete_dot_14_64 (by decide +kernel)

theorem complete_dot_14_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 65 k) = 57589065189446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 65
    fullFactorRow14 fullFactorRow65 full_factor_row14_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_14_65 :
    IntegerResidualGenerated.K0.EntryIdentity 14 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 65
    415779953383582884 (-24566419231758) 57589065189446
    (full_gram_row14_query 65) (full_residual_row14_query 65)
    complete_dot_14_65 (by decide +kernel)

theorem complete_dot_14_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 66 k) = 57589065189446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 66
    fullFactorRow14 fullFactorRow66 full_factor_row14_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_14_66 :
    IntegerResidualGenerated.K0.EntryIdentity 14 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 66
    415779953383582884 (-24566419231758) 57589065189446
    (full_gram_row14_query 66) (full_residual_row14_query 66)
    complete_dot_14_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
