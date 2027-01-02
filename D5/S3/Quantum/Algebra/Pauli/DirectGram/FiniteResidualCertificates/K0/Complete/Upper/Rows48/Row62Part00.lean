/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row62Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_62_62 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row62Part00.full_entry_62_62
   digest: Exact full_entry_62_62 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row62

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_62_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 62 k * IntegerResidualGenerated.K0.cnum 62 k) = 159745042178605 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 62 62
    fullFactorRow62 fullFactorRow62 full_factor_row62_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_62_62 :
    IntegerResidualGenerated.K0.EntryIdentity 62 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 62 62
    1160542665345899385 7219722940945828335 159745042178605
    (full_gram_row62_query 62) (full_residual_row62_query 62)
    complete_dot_62_62 (by decide +kernel)

theorem complete_dot_62_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 62 k * IntegerResidualGenerated.K0.cnum 63 k) = 90385146898843 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 62 63
    fullFactorRow62 fullFactorRow63 full_factor_row62_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_62_63 :
    IntegerResidualGenerated.K0.EntryIdentity 62 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 62 63
    652560175251144105 (-67930156317639) 90385146898843
    (full_gram_row62_query 63) (full_residual_row62_query 63)
    complete_dot_62_63 (by decide +kernel)

theorem complete_dot_62_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 62 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551929977760 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 62 64
    fullFactorRow62 fullFactorRow64 full_factor_row62_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_62_64 :
    IntegerResidualGenerated.K0.EntryIdentity 62 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 62 64
    126720950987036340 835714091520 17551929977760
    (full_gram_row62_query 64) (full_residual_row62_query 64)
    complete_dot_62_64 (by decide +kernel)

theorem complete_dot_62_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 62 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551932468431 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 62 65
    fullFactorRow62 fullFactorRow65 full_factor_row62_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_62_65 :
    IntegerResidualGenerated.K0.EntryIdentity 62 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 62 65
    126720950987036340 (-17146365146163) 17551932468431
    (full_gram_row62_query 65) (full_residual_row62_query 65)
    complete_dot_62_65 (by decide +kernel)

theorem complete_dot_62_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 62 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551925726945 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 62 66
    fullFactorRow62 fullFactorRow66 full_factor_row62_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_62_66 :
    IntegerResidualGenerated.K0.EntryIdentity 62 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 62 66
    126720950987036340 31525633456515 17551925726945
    (full_gram_row62_query 66) (full_residual_row62_query 66)
    complete_dot_62_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
