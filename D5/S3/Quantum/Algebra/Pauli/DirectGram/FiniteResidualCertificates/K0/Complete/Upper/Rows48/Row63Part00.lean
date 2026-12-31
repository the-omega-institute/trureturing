/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row63Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_63_63 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row63Part00.full_entry_63_63
   digest: Exact full_entry_63_63 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row63

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_63_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 63 k * IntegerResidualGenerated.K0.cnum 63 k) = 159745045557025 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 63 63
    fullFactorRow63 fullFactorRow63 full_factor_row63_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_63_63 :
    IntegerResidualGenerated.K0.EntryIdentity 63 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 63 63
    1160542665345899385 7219698549520329675 159745045557025
    (full_gram_row63_query 63) (full_residual_row63_query 63)
    complete_dot_63_63 (by decide +kernel)

theorem complete_dot_63_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 63 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551928108993 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 63 64
    fullFactorRow63 fullFactorRow64 full_factor_row63_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_63_64 :
    IntegerResidualGenerated.K0.EntryIdentity 63 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 63 64
    126720950987036340 14327787621411 17551928108993
    (full_gram_row63_query 64) (full_residual_row63_query 64)
    complete_dot_63_64 (by decide +kernel)

theorem complete_dot_63_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 63 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551931939700 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 63 65
    fullFactorRow63 fullFactorRow65 full_factor_row63_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_63_65 :
    IntegerResidualGenerated.K0.EntryIdentity 63 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 63 65
    126720950987036340 (-13329047348100) 17551931939700
    (full_gram_row63_query 65) (full_residual_row63_query 65)
    complete_dot_63_65 (by decide +kernel)

theorem complete_dot_63_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 63 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551925670799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 63 66
    fullFactorRow63 fullFactorRow66 full_factor_row63_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_63_66 :
    IntegerResidualGenerated.K0.EntryIdentity 63 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 63 66
    126720950987036340 31930994831373 17551925670799
    (full_gram_row63_query 66) (full_residual_row63_query 66)
    complete_dot_63_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
