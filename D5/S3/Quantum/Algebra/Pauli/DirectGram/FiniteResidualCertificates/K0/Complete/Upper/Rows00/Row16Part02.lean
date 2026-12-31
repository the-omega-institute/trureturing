/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row16Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_16_64 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row16Part02.full_entry_16_64
   digest: Exact full_entry_16_64 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row16

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_16_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 64 k) = (-112905103384755) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 64
    fullFactorRow16 fullFactorRow64 full_factor_row16_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_16_64 :
    IntegerResidualGenerated.K0.EntryIdentity 16 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 64
    (-815149241816210840) (-24836748079385) (-112905103384755)
    (full_gram_row16_query 64) (full_residual_row16_query 64)
    complete_dot_16_64 (by decide +kernel)

theorem complete_dot_16_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 65 k) = (-65128774284169) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 65
    fullFactorRow16 fullFactorRow65 full_factor_row16_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_16_65 :
    IntegerResidualGenerated.K0.EntryIdentity 16 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 65
    (-470215009082123910) (-42982186236363) (-65128774284169)
    (full_gram_row16_query 65) (full_residual_row16_query 65)
    complete_dot_16_65 (by decide +kernel)

theorem complete_dot_16_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 66 k) = (-65128774284169) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 66
    fullFactorRow16 fullFactorRow66 full_factor_row16_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_16_66 :
    IntegerResidualGenerated.K0.EntryIdentity 16 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 66
    (-470215009082123910) (-42982186236363) (-65128774284169)
    (full_gram_row16_query 66) (full_residual_row16_query 66)
    complete_dot_16_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
