/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row16Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_16_64 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row16Part02.full_entry_16_64
   digest: Exact full_entry_16_64 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_16_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 64 k) = (-70623367090529) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 64
    fullFactorRow16 fullFactorRow64 full_factor_row16_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_16_64 :
    IntegerResidualGenerated.H0.EntryIdentity 16 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 64
    (-135399175439062260) 14570267029329 (-70623367090529)
    (full_gram_row16_query 64) (full_residual_row16_query 64)
    complete_dot_16_64 (by decide +kernel)

theorem complete_dot_16_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 65 k) = 18031313470015 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 65
    fullFactorRow16 factorRow65 full_factor_row16_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_16_65 :
    IntegerResidualGenerated.H0.EntryIdentity 16 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 65
    34569671460686817 19244660588985 18031313470015
    (full_gram_row16_query 65) (full_residual_row16_query 65)
    complete_dot_16_65 (by decide +kernel)

theorem complete_dot_16_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 66 k) = 18031313470015 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 66
    fullFactorRow16 factorRow66 full_factor_row16_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_16_66 :
    IntegerResidualGenerated.H0.EntryIdentity 16 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 66
    34569671460686817 19244660588985 18031313470015
    (full_gram_row16_query 66) (full_residual_row16_query 66)
    complete_dot_16_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
