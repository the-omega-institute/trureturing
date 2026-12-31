/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row39Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_39_63 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row39Part01.full_entry_39_63
   digest: Exact full_entry_39_63 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_39_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 63 k) = 984652771304 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 63
    fullFactorRow39 fullFactorRow63 full_factor_row39_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_39_63 :
    IntegerResidualGenerated.H0.EntryIdentity 39 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 63
    1887770547152490 (-6730644310104) 984652771304
    (full_gram_row39_query 63) (full_residual_row39_query 63)
    complete_dot_39_63 (by decide +kernel)

theorem complete_dot_39_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 64 k) = 984648974099 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 64
    fullFactorRow39 fullFactorRow64 full_factor_row39_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_39_64 :
    IntegerResidualGenerated.H0.EntryIdentity 39 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 64
    1887770547152490 549360913101 984648974099
    (full_gram_row39_query 64) (full_residual_row39_query 64)
    complete_dot_39_64 (by decide +kernel)

theorem complete_dot_39_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 65 k) = 984648371539 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 65
    fullFactorRow39 factorRow65 full_factor_row39_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_39_65 :
    IntegerResidualGenerated.H0.EntryIdentity 39 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 65
    1887770547152490 1704589547661 984648371539
    (full_gram_row39_query 65) (full_residual_row39_query 65)
    complete_dot_39_65 (by decide +kernel)

theorem complete_dot_39_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 66 k) = 984644794996 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 66
    fullFactorRow39 factorRow66 full_factor_row39_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_39_66 :
    IntegerResidualGenerated.H0.EntryIdentity 39 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 66
    1887770547152490 8561541363804 984644794996
    (full_gram_row39_query 66) (full_residual_row39_query 66)
    complete_dot_39_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
