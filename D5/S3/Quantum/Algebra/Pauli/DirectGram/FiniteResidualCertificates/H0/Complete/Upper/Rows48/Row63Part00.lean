/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row63Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_63_63 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row63Part00.full_entry_63_63
   digest: Exact full_entry_63_63 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_63_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 63 k * IntegerResidualGenerated.H0.cnum 63 k) = 538254949358690 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 63 63
    fullFactorRow63 fullFactorRow63 full_factor_row63_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_63_63 :
    IntegerResidualGenerated.H0.EntryIdentity 63 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 63 63
    1033860157683250755 1917230517820928310 538254949358690
    (full_gram_row63_query 63) (full_residual_row63_query 63)
    complete_dot_63_63 (by decide +kernel)

theorem complete_dot_63_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 63 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535410072828) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 63 64
    fullFactorRow63 fullFactorRow64 full_factor_row63_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_63_64 :
    IntegerResidualGenerated.H0.EntryIdentity 63 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 63 64
    (-87300526805747190) 6921288724428 (-45535410072828)
    (full_gram_row63_query 64) (full_residual_row63_query 64)
    complete_dot_63_64 (by decide +kernel)

theorem complete_dot_63_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 63 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535412279128) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 63 65
    fullFactorRow63 factorRow65 full_factor_row63_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_63_65 :
    IntegerResidualGenerated.H0.EntryIdentity 63 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 63 65
    (-87300526805747190) 11151209290728 (-45535412279128)
    (full_gram_row63_query 65) (full_residual_row63_query 65)
    complete_dot_63_65 (by decide +kernel)

theorem complete_dot_63_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 63 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535402570615) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 63 66
    fullFactorRow63 factorRow66 full_factor_row63_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_63_66 :
    IntegerResidualGenerated.H0.EntryIdentity 63 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 63 66
    (-87300526805747190) (-7461961541385) (-45535402570615)
    (full_gram_row63_query 66) (full_residual_row63_query 66)
    complete_dot_63_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
