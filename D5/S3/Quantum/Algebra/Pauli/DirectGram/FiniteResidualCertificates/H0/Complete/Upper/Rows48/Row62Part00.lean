/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row62Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_62_62 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row62Part00.full_entry_62_62
   digest: Exact full_entry_62_62 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_62_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 62 k * IntegerResidualGenerated.H0.cnum 62 k) = 538254955747761 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 62 62
    fullFactorRow62 fullFactorRow62 full_factor_row62_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_62_62 :
    IntegerResidualGenerated.H0.EntryIdentity 62 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 62 62
    1033860157683250755 1917218268687618039 538254955747761
    (full_gram_row62_query 62) (full_residual_row62_query 62)
    complete_dot_62_62 (by decide +kernel)

theorem complete_dot_62_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 62 k * IntegerResidualGenerated.H0.cnum 63 k) = 345935821736148 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 62 63
    fullFactorRow62 fullFactorRow63 full_factor_row62_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_62_63 :
    IntegerResidualGenerated.H0.EntryIdentity 62 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 62 63
    663228514322475860 10954111178252 345935821736148
    (full_gram_row62_query 63) (full_residual_row62_query 63)
    complete_dot_62_63 (by decide +kernel)

theorem complete_dot_62_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 62 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535418594037) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 62 64
    fullFactorRow62 fullFactorRow64 full_factor_row62_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_62_64 :
    IntegerResidualGenerated.H0.EntryIdentity 62 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 62 64
    (-87300526805747190) 23258159140437 (-45535418594037)
    (full_gram_row62_query 64) (full_residual_row62_query 64)
    complete_dot_62_64 (by decide +kernel)

theorem complete_dot_62_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 62 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535415188432) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 62 65
    fullFactorRow62 factorRow65 full_factor_row62_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_62_65 :
    IntegerResidualGenerated.H0.EntryIdentity 62 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 62 65
    (-87300526805747190) 16728929828832 (-45535415188432)
    (full_gram_row62_query 65) (full_residual_row62_query 65)
    complete_dot_62_65 (by decide +kernel)

theorem complete_dot_62_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 62 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535406682716) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 62 66
    fullFactorRow62 factorRow66 full_factor_row62_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_62_66 :
    IntegerResidualGenerated.H0.EntryIdentity 62 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 62 66
    (-87300526805747190) 421762607916 (-45535406682716)
    (full_gram_row62_query 66) (full_residual_row62_query 66)
    complete_dot_62_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
