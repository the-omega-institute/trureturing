/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row32Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_32_56 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row32Part01.full_entry_32_56
   digest: Exact full_entry_32_56 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row32

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_32_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551926757615 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 56
    fullFactorRow32 fullFactorRow56 full_factor_row32_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_32_56 :
    IntegerResidualGenerated.K0.EntryIdentity 32 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 56
    126720950987036340 24084430018605 17551926757615
    (full_gram_row32_query 56) (full_residual_row32_query 56)
    complete_dot_32_56 (by decide +kernel)

theorem complete_dot_32_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279391921368) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 57
    fullFactorRow32 fullFactorRow57 full_factor_row32_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_32_57 :
    IntegerResidualGenerated.K0.EntryIdentity 32 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 57
    (-637357154710120020) 15540190789464 (-88279391921368)
    (full_gram_row32_query 57) (full_residual_row32_query 57)
    complete_dot_32_57 (by decide +kernel)

theorem complete_dot_32_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843237670487 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 58
    fullFactorRow32 fullFactorRow58 full_factor_row32_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_32_58 :
    IntegerResidualGenerated.K0.EntryIdentity 32 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 58
    172142765725633560 2159668620549 23843237670487
    (full_gram_row32_query 58) (full_residual_row32_query 58)
    complete_dot_32_58 (by decide +kernel)

theorem complete_dot_32_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 59 k) = 17551929664159 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 59
    fullFactorRow32 fullFactorRow59 full_factor_row32_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_32_59 :
    IntegerResidualGenerated.K0.EntryIdentity 32 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 59
    126720950987036340 3099842124093 17551929664159
    (full_gram_row32_query 59) (full_residual_row32_query 59)
    complete_dot_32_59 (by decide +kernel)

theorem complete_dot_32_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843242869774 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 60
    fullFactorRow32 fullFactorRow60 full_factor_row32_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_32_60 :
    IntegerResidualGenerated.K0.EntryIdentity 32 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 60
    172142765725633560 (-35378003281302) 23843242869774
    (full_gram_row32_query 60) (full_residual_row32_query 60)
    complete_dot_32_60 (by decide +kernel)

theorem complete_dot_32_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 61 k) = 57589058095212 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 61
    fullFactorRow32 fullFactorRow61 full_factor_row32_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_32_61 :
    IntegerResidualGenerated.K0.EntryIdentity 32 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 61
    415779953383582884 26652339857124 57589058095212
    (full_gram_row32_query 61) (full_residual_row32_query 61)
    complete_dot_32_61 (by decide +kernel)

theorem complete_dot_32_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 62 k) = 57589063813496 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 62
    fullFactorRow32 fullFactorRow62 full_factor_row32_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_32_62 :
    IntegerResidualGenerated.K0.EntryIdentity 32 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 62
    415779953383582884 (-14632372572408) 57589063813496
    (full_gram_row32_query 62) (full_residual_row32_query 62)
    complete_dot_32_62 (by decide +kernel)

theorem complete_dot_32_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 63 k) = 57589063495669 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 63
    fullFactorRow32 fullFactorRow63 full_factor_row32_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_32_63 :
    IntegerResidualGenerated.K0.EntryIdentity 32 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 63
    415779953383582884 (-12337733779137) 57589063495669
    (full_gram_row32_query 63) (full_residual_row32_query 63)
    complete_dot_32_63 (by decide +kernel)

theorem complete_dot_32_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843232436095 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 64
    fullFactorRow32 fullFactorRow64 full_factor_row32_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_32_64 :
    IntegerResidualGenerated.K0.EntryIdentity 32 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 64
    172142765725633560 39950790653565 23843232436095
    (full_gram_row32_query 64) (full_residual_row32_query 64)
    complete_dot_32_64 (by decide +kernel)

theorem complete_dot_32_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843236050602 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 65
    fullFactorRow32 fullFactorRow65 full_factor_row32_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_32_65 :
    IntegerResidualGenerated.K0.EntryIdentity 32 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 65
    172142765725633560 13854870606654 23843236050602
    (full_gram_row32_query 65) (full_residual_row32_query 65)
    complete_dot_32_65 (by decide +kernel)

theorem complete_dot_32_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 32 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551926757615 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 32 66
    fullFactorRow32 fullFactorRow66 full_factor_row32_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_32_66 :
    IntegerResidualGenerated.K0.EntryIdentity 32 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 32 66
    126720950987036340 24084430018605 17551926757615
    (full_gram_row32_query 66) (full_residual_row32_query 66)
    complete_dot_32_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
