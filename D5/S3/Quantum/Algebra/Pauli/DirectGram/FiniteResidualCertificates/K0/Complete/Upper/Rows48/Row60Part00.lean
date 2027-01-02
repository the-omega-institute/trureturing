/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row60Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_60_60 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row60Part00.full_entry_60_60
   digest: Exact full_entry_60_60 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row60

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_60_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 60 k * IntegerResidualGenerated.K0.cnum 60 k) = 159745038809072 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 60 60
    fullFactorRow60 fullFactorRow60 full_factor_row60_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_60_60 :
    IntegerResidualGenerated.K0.EntryIdentity 60 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 60 60
    1160542665345899385 7219747268209204344 159745038809072
    (full_gram_row60_query 60) (full_residual_row60_query 60)
    complete_dot_60_60 (by decide +kernel)

theorem complete_dot_60_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 60 k * IntegerResidualGenerated.K0.cnum 61 k) = 17551934643517 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 60 61
    fullFactorRow60 fullFactorRow61 full_factor_row60_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_60_61 :
    IntegerResidualGenerated.K0.EntryIdentity 60 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 60 61
    126720950987036340 (-32849992321641) 17551934643517
    (full_gram_row60_query 61) (full_residual_row60_query 61)
    complete_dot_60_61 (by decide +kernel)

theorem complete_dot_60_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 60 k * IntegerResidualGenerated.K0.cnum 62 k) = 17551936788264 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 60 62
    fullFactorRow60 fullFactorRow62 full_factor_row60_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_60_62 :
    IntegerResidualGenerated.K0.EntryIdentity 60 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 60 62
    126720950987036340 (-48334578804072) 17551936788264
    (full_gram_row60_query 62) (full_residual_row60_query 62)
    complete_dot_60_62 (by decide +kernel)

theorem complete_dot_60_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 60 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551936009725 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 60 63
    fullFactorRow60 fullFactorRow63 full_factor_row60_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_60_63 :
    IntegerResidualGenerated.K0.EntryIdentity 60 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 60 63
    126720950987036340 (-42713703952425) 17551936009725
    (full_gram_row60_query 63) (full_residual_row60_query 63)
    complete_dot_60_63 (by decide +kernel)

theorem complete_dot_60_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 60 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551935905487 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 60 64
    fullFactorRow60 fullFactorRow64 full_factor_row60_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_60_64 :
    IntegerResidualGenerated.K0.EntryIdentity 60 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 60 64
    126720950987036340 (-41961129254451) 17551935905487
    (full_gram_row60_query 64) (full_residual_row60_query 64)
    complete_dot_60_64 (by decide +kernel)

theorem complete_dot_60_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 60 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551932118886 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 60 65
    fullFactorRow60 fullFactorRow65 full_factor_row60_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_60_65 :
    IntegerResidualGenerated.K0.EntryIdentity 60 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 60 65
    126720950987036340 (-14622729592878) 17551932118886
    (full_gram_row60_query 65) (full_residual_row60_query 65)
    complete_dot_60_65 (by decide +kernel)

theorem complete_dot_60_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 60 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551930155939 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 60 66
    fullFactorRow60 fullFactorRow66 full_factor_row60_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_60_66 :
    IntegerResidualGenerated.K0.EntryIdentity 60 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 60 66
    126720950987036340 (-450697841847) 17551930155939
    (full_gram_row60_query 66) (full_residual_row60_query 66)
    complete_dot_60_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
