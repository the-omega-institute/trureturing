/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row31Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_31_55 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row31Part01.full_entry_31_55
   digest: Exact full_entry_31_55 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row55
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row31

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_31_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843238902260 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 55
    fullFactorRow31 fullFactorRow55 full_factor_row31_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_31_55 :
    IntegerResidualGenerated.K0.EntryIdentity 31 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 55
    172142765725633560 (-6733452826980) 23843238902260
    (full_gram_row31_query 55) (full_residual_row31_query 55)
    complete_dot_31_55 (by decide +kernel)

theorem complete_dot_31_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551927227445 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 56
    fullFactorRow31 fullFactorRow56 full_factor_row31_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_31_56 :
    IntegerResidualGenerated.K0.EntryIdentity 31 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 56
    126720950987036340 20692364070015 17551927227445
    (full_gram_row31_query 56) (full_residual_row31_query 56)
    complete_dot_31_56 (by decide +kernel)

theorem complete_dot_31_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279391863316) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 57
    fullFactorRow31 fullFactorRow57 full_factor_row31_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_31_57 :
    IntegerResidualGenerated.K0.EntryIdentity 31 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 57
    (-637357154710120020) 15121068527268 (-88279391863316)
    (full_gram_row31_query 57) (full_residual_row31_query 57)
    complete_dot_31_57 (by decide +kernel)

theorem complete_dot_31_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 58 k) = 17551927792598 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 58
    fullFactorRow31 fullFactorRow58 full_factor_row31_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_31_58 :
    IntegerResidualGenerated.K0.EntryIdentity 31 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 58
    126720950987036340 16612087699746 17551927792598
    (full_gram_row31_query 58) (full_residual_row31_query 58)
    complete_dot_31_58 (by decide +kernel)

theorem complete_dot_31_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843243772299 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 59
    fullFactorRow31 fullFactorRow59 full_factor_row31_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_31_59 :
    IntegerResidualGenerated.K0.EntryIdentity 31 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 59
    172142765725633560 (-41894028908127) 23843243772299
    (full_gram_row31_query 59) (full_residual_row31_query 59)
    complete_dot_31_59 (by decide +kernel)

theorem complete_dot_31_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843244933062 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 60
    fullFactorRow31 fullFactorRow60 full_factor_row31_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_31_60 :
    IntegerResidualGenerated.K0.EntryIdentity 31 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 60
    172142765725633560 (-50274474274926) 23843244933062
    (full_gram_row31_query 60) (full_residual_row31_query 60)
    complete_dot_31_60 (by decide +kernel)

theorem complete_dot_31_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 61 k) = 57589059973270 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 61
    fullFactorRow31 fullFactorRow61 full_factor_row31_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_31_61 :
    IntegerResidualGenerated.K0.EntryIdentity 31 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 61
    415779953383582884 13093187416290 57589059973270
    (full_gram_row31_query 61) (full_residual_row31_query 61)
    complete_dot_31_61 (by decide +kernel)

theorem complete_dot_31_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 62 k) = 57589062853171 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 62
    fullFactorRow31 fullFactorRow62 full_factor_row31_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_31_62 :
    IntegerResidualGenerated.K0.EntryIdentity 31 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 62
    415779953383582884 (-7699044066183) 57589062853171
    (full_gram_row31_query 62) (full_residual_row31_query 62)
    complete_dot_31_62 (by decide +kernel)

theorem complete_dot_31_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 63 k) = 57589064458439 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 63
    fullFactorRow31 fullFactorRow63 full_factor_row31_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_31_63 :
    IntegerResidualGenerated.K0.EntryIdentity 31 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 63
    415779953383582884 (-19288714630347) 57589064458439
    (full_gram_row31_query 63) (full_residual_row31_query 63)
    complete_dot_31_63 (by decide +kernel)

theorem complete_dot_31_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843233910979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 64
    fullFactorRow31 fullFactorRow64 full_factor_row31_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_31_64 :
    IntegerResidualGenerated.K0.EntryIdentity 31 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 64
    172142765725633560 29302462972233 23843233910979
    (full_gram_row31_query 64) (full_residual_row31_query 64)
    complete_dot_31_64 (by decide +kernel)

theorem complete_dot_31_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843238902260 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 65
    fullFactorRow31 fullFactorRow65 full_factor_row31_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_31_65 :
    IntegerResidualGenerated.K0.EntryIdentity 31 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 65
    172142765725633560 (-6733452826980) 23843238902260
    (full_gram_row31_query 65) (full_residual_row31_query 65)
    complete_dot_31_65 (by decide +kernel)

theorem complete_dot_31_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 66 k) = 17551927227445 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 66
    fullFactorRow31 fullFactorRow66 full_factor_row31_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_31_66 :
    IntegerResidualGenerated.K0.EntryIdentity 31 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 66
    126720950987036340 20692364070015 17551927227445
    (full_gram_row31_query 66) (full_residual_row31_query 66)
    complete_dot_31_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
