/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row06Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_06_54 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row06Part02.full_entry_06_54
   digest: Exact full_entry_06_54 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row54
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row06

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_06_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 54 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 54
    fullFactorRow06 fullFactorRow54 full_factor_row06_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_06_54 :
    IntegerResidualGenerated.K0.EntryIdentity 6 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 54
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 54) (full_residual_row06_query 54)
    complete_dot_06_54 (by decide +kernel)

theorem complete_dot_06_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 55 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 55
    fullFactorRow06 fullFactorRow55 full_factor_row06_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_06_55 :
    IntegerResidualGenerated.K0.EntryIdentity 6 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 55
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 55) (full_residual_row06_query 55)
    complete_dot_06_55 (by decide +kernel)

theorem complete_dot_06_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 56 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 56
    fullFactorRow06 fullFactorRow56 full_factor_row06_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_06_56 :
    IntegerResidualGenerated.K0.EntryIdentity 6 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 56
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 56) (full_residual_row06_query 56)
    complete_dot_06_56 (by decide +kernel)

theorem complete_dot_06_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279389116240) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 57
    fullFactorRow06 fullFactorRow57 full_factor_row06_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_06_57 :
    IntegerResidualGenerated.K0.EntryIdentity 6 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 57
    (-637357154710120020) (-4712196606480) (-88279389116240)
    (full_gram_row06_query 57) (full_residual_row06_query 57)
    complete_dot_06_57 (by decide +kernel)

theorem complete_dot_06_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843240401068 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 58
    fullFactorRow06 fullFactorRow58 full_factor_row06_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_06_58 :
    IntegerResidualGenerated.K0.EntryIdentity 6 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 58
    172142765725633560 (-17554506357564) 23843240401068
    (full_gram_row06_query 58) (full_residual_row06_query 58)
    complete_dot_06_58 (by decide +kernel)

theorem complete_dot_06_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 59 k) = 17551919338752 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 59
    fullFactorRow06 fullFactorRow59 full_factor_row06_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_06_59 :
    IntegerResidualGenerated.K0.EntryIdentity 6 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 59
    126720950987036340 77646936796704 17551919338752
    (full_gram_row06_query 59) (full_residual_row06_query 59)
    complete_dot_06_59 (by decide +kernel)

theorem complete_dot_06_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843236684661 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 60
    fullFactorRow06 fullFactorRow60 full_factor_row06_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_06_60 :
    IntegerResidualGenerated.K0.EntryIdentity 6 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 60
    172142765725633560 9277108558047 23843236684661
    (full_gram_row06_query 60) (full_residual_row06_query 60)
    complete_dot_06_60 (by decide +kernel)

theorem complete_dot_06_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 61 k) = 17551932049319 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 61
    fullFactorRow06 fullFactorRow61 full_factor_row06_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_06_61 :
    IntegerResidualGenerated.K0.EntryIdentity 6 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 61
    126720950987036340 (-14120471644587) 17551932049319
    (full_gram_row06_query 61) (full_residual_row06_query 61)
    complete_dot_06_61 (by decide +kernel)

theorem complete_dot_06_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 62
    fullFactorRow06 fullFactorRow62 full_factor_row06_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_06_62 :
    IntegerResidualGenerated.K0.EntryIdentity 6 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 62
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 62) (full_residual_row06_query 62)
    complete_dot_06_62 (by decide +kernel)

theorem complete_dot_06_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 63
    fullFactorRow06 fullFactorRow63 full_factor_row06_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_06_63 :
    IntegerResidualGenerated.K0.EntryIdentity 6 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 63
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 63) (full_residual_row06_query 63)
    complete_dot_06_63 (by decide +kernel)

theorem complete_dot_06_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 64 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 64
    fullFactorRow06 fullFactorRow64 full_factor_row06_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_06_64 :
    IntegerResidualGenerated.K0.EntryIdentity 6 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 64
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 64) (full_residual_row06_query 64)
    complete_dot_06_64 (by decide +kernel)

theorem complete_dot_06_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 65 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 65
    fullFactorRow06 fullFactorRow65 full_factor_row06_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_06_65 :
    IntegerResidualGenerated.K0.EntryIdentity 6 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 65
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 65) (full_residual_row06_query 65)
    complete_dot_06_65 (by decide +kernel)

theorem complete_dot_06_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 66 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 66
    fullFactorRow06 fullFactorRow66 full_factor_row06_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_06_66 :
    IntegerResidualGenerated.K0.EntryIdentity 6 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 66
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 66) (full_residual_row06_query 66)
    complete_dot_06_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
