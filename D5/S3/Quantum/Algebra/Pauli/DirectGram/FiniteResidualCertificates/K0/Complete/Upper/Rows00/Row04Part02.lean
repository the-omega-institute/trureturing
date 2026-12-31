/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row04Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_04_52 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row04Part02.full_entry_04_52
   digest: Exact full_entry_04_52 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row53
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row04

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_04_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 52 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 52
    fullFactorRow04 fullFactorRow52 full_factor_row04_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_04_52 :
    IntegerResidualGenerated.K0.EntryIdentity 4 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 52
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 52) (full_residual_row04_query 52)
    complete_dot_04_52 (by decide +kernel)

theorem complete_dot_04_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 53 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 53
    fullFactorRow04 fullFactorRow53 full_factor_row04_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_04_53 :
    IntegerResidualGenerated.K0.EntryIdentity 4 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 53
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 53) (full_residual_row04_query 53)
    complete_dot_04_53 (by decide +kernel)

theorem complete_dot_04_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 54 k) = (-88279381657852) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 54
    fullFactorRow04 fullFactorRow54 full_factor_row04_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_04_54 :
    IntegerResidualGenerated.K0.EntryIdentity 4 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 54
    (-637357154710120020) (-58560064912404) (-88279381657852)
    (full_gram_row04_query 54) (full_residual_row04_query 54)
    complete_dot_04_54 (by decide +kernel)

theorem complete_dot_04_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 55 k) = (-88279381657852) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 55
    fullFactorRow04 fullFactorRow55 full_factor_row04_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_04_55 :
    IntegerResidualGenerated.K0.EntryIdentity 4 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 55
    (-637357154710120020) (-58560064912404) (-88279381657852)
    (full_gram_row04_query 55) (full_residual_row04_query 55)
    complete_dot_04_55 (by decide +kernel)

theorem complete_dot_04_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 56 k) = (-88279381657852) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 56
    fullFactorRow04 fullFactorRow56 full_factor_row04_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_04_56 :
    IntegerResidualGenerated.K0.EntryIdentity 4 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 56
    (-637357154710120020) (-58560064912404) (-88279381657852)
    (full_gram_row04_query 56) (full_residual_row04_query 56)
    complete_dot_04_56 (by decide +kernel)

theorem complete_dot_04_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 57 k) = 197798652594852 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 57
    fullFactorRow04 fullFactorRow57 full_factor_row04_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_04_57 :
    IntegerResidualGenerated.K0.EntryIdentity 4 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 57
    1428061476628975320 105188282911404 197798652594852
    (full_gram_row04_query 57) (full_residual_row04_query 57)
    complete_dot_04_57 (by decide +kernel)

theorem complete_dot_04_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 58 k) = (-88279380632876) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 58
    fullFactorRow04 fullFactorRow58 full_factor_row04_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_04_58 :
    IntegerResidualGenerated.K0.EntryIdentity 4 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 58
    (-637357154710120020) (-65960158962852) (-88279380632876)
    (full_gram_row04_query 58) (full_residual_row04_query 58)
    complete_dot_04_58 (by decide +kernel)

theorem complete_dot_04_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 59 k) = (-88279383500877) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 59
    fullFactorRow04 fullFactorRow59 full_factor_row04_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_04_59 :
    IntegerResidualGenerated.K0.EntryIdentity 4 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 59
    (-637357154710120020) (-45253842779079) (-88279383500877)
    (full_gram_row04_query 59) (full_residual_row04_query 59)
    complete_dot_04_59 (by decide +kernel)

theorem complete_dot_04_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 60 k) = (-88279380799640) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 60
    fullFactorRow04 fullFactorRow60 full_factor_row04_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_04_60 :
    IntegerResidualGenerated.K0.EntryIdentity 4 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 60
    (-637357154710120020) (-64756160738280) (-88279380799640)
    (full_gram_row04_query 60) (full_residual_row04_query 60)
    complete_dot_04_60 (by decide +kernel)

theorem complete_dot_04_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 61 k) = (-112905107299037) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 61
    fullFactorRow04 fullFactorRow61 full_factor_row04_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_04_61 :
    IntegerResidualGenerated.K0.EntryIdentity 4 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 61
    (-815149241816210840) 3423479418601 (-112905107299037)
    (full_gram_row04_query 61) (full_residual_row04_query 61)
    complete_dot_04_61 (by decide +kernel)

theorem complete_dot_04_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 62 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 62
    fullFactorRow04 fullFactorRow62 full_factor_row04_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_04_62 :
    IntegerResidualGenerated.K0.EntryIdentity 4 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 62
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 62) (full_residual_row04_query 62)
    complete_dot_04_62 (by decide +kernel)

theorem complete_dot_04_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 63 k) = (-65128781373892) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 63
    fullFactorRow04 fullFactorRow63 full_factor_row04_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_04_63 :
    IntegerResidualGenerated.K0.EntryIdentity 4 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 63
    (-470215009082123910) 8204004456516 (-65128781373892)
    (full_gram_row04_query 63) (full_residual_row04_query 63)
    complete_dot_04_63 (by decide +kernel)

theorem complete_dot_04_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 64 k) = (-88279381657852) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 64
    fullFactorRow04 fullFactorRow64 full_factor_row04_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_04_64 :
    IntegerResidualGenerated.K0.EntryIdentity 4 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 64
    (-637357154710120020) (-58560064912404) (-88279381657852)
    (full_gram_row04_query 64) (full_residual_row04_query 64)
    complete_dot_04_64 (by decide +kernel)

theorem complete_dot_04_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 65 k) = (-88279381657852) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 65
    fullFactorRow04 fullFactorRow65 full_factor_row04_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_04_65 :
    IntegerResidualGenerated.K0.EntryIdentity 4 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 65
    (-637357154710120020) (-58560064912404) (-88279381657852)
    (full_gram_row04_query 65) (full_residual_row04_query 65)
    complete_dot_04_65 (by decide +kernel)

theorem complete_dot_04_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 4 k * IntegerResidualGenerated.K0.cnum 66 k) = (-88279381657852) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 4 66
    fullFactorRow04 fullFactorRow66 full_factor_row04_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_04_66 :
    IntegerResidualGenerated.K0.EntryIdentity 4 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 4 66
    (-637357154710120020) (-58560064912404) (-88279381657852)
    (full_gram_row04_query 66) (full_residual_row04_query 66)
    complete_dot_04_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
