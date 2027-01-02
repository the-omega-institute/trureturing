/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row58Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_58_58 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row58Part00.full_entry_58_58
   digest: Exact full_entry_58_58 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_58_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 58 k * IntegerResidualGenerated.H0.cnum 58 k) = 538254935975351 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 58 58
    fullFactorRow58 fullFactorRow58 full_factor_row58_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_58_58 :
    IntegerResidualGenerated.H0.EntryIdentity 58 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 58 58
    1033860157683250755 1917256176371842449 538254935975351
    (full_gram_row58_query 58) (full_residual_row58_query 58)
    complete_dot_58_58 (by decide +kernel)

theorem complete_dot_58_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 58 k * IntegerResidualGenerated.H0.cnum 59 k) = 345935806252292 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 58 59
    fullFactorRow58 fullFactorRow59 full_factor_row58_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_58_59 :
    IntegerResidualGenerated.H0.EntryIdentity 58 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 58 59
    663228514322475860 40639775385308 345935806252292
    (full_gram_row58_query 59) (full_residual_row58_query 59)
    complete_dot_58_59 (by decide +kernel)

theorem complete_dot_58_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 58 k * IntegerResidualGenerated.H0.cnum 60 k) = 345935818314321 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 58 60
    fullFactorRow58 fullFactorRow60 full_factor_row58_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_58_60 :
    IntegerResidualGenerated.H0.EntryIdentity 58 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 58 60
    663228514322475860 17514441324479 345935818314321
    (full_gram_row58_query 60) (full_residual_row58_query 60)
    complete_dot_58_60 (by decide +kernel)

theorem complete_dot_58_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 58 k * IntegerResidualGenerated.H0.cnum 61 k) = (-45535403780156) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 58 61
    fullFactorRow58 fullFactorRow61 full_factor_row58_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_58_61 :
    IntegerResidualGenerated.H0.EntryIdentity 58 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 58 61
    (-87300526805747190) (-5143028326644) (-45535403780156)
    (full_gram_row58_query 61) (full_residual_row58_query 61)
    complete_dot_58_61 (by decide +kernel)

theorem complete_dot_58_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 58 k * IntegerResidualGenerated.H0.cnum 62 k) = (-45535398385195) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 58 62
    fullFactorRow58 fullFactorRow62 full_factor_row58_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_58_62 :
    IntegerResidualGenerated.H0.EntryIdentity 58 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 58 62
    (-87300526805747190) (-15486252950805) (-45535398385195)
    (full_gram_row58_query 62) (full_residual_row58_query 62)
    complete_dot_58_62 (by decide +kernel)

theorem complete_dot_58_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 58 k * IntegerResidualGenerated.H0.cnum 63 k) = (-45535400002117) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 58 63
    fullFactorRow58 fullFactorRow63 full_factor_row58_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_58_63 :
    IntegerResidualGenerated.H0.EntryIdentity 58 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 58 63
    (-87300526805747190) (-12386288475483) (-45535400002117)
    (full_gram_row58_query 63) (full_residual_row58_query 63)
    complete_dot_58_63 (by decide +kernel)

theorem complete_dot_58_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 58 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535396188935) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 58 64
    fullFactorRow58 fullFactorRow64 full_factor_row58_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_58_64 :
    IntegerResidualGenerated.H0.EntryIdentity 58 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 58 64
    (-87300526805747190) (-19696924819065) (-45535396188935)
    (full_gram_row58_query 64) (full_residual_row58_query 64)
    complete_dot_58_64 (by decide +kernel)

theorem complete_dot_58_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 58 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535397365902) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 58 65
    fullFactorRow58 factorRow65 full_factor_row58_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_58_65 :
    IntegerResidualGenerated.H0.EntryIdentity 58 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 58 65
    (-87300526805747190) (-17440442509698) (-45535397365902)
    (full_gram_row58_query 65) (full_residual_row58_query 65)
    complete_dot_58_65 (by decide +kernel)

theorem complete_dot_58_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 58 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535398695405) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 58 66
    fullFactorRow58 factorRow66 full_factor_row58_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_58_66 :
    IntegerResidualGenerated.H0.EntryIdentity 58 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 58 66
    (-87300526805747190) (-14891518028595) (-45535398695405)
    (full_gram_row58_query 66) (full_residual_row58_query 66)
    complete_dot_58_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
