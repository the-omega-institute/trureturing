/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row38Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row38Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_38_62
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_38_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 62 k) = 984654930561 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 62
    fullFactorRow38 fullFactorRow62 full_factor_row38_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_38_62 :
    IntegerResidualGenerated.H0.EntryIdentity 38 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 62
    1887770547152490 (-10870373989761) 984654930561
    (full_gram_row38_query 62) (full_residual_row38_query 62)
    complete_dot_38_62 (by decide +kernel)

theorem complete_dot_38_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 63 k) = 984651894774 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 63
    fullFactorRow38 fullFactorRow63 full_factor_row38_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_38_63 :
    IntegerResidualGenerated.H0.EntryIdentity 38 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 63
    1887770547152490 (-5050160117574) 984651894774
    (full_gram_row38_query 63) (full_residual_row38_query 63)
    complete_dot_38_63 (by decide +kernel)

theorem complete_dot_38_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 64 k) = 984656653754 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 64
    fullFactorRow38 fullFactorRow64 full_factor_row38_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_38_64 :
    IntegerResidualGenerated.H0.EntryIdentity 38 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 64
    1887770547152490 (-14174081332554) 984656653754
    (full_gram_row38_query 64) (full_residual_row38_query 64)
    complete_dot_38_64 (by decide +kernel)

theorem complete_dot_38_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 65 k) = 984653350808 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 65
    fullFactorRow38 factorRow65 full_factor_row38_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_38_65 :
    IntegerResidualGenerated.H0.EntryIdentity 38 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 65
    1887770547152490 (-7841669958408) 984653350808
    (full_gram_row38_query 65) (full_residual_row38_query 65)
    complete_dot_38_65 (by decide +kernel)

theorem complete_dot_38_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 66 k) = 984652433731 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 66
    fullFactorRow38 factorRow66 full_factor_row38_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_38_66 :
    IntegerResidualGenerated.H0.EntryIdentity 38 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 66
    1887770547152490 (-6083449016931) 984652433731
    (full_gram_row38_query 66) (full_residual_row38_query 66)
    complete_dot_38_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_38_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843232507034 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 62
    fullFactorRow38 fullFactorRow62 full_factor_row38_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_38_62 :
    IntegerResidualGenerated.K0.EntryIdentity 38 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 62
    172142765725633560 39438627176718 23843232507034
    (full_gram_row38_query 62) (full_residual_row38_query 62)
    complete_dot_38_62 (by decide +kernel)

theorem complete_dot_38_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843232743371 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 63
    fullFactorRow38 fullFactorRow63 full_factor_row38_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_38_63 :
    IntegerResidualGenerated.K0.EntryIdentity 38 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 63
    172142765725633560 37732327685217 23843232743371
    (full_gram_row38_query 63) (full_residual_row38_query 63)
    complete_dot_38_63 (by decide +kernel)

theorem complete_dot_38_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843236908348 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 64
    fullFactorRow38 fullFactorRow64 full_factor_row38_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_38_64 :
    IntegerResidualGenerated.K0.EntryIdentity 38 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 64
    172142765725633560 7662139194996 23843236908348
    (full_gram_row38_query 64) (full_residual_row38_query 64)
    complete_dot_38_64 (by decide +kernel)

theorem complete_dot_38_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843233833809 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 65
    fullFactorRow38 fullFactorRow65 full_factor_row38_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_38_65 :
    IntegerResidualGenerated.K0.EntryIdentity 38 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 65
    172142765725633560 29859612854643 23843233833809
    (full_gram_row38_query 65) (full_residual_row38_query 65)
    complete_dot_38_65 (by decide +kernel)

theorem complete_dot_38_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843234926037 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 66
    fullFactorRow38 fullFactorRow66 full_factor_row38_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_38_66 :
    IntegerResidualGenerated.K0.EntryIdentity 38 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 66
    172142765725633560 21973974630399 23843234926037
    (full_gram_row38_query 66) (full_residual_row38_query 66)
    complete_dot_38_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
