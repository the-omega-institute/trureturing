/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row15Part02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row15Part02.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_15_63
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_15_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 15 k * IntegerResidualGenerated.H0.cnum 63 k) = (-45535404702826) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 15 63
    fullFactorRow15 fullFactorRow63 full_factor_row15_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_15_63 :
    IntegerResidualGenerated.H0.EntryIdentity 15 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 15 63
    (-87300526805747190) (-3374084479974) (-45535404702826)
    (full_gram_row15_query 63) (full_residual_row15_query 63)
    complete_dot_15_63 (by decide +kernel)

theorem complete_dot_15_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 15 k * IntegerResidualGenerated.H0.cnum 64 k) = (-78723921061166) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 15 64
    fullFactorRow15 fullFactorRow64 full_factor_row15_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_15_64 :
    IntegerResidualGenerated.H0.EntryIdentity 15 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 15 64
    (-150929568841545780) 11340842736366 (-78723921061166)
    (full_gram_row15_query 64) (full_residual_row15_query 64)
    complete_dot_15_64 (by decide +kernel)

theorem complete_dot_15_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 15 k * IntegerResidualGenerated.H0.cnum 65 k) = (-78723921061166) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 15 65
    fullFactorRow15 factorRow65 full_factor_row15_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_15_65 :
    IntegerResidualGenerated.H0.EntryIdentity 15 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 15 65
    (-150929568841545780) 11340842736366 (-78723921061166)
    (full_gram_row15_query 65) (full_residual_row15_query 65)
    complete_dot_15_65 (by decide +kernel)

theorem complete_dot_15_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 15 k * IntegerResidualGenerated.H0.cnum 66 k) = (-78723921061166) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 15 66
    fullFactorRow15 factorRow66 full_factor_row15_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_15_66 :
    IntegerResidualGenerated.H0.EntryIdentity 15 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 15 66
    (-150929568841545780) 11340842736366 (-78723921061166)
    (full_gram_row15_query 66) (full_residual_row15_query 66)
    complete_dot_15_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_15_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551928254973 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 63
    fullFactorRow15 fullFactorRow63 full_factor_row15_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_15_63 :
    IntegerResidualGenerated.K0.EntryIdentity 15 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 63
    126720950987036340 13273845158871 17551928254973
    (full_gram_row15_query 63) (full_residual_row15_query 63)
    complete_dot_15_63 (by decide +kernel)

theorem complete_dot_15_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 64 k) = 57589064503156 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 64
    fullFactorRow15 fullFactorRow64 full_factor_row15_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_15_64 :
    IntegerResidualGenerated.K0.EntryIdentity 15 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 64
    415779953383582884 (-19611561219588) 57589064503156
    (full_gram_row15_query 64) (full_residual_row15_query 64)
    complete_dot_15_64 (by decide +kernel)

theorem complete_dot_15_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 65 k) = 57589064503156 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 65
    fullFactorRow15 fullFactorRow65 full_factor_row15_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_15_65 :
    IntegerResidualGenerated.K0.EntryIdentity 15 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 65
    415779953383582884 (-19611561219588) 57589064503156
    (full_gram_row15_query 65) (full_residual_row15_query 65)
    complete_dot_15_65 (by decide +kernel)

theorem complete_dot_15_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 15 k * IntegerResidualGenerated.K0.cnum 66 k) = 57589064503156 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 15 66
    fullFactorRow15 fullFactorRow66 full_factor_row15_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_15_66 :
    IntegerResidualGenerated.K0.EntryIdentity 15 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 15 66
    415779953383582884 (-19611561219588) 57589064503156
    (full_gram_row15_query 66) (full_residual_row15_query 66)
    complete_dot_15_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
