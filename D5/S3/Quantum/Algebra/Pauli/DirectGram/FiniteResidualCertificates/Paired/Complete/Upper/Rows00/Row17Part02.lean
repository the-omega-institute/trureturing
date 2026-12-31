/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row17Part02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row17Part02.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_17_65
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_17_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 65 k) = 984658527304 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 65
    fullFactorRow17 factorRow65 full_factor_row17_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_17_65 :
    IntegerResidualGenerated.H0.EntryIdentity 17 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 65
    1887770547152490 (-17766053266104) 984658527304
    (full_gram_row17_query 65) (full_residual_row17_query 65)
    complete_dot_17_65 (by decide +kernel)

theorem complete_dot_17_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 66 k) = 984658527304 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 66
    fullFactorRow17 factorRow66 full_factor_row17_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_17_66 :
    IntegerResidualGenerated.H0.EntryIdentity 17 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 66
    1887770547152490 (-17766053266104) 984658527304
    (full_gram_row17_query 66) (full_residual_row17_query 66)
    complete_dot_17_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_17_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843237608769 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 65
    fullFactorRow17 fullFactorRow65 full_factor_row17_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_17_65 :
    IntegerResidualGenerated.K0.EntryIdentity 17 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 65
    172142765725633560 2605258570563 23843237608769
    (full_gram_row17_query 65) (full_residual_row17_query 65)
    complete_dot_17_65 (by decide +kernel)

theorem complete_dot_17_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843237608769 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 66
    fullFactorRow17 fullFactorRow66 full_factor_row17_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_17_66 :
    IntegerResidualGenerated.K0.EntryIdentity 17 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 66
    172142765725633560 2605258570563 23843237608769
    (full_gram_row17_query 66) (full_residual_row17_query 66)
    complete_dot_17_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
