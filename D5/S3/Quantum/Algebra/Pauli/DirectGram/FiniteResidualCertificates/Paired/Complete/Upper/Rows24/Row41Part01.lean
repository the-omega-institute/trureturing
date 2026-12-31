/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row41Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row41Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_41_65
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_41_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 65 k) = 984644388150 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 65
    fullFactorRow41 factorRow65 full_factor_row41_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_41_65 :
    IntegerResidualGenerated.H0.EntryIdentity 41 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 65
    1887770547152490 9341546921850 984644388150
    (full_gram_row41_query 65) (full_residual_row41_query 65)
    complete_dot_41_65 (by decide +kernel)

theorem complete_dot_41_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 41 k * IntegerResidualGenerated.H0.cnum 66 k) = 984644562552 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 41 66
    fullFactorRow41 factorRow66 full_factor_row41_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_41_66 :
    IntegerResidualGenerated.H0.EntryIdentity 41 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 41 66
    1887770547152490 9007183233048 984644562552
    (full_gram_row41_query 66) (full_residual_row41_query 66)
    complete_dot_41_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_41_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843237236229 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 65
    fullFactorRow41 fullFactorRow65 full_factor_row41_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_41_65 :
    IntegerResidualGenerated.K0.EntryIdentity 41 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 65
    172142765725633560 5294912803983 23843237236229
    (full_gram_row41_query 65) (full_residual_row41_query 65)
    complete_dot_41_65 (by decide +kernel)

theorem complete_dot_41_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 41 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843234461827 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 41 66
    fullFactorRow41 fullFactorRow66 full_factor_row41_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_41_66 :
    IntegerResidualGenerated.K0.EntryIdentity 41 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 41 66
    172142765725633560 25325465454729 23843234461827
    (full_gram_row41_query 66) (full_residual_row41_query 66)
    complete_dot_41_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
