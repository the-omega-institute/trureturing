/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row42Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row42Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_42_66
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_42_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 66 k) = 984661151031 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 66
    fullFactorRow42 factorRow66 full_factor_row42_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_42_66 :
    IntegerResidualGenerated.H0.EntryIdentity 42 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 66
    1887770547152490 (-22796265294231) 984661151031
    (full_gram_row42_query 66) (full_residual_row42_query 66)
    complete_dot_42_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_42_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843234398037 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 66
    fullFactorRow42 fullFactorRow66 full_factor_row42_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_42_66 :
    IntegerResidualGenerated.K0.EntryIdentity 42 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 66
    172142765725633560 25786014774399 23843234398037
    (full_gram_row42_query 66) (full_residual_row42_query 66)
    complete_dot_42_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
