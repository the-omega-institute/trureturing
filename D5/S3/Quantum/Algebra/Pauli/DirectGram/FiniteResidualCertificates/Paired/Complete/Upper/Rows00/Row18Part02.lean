/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row18Part02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row18Part02.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_18_66
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row18

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_18_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 18 k * IntegerResidualGenerated.H0.cnum 66 k) = 984659173193 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 18 66
    fullFactorRow18 factorRow66 full_factor_row18_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_18_66 :
    IntegerResidualGenerated.H0.EntryIdentity 18 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 18 66
    1887770547152490 (-19004352302793) 984659173193
    (full_gram_row18_query 66) (full_residual_row18_query 66)
    complete_dot_18_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_18_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843235763543 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 66
    fullFactorRow18 fullFactorRow66 full_factor_row18_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_18_66 :
    IntegerResidualGenerated.K0.EntryIdentity 18 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 66
    172142765725633560 15927371424261 23843235763543
    (full_gram_row18_query 66) (full_residual_row18_query 66)
    complete_dot_18_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
