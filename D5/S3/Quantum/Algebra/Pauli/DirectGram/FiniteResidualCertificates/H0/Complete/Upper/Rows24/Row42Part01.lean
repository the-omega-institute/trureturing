/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row42Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_42_66 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row42Part01.full_entry_42_66
   digest: Exact full_entry_42_66 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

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
