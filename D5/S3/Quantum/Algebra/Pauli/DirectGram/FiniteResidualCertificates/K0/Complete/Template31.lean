/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Template31
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite entry_31_31 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Template31.entry_31_31
   digest: Exact entry_31_31 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row31

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem full_dot_31_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 31 k) = 159745032177922 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 31
    fullFactorRow31 fullFactorRow31 full_factor_row31_query full_factor_row31_query).trans
    (by decide +kernel)

theorem entry_31_31 :
    IntegerResidualGenerated.K0.EntryIdentity 31 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 31
    1160542665345899385 7219795143606933294 159745032177922 (full_gram_row31_query 31) (full_residual_row31_query 31)
    full_dot_31_31 (by decide +kernel)

theorem dominates_row31 :
    IntegerResidualGenerated.K0.RowDominates 31 := by
  apply H0Queries.full_row_dominates_of_query IntegerResidualGenerated.K0 (by rfl) 31
    fullResidualRow31 full_residual_row31_query
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
