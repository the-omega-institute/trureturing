/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Pilot
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite entry_65_66 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Pilot.entry_65_66
   digest: Exact entry_65_66 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/-! H0 source-only pilot using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem full_dot_65_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 65 k * IntegerResidualGenerated.H0.cnum 66 k) = 345935818458112 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 65 66
    factorRow65 factorRow66 factor_row65_query factor_row66_query).trans
    (by decide +kernel)

theorem entry_65_66 :
    IntegerResidualGenerated.H0.EntryIdentity 65 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0
    65 66 663228514322475860 17238765075488 345935818458112
    gram_65_66 residual_65_66 full_dot_65_66 (by decide +kernel)

theorem full_dot_66_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 66 k * IntegerResidualGenerated.H0.cnum 66 k) = 538254967483077 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 66 66
    factorRow66 factorRow66 factor_row66_query factor_row66_query).trans
    (by decide +kernel)

theorem entry_66_66 :
    IntegerResidualGenerated.H0.EntryIdentity 66 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0
    66 66 1033860157683250755 1917195769728047523 538254967483077
    gram_66_66 (residual_row66_query 66) full_dot_66_66 (by decide +kernel)

theorem entry_66_65 :
    IntegerResidualGenerated.H0.EntryIdentity 66 65 := by
  apply entry_reverse_of_actual_queries IntegerResidualGenerated.H0 65 66
  · exact gram_65_66.trans gram_66_65.symm
  · exact residual_65_66.trans (residual_row66_query 65).symm
  · exact entry_65_66

theorem dominates_row66 :
    IntegerResidualGenerated.H0.RowDominates 66 := by
  apply full_row_dominates_of_query IntegerResidualGenerated.H0 (by rfl) 66
    residualRow66 residual_row66_query
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
