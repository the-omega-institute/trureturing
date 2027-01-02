/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Correspondence/FactorAll
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite complete_factor_actual_toList consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Correspondence/FactorAll.complete_factor_actual_toList
   digest: Exact complete_factor_actual_toList prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Factor000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Factor032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Factor064

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def completeFactorFlat : List Int :=
  completeFactor000Span00_34 ++ completeFactor032Flat ++ completeFactor064Span00_04

theorem complete_factor_actual_toList :
    IntegerResidualGenerated.K0.factorNumerators.toList = completeFactorFlat := by
  change IntegerResidualData.k0Factor.toList = completeFactorFlat
  simp only [IntegerResidualData.k0Factor, Array.toList_append, completeFactorFlat,
    completeFactor000_actual_toList, completeFactor032_actual_toList, completeFactor064_actual_toList]

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
