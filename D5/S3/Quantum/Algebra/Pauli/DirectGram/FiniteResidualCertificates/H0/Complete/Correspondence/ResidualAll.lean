/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Correspondence/ResidualAll
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite complete_residual_actual_toList consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Correspondence/ResidualAll.complete_residual_actual_toList
   digest: Exact complete_residual_actual_toList prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Residual000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Residual032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Residual064

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def completeResidualFlat : List Int :=
  completeResidual000Flat ++ completeResidual032Flat ++ completeResidual064Span00_04

theorem complete_residual_actual_toList :
    IntegerResidualGenerated.H0.residualNumerators.toList = completeResidualFlat := by
  change IntegerResidualData.h0Residual.toList = completeResidualFlat
  simp only [IntegerResidualData.h0Residual, Array.toList_append, completeResidualFlat,
    completeResidual000_actual_toList, completeResidual032_actual_toList, completeResidual064_actual_toList]

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
