/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/ResidualAll
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/ResidualAll.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_residual_actual_toList
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Residual000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Residual032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.Residual064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Residual000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Residual032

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

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def completeResidualFlat : List Int :=
  completeResidual000Flat ++ completeResidual032Flat ++ completeResidual064Span00_04

theorem complete_residual_actual_toList :
    IntegerResidualGenerated.K0.residualNumerators.toList = completeResidualFlat := by
  change IntegerResidualData.k0Residual.toList = completeResidualFlat
  simp only [IntegerResidualData.k0Residual, Array.toList_append, completeResidualFlat,
    completeResidual000_actual_toList, completeResidual032_actual_toList, completeResidual064_actual_toList]

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
