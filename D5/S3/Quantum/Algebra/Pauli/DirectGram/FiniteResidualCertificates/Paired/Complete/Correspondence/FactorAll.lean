/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/FactorAll
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/FactorAll.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_factor_actual_toList
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.Factor000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Factor032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.Factor064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Factor032

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def completeFactorFlat : List Int :=
  completeFactor000Span00_34 ++ completeFactor032Flat ++ completeFactor064Span00_04

theorem complete_factor_actual_toList :
    IntegerResidualGenerated.H0.factorNumerators.toList = completeFactorFlat := by
  change IntegerResidualData.h0Factor.toList = completeFactorFlat
  simp only [IntegerResidualData.h0Factor, Array.toList_append, completeFactorFlat,
    completeFactor000_actual_toList, completeFactor032_actual_toList, completeFactor064_actual_toList]

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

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
