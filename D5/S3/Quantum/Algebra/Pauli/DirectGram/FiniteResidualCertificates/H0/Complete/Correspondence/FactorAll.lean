import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Factor000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Factor032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Factor064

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
