import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Gram000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Gram032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Gram064

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def completeGramFlat : List Int :=
  completeGram000Flat ++ completeGram032Flat ++ completeGram064Span00_04

theorem complete_gram_actual_toList :
    IntegerResidualGenerated.K0.gramNumerators.toList = completeGramFlat := by
  change IntegerResidualData.k0Gram.toList = completeGramFlat
  simp only [IntegerResidualData.k0Gram, Array.toList_append, completeGramFlat,
    completeGram000_actual_toList, completeGram032_actual_toList, completeGram064_actual_toList]

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
