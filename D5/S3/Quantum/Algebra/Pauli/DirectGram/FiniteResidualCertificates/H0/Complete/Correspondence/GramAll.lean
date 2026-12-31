import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Gram000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Gram032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Gram064

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def completeGramFlat : List Int :=
  completeGram000Flat ++ completeGram032Flat ++ completeGram064Span00_04

theorem complete_gram_actual_toList :
    IntegerResidualGenerated.H0.gramNumerators.toList = completeGramFlat := by
  change IntegerResidualData.h0Gram.toList = completeGramFlat
  simp only [IntegerResidualData.h0Gram, Array.toList_append, completeGramFlat,
    completeGram000_actual_toList, completeGram032_actual_toList, completeGram064_actual_toList]

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
