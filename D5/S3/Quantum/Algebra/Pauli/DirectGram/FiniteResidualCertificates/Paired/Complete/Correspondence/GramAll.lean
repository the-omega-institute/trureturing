/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/GramAll
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/GramAll.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_gram_actual_toList
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Gram000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Gram032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.Gram064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Gram000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Gram032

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
