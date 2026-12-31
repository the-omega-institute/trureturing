/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Correspondence/Gram064
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite completeGram064_actual_toList consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Correspondence/Gram064.completeGram064_actual_toList
   digest: Exact completeGram064_actual_toList prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.Gram064Leaves00

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def completeGram064Span00_02 : List Int :=
  completeGram064Leaf00 ++ completeGram064Leaf01

theorem completeGram064Span00_02_query :
    (IntegerResidualData.k0GramRows064.toList.drop 0).take (128-0) = completeGram064Span00_02 := by
  exact H0Queries.complete_list_segment_join _ _ _ 0 64 128
    (by decide +kernel) (by decide +kernel) completeGram064_segment00 completeGram064_segment01

def completeGram064Span02_04 : List Int :=
  completeGram064Leaf02 ++ completeGram064Leaf03

theorem completeGram064Span02_04_query :
    (IntegerResidualData.k0GramRows064.toList.drop 128).take (201-128) = completeGram064Span02_04 := by
  exact H0Queries.complete_list_segment_join _ _ _ 128 192 201
    (by decide +kernel) (by decide +kernel) completeGram064_segment02 completeGram064_segment03

def completeGram064Span00_04 : List Int :=
  completeGram064Span00_02 ++ completeGram064Span02_04

theorem completeGram064Span00_04_query :
    (IntegerResidualData.k0GramRows064.toList.drop 0).take (201-0) = completeGram064Span00_04 := by
  exact H0Queries.complete_list_segment_join _ _ _ 0 128 201
    (by decide +kernel) (by decide +kernel) completeGram064Span00_02_query completeGram064Span02_04_query

theorem completeGram064_actual_toList :
    IntegerResidualData.k0GramRows064.toList = completeGram064Span00_04 := by
  apply H0Queries.complete_list_segment_all _ _ 201
  · change IntegerResidualData.k0GramRows064.size = 201
    exact k0Gram_rows064_size
  · exact completeGram064Span00_04_query

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
