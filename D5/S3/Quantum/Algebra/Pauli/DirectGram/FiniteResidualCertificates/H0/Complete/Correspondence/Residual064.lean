/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Correspondence/Residual064
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite completeResidual064_actual_toList consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Correspondence/Residual064.completeResidual064_actual_toList
   digest: Exact completeResidual064_actual_toList prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Residual064Leaves00

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def completeResidual064Span00_02 : List Int :=
  completeResidual064Leaf00 ++ completeResidual064Leaf01

theorem completeResidual064Span00_02_query :
    (IntegerResidualData.h0ResidualRows064.toList.drop 0).take (128-0) = completeResidual064Span00_02 := by
  exact complete_list_segment_join _ _ _ 0 64 128
    (by decide +kernel) (by decide +kernel) completeResidual064_segment00 completeResidual064_segment01

def completeResidual064Span02_04 : List Int :=
  completeResidual064Leaf02 ++ completeResidual064Leaf03

theorem completeResidual064Span02_04_query :
    (IntegerResidualData.h0ResidualRows064.toList.drop 128).take (201-128) = completeResidual064Span02_04 := by
  exact complete_list_segment_join _ _ _ 128 192 201
    (by decide +kernel) (by decide +kernel) completeResidual064_segment02 completeResidual064_segment03

def completeResidual064Span00_04 : List Int :=
  completeResidual064Span00_02 ++ completeResidual064Span02_04

theorem completeResidual064Span00_04_query :
    (IntegerResidualData.h0ResidualRows064.toList.drop 0).take (201-0) = completeResidual064Span00_04 := by
  exact complete_list_segment_join _ _ _ 0 128 201
    (by decide +kernel) (by decide +kernel) completeResidual064Span00_02_query completeResidual064Span02_04_query

theorem completeResidual064_actual_toList :
    IntegerResidualData.h0ResidualRows064.toList = completeResidual064Span00_04 := by
  apply complete_list_segment_all _ _ 201
  · change IntegerResidualData.h0ResidualRows064.size = 201
    exact h0Residual_rows064_size
  · exact completeResidual064Span00_04_query

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
