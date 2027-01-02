/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Correspondence/Factor064
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite completeFactor064_actual_toList consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Correspondence/Factor064.completeFactor064_actual_toList
   digest: Exact completeFactor064_actual_toList prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.Factor064Leaves00

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def completeFactor064Span00_02 : List Int :=
  completeFactor064Leaf00 ++ completeFactor064Leaf01

theorem completeFactor064Span00_02_query :
    (IntegerResidualData.h0FactorRows064.toList.drop 0).take (128-0) = completeFactor064Span00_02 := by
  exact complete_list_segment_join _ _ _ 0 64 128
    (by decide +kernel) (by decide +kernel) completeFactor064_segment00 completeFactor064_segment01

def completeFactor064Span02_04 : List Int :=
  completeFactor064Leaf02 ++ completeFactor064Leaf03

theorem completeFactor064Span02_04_query :
    (IntegerResidualData.h0FactorRows064.toList.drop 128).take (201-128) = completeFactor064Span02_04 := by
  exact complete_list_segment_join _ _ _ 128 192 201
    (by decide +kernel) (by decide +kernel) completeFactor064_segment02 completeFactor064_segment03

def completeFactor064Span00_04 : List Int :=
  completeFactor064Span00_02 ++ completeFactor064Span02_04

theorem completeFactor064Span00_04_query :
    (IntegerResidualData.h0FactorRows064.toList.drop 0).take (201-0) = completeFactor064Span00_04 := by
  exact complete_list_segment_join _ _ _ 0 128 201
    (by decide +kernel) (by decide +kernel) completeFactor064Span00_02_query completeFactor064Span02_04_query

theorem completeFactor064_actual_toList :
    IntegerResidualData.h0FactorRows064.toList = completeFactor064Span00_04 := by
  apply complete_list_segment_all _ _ 201
  · change IntegerResidualData.h0FactorRows064.size = 201
    exact h0Factor_rows064_size
  · exact completeFactor064Span00_04_query

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
