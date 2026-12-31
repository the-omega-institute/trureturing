/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row42
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row42_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row42.full_factor_row42_query
   digest: Exact full_factor_row42_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow42 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), (-2313205),
    (-2774799), (-980099), (-613004),
    1761134, 240148, 78241,
    48373, (-722772), 1847261,
    1042946, 731438, (-377845),
    (-4047749), 1039872, (-939599),
    1644341, 593612, 372552,
    (-1026612), (-1574806), 269493,
    (-1531940), 1473815, 488438,
    302675, (-747300), (-989685),
    164857, (-3077614), (-2206253),
    (-1065706), (-711537), 3994828,
    5739591, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow42List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), (-2313205),
    (-2774799), (-980099), (-613004),
    1761134, 240148, 78241,
    48373, (-722772), 1847261,
    1042946, 731438, (-377845),
    (-4047749), 1039872, (-939599),
    1644341, 593612, 372552,
    (-1026612), (-1574806), 269493,
    (-1531940), 1473815, 488438,
    302675, (-747300), (-989685),
    164857, (-3077614), (-2206253),
    (-1065706), (-711537), 3994828,
    5739591, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row42_slice :
    (completeFactorFlat.drop 2814).take 67 = fullFactorRow42List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row42_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 42 j = fullFactorRow42 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2814 + j.val]! = fullFactorRow42 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow42List
    2814 67 j (fullFactorRow42 j) complete_factor_actual_toList full_factor_row42_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
