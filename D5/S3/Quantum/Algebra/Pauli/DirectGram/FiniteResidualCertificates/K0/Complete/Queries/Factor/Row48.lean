/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row48
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row48_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row48.full_factor_row48_query
   digest: Exact full_factor_row48_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow48 : Index → Int :=
  ![5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, (-722772), (-4374827),
    1237435, 867837, 872237,
    547026, 399935, (-939599),
    (-2414114), 272557, 171058,
    841177, 339523, 217374,
    (-1531940), (-1774248), 115045,
    71291, 869100, 322998,
    203689, 1523263, 28338,
    (-2037994), (-1360702), 135910,
    70994, 48502, 270647,
    181304, 136624, (-2735239),
    6994611, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow48List : List Int :=
  [5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, (-722772), (-4374827),
    1237435, 867837, 872237,
    547026, 399935, (-939599),
    (-2414114), 272557, 171058,
    841177, 339523, 217374,
    (-1531940), (-1774248), 115045,
    71291, 869100, 322998,
    203689, 1523263, 28338,
    (-2037994), (-1360702), 135910,
    70994, 48502, 270647,
    181304, 136624, (-2735239),
    6994611, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row48_slice :
    (completeFactorFlat.drop 3216).take 67 = fullFactorRow48List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row48_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 48 j = fullFactorRow48 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3216 + j.val]! = fullFactorRow48 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow48List
    3216 67 j (fullFactorRow48 j) complete_factor_actual_toList full_factor_row48_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
