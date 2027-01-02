/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row49
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row49_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row49.full_factor_row49_query
   digest: Exact full_factor_row49_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow49 : Index → Int :=
  ![5868668, 1526088, (-2527273),
    1141718, (-611834), (-714675),
    (-2779311), 528812, (-678519),
    (-972821), (-993650), 101457,
    (-944341), (-738543), (-635214),
    48373, (-722772), (-1200374),
    (-4385141), 867837, 872237,
    547026, 399935, (-939599),
    (-1683334), (-1751747), 171058,
    841177, 339523, 217374,
    (-1531940), (-1354367), (-1151903),
    71291, 869100, 322998,
    203689, 1523263, (-1578766),
    1289077, (-1360702), 135910,
    70994, 48502, 270647,
    181304, 136624, (-2735239),
    4973087, 4918637, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow49List : List Int :=
  [5868668, 1526088, (-2527273),
    1141718, (-611834), (-714675),
    (-2779311), 528812, (-678519),
    (-972821), (-993650), 101457,
    (-944341), (-738543), (-635214),
    48373, (-722772), (-1200374),
    (-4385141), 867837, 872237,
    547026, 399935, (-939599),
    (-1683334), (-1751747), 171058,
    841177, 339523, 217374,
    (-1531940), (-1354367), (-1151903),
    71291, 869100, 322998,
    203689, 1523263, (-1578766),
    1289077, (-1360702), 135910,
    70994, 48502, 270647,
    181304, 136624, (-2735239),
    4973087, 4918637, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row49_slice :
    (completeFactorFlat.drop 3283).take 67 = fullFactorRow49List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row49_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 49 j = fullFactorRow49 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3283 + j.val]! = fullFactorRow49 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow49List
    3283 67 j (fullFactorRow49 j) complete_factor_actual_toList full_factor_row49_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
