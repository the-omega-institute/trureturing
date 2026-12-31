/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row51
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row51_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row51.full_factor_row51_query
   digest: Exact full_factor_row51_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow51 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), (-2738212), (-2368052),
    (-1382021), (-981235), 1157484,
    458811, 162059, 101360,
    1761134, 240148, 78241,
    48373, (-722772), 1847261,
    1042946, 731438, (-3808417),
    1422323, 1039872, (-939599),
    1644341, 593612, 372552,
    (-1832147), 420930, 269493,
    (-1531940), 1473815, 488438,
    302675, (-1212268), 261419,
    164857, 1523263, 541114,
    261379, 174514, 258475,
    (-1949289), (-1331720), 270647,
    181304, 136624, (-2735239),
    (-2281088), (-937511), (-602409),
    6517622, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow51List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), (-2738212), (-2368052),
    (-1382021), (-981235), 1157484,
    458811, 162059, 101360,
    1761134, 240148, 78241,
    48373, (-722772), 1847261,
    1042946, 731438, (-3808417),
    1422323, 1039872, (-939599),
    1644341, 593612, 372552,
    (-1832147), 420930, 269493,
    (-1531940), 1473815, 488438,
    302675, (-1212268), 261419,
    164857, 1523263, 541114,
    261379, 174514, 258475,
    (-1949289), (-1331720), 270647,
    181304, 136624, (-2735239),
    (-2281088), (-937511), (-602409),
    6517622, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row51_slice :
    (completeFactorFlat.drop 3417).take 67 = fullFactorRow51List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row51_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 51 j = fullFactorRow51 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3417 + j.val]! = fullFactorRow51 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow51List
    3417 67 j (fullFactorRow51 j) complete_factor_actual_toList full_factor_row51_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
