/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row46
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row46_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row46.full_factor_row46_query
   digest: Exact full_factor_row46_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow46 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), (-473589), 2132010,
    1244265, 883428, (-864248),
    1796836, 634669, 396954,
    (-1539210), 1540593, 501932,
    310322, 2151118, 217465,
    122779, 86107, 343242,
    215265, 157382, 2914549,
    53114, 19174, 12034,
    85323, 34439, 22049,
    (-493034), (-2542512), (-842616),
    (-522152), (-4113688), (-1528835),
    (-964116), (-3077614), (-2206253),
    (-1065706), (-711537), (-3279384),
    (-1713021), (-1170306), 2213546,
    1482831, 5171514, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow46List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), (-473589), 2132010,
    1244265, 883428, (-864248),
    1796836, 634669, 396954,
    (-1539210), 1540593, 501932,
    310322, 2151118, 217465,
    122779, 86107, 343242,
    215265, 157382, 2914549,
    53114, 19174, 12034,
    85323, 34439, 22049,
    (-493034), (-2542512), (-842616),
    (-522152), (-4113688), (-1528835),
    (-964116), (-3077614), (-2206253),
    (-1065706), (-711537), (-3279384),
    (-1713021), (-1170306), 2213546,
    1482831, 5171514, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row46_slice :
    (completeFactorFlat.drop 3082).take 67 = fullFactorRow46List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row46_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 46 j = fullFactorRow46 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3082 + j.val]! = fullFactorRow46 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow46List
    3082 67 j (fullFactorRow46 j) complete_factor_actual_toList full_factor_row46_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
