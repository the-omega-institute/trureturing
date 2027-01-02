/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row45
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row45_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row45.full_factor_row45_query
   digest: Exact full_factor_row45_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow45 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), (-473589), 2132010,
    1244265, 883428, (-864248),
    1796836, 634669, 396954,
    (-1539210), 1540593, 501932,
    310322, 2151118, 217465,
    122779, 86107, 343242,
    215265, 157382, (-1774824),
    (-2249721), (-812155), (-509711),
    (-3613952), (-1458692), (-933903),
    3222881, 434750, 144081,
    89284, 703410, 261419,
    164857, (-3077614), (-2206253),
    (-1065706), (-711537), (-3279384),
    (-1713021), (-1170306), 2213546,
    5379902, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow45List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), (-473589), 2132010,
    1244265, 883428, (-864248),
    1796836, 634669, 396954,
    (-1539210), 1540593, 501932,
    310322, 2151118, 217465,
    122779, 86107, 343242,
    215265, 157382, (-1774824),
    (-2249721), (-812155), (-509711),
    (-3613952), (-1458692), (-933903),
    3222881, 434750, 144081,
    89284, 703410, 261419,
    164857, (-3077614), (-2206253),
    (-1065706), (-711537), (-3279384),
    (-1713021), (-1170306), 2213546,
    5379902, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row45_slice :
    (completeFactorFlat.drop 3015).take 67 = fullFactorRow45List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row45_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 45 j = fullFactorRow45 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3015 + j.val]! = fullFactorRow45 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow45List
    3015 67 j (fullFactorRow45 j) complete_factor_actual_toList full_factor_row45_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
