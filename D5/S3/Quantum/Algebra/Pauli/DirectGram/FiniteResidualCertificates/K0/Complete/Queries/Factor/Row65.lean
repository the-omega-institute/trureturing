/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row65
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row65_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row65.full_factor_row65_query
   digest: Exact full_factor_row65_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow65 : Index → Int :=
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
    164857, 1523263, 541114,
    261379, 174514, 804315,
    420142, 287034, (-1110836),
    1479521, (-1198346), 2385371,
    620774, 255134, 163939,
    935320, 417933, 273546,
    (-1087283), 479379, (-844630),
    (-1426754), (-2244406), (-892404),
    (-569677), (-3404697), (-1475877),
    (-959239), 2409807, 4277582,
    0]

def fullFactorRow65List : List Int :=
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
    164857, 1523263, 541114,
    261379, 174514, 804315,
    420142, 287034, (-1110836),
    1479521, (-1198346), 2385371,
    620774, 255134, 163939,
    935320, 417933, 273546,
    (-1087283), 479379, (-844630),
    (-1426754), (-2244406), (-892404),
    (-569677), (-3404697), (-1475877),
    (-959239), 2409807, 4277582,
    0]

theorem full_factor_row65_slice :
    (completeFactorFlat.drop 4355).take 67 = fullFactorRow65List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row65_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 65 j = fullFactorRow65 j := by
  change IntegerResidualGenerated.K0.factorNumerators[4355 + j.val]! = fullFactorRow65 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow65List
    4355 67 j (fullFactorRow65 j) complete_factor_actual_toList full_factor_row65_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
