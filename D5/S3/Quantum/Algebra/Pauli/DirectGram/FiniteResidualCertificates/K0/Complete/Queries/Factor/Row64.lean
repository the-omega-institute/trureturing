/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row64
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row64_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row64.full_factor_row64_query
   digest: Exact full_factor_row64_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow64 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), (-473589), 2132010,
    1244265, 883428, (-864248),
    1796836, 634669, 396954,
    (-1539210), 1540593, 501932,
    310322, (-2275060), (-1812422),
    (-1023276), (-717643), (-2860689),
    (-1794090), (-1311674), 2080612,
    773069, 279080, 175151,
    1241858, 501249, 320916,
    3222881, 434750, 144081,
    89284, 703410, 261419,
    164857, 1523263, 541114,
    261379, 174514, 804315,
    420142, 287034, 945561,
    (-1590236), (-1198346), 2385371,
    620774, 255134, 163939,
    935320, 417933, 273546,
    (-104086), (-1183704), (-844630),
    (-1426754), (-2244406), (-892404),
    (-569677), (-3404697), (-1475877),
    (-959239), 4909671, 0,
    0]

def fullFactorRow64List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), (-473589), 2132010,
    1244265, 883428, (-864248),
    1796836, 634669, 396954,
    (-1539210), 1540593, 501932,
    310322, (-2275060), (-1812422),
    (-1023276), (-717643), (-2860689),
    (-1794090), (-1311674), 2080612,
    773069, 279080, 175151,
    1241858, 501249, 320916,
    3222881, 434750, 144081,
    89284, 703410, 261419,
    164857, 1523263, 541114,
    261379, 174514, 804315,
    420142, 287034, 945561,
    (-1590236), (-1198346), 2385371,
    620774, 255134, 163939,
    935320, 417933, 273546,
    (-104086), (-1183704), (-844630),
    (-1426754), (-2244406), (-892404),
    (-569677), (-3404697), (-1475877),
    (-959239), 4909671, 0,
    0]

theorem full_factor_row64_slice :
    (completeFactorFlat.drop 4288).take 67 = fullFactorRow64List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row64_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 64 j = fullFactorRow64 j := by
  change IntegerResidualGenerated.K0.factorNumerators[4288 + j.val]! = fullFactorRow64 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow64List
    4288 67 j (fullFactorRow64 j) complete_factor_actual_toList full_factor_row64_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
