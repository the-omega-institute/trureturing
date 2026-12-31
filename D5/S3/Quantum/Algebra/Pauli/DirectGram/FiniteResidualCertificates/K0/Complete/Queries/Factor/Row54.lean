/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row54
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row54_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row54.full_factor_row54_query
   digest: Exact full_factor_row54_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow54 : Index → Int :=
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
    (-1590236), (-1198346), (-2735239),
    (-2281088), (-937511), (-602409),
    (-3436914), (-1535730), (-1005168),
    5224767, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow54List : List Int :=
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
    (-1590236), (-1198346), (-2735239),
    (-2281088), (-937511), (-602409),
    (-3436914), (-1535730), (-1005168),
    5224767, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row54_slice :
    (completeFactorFlat.drop 3618).take 67 = fullFactorRow54List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row54_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 54 j = fullFactorRow54 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3618 + j.val]! = fullFactorRow54 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow54List
    3618 67 j (fullFactorRow54 j) complete_factor_actual_toList full_factor_row54_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
