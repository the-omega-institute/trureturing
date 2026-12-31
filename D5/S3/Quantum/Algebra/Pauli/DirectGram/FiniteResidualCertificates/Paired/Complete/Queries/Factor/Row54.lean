/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row54
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row54.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row54_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow54 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-3261693), (-3816642),
    (-1687177), (-1101503), (-2586829),
    (-1935670), (-390047), (-231291),
    (-2411563), (-1208489), (-230094),
    (-136056), (-2527517), (-4387229),
    (-1833301), (-1182070), (-4803482),
    (-2015153), (-1300405), 4629767,
    3040498, 633650, 376433,
    4562292, 1030800, 615392,
    4553746, 1718920, 333537,
    197402, 2733858, 589204,
    350714, 1071646, (-2778717),
    (-629820), (-376084), (-4584460),
    (-1174256), (-707623), 3540152,
    (-613462), (-421513), (-4706378),
    (-6830770), (-1343200), (-795491),
    (-11371287), (-2536643), (-1513130),
    6449004, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow54List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), (-3261693), (-3816642),
    (-1687177), (-1101503), (-2586829),
    (-1935670), (-390047), (-231291),
    (-2411563), (-1208489), (-230094),
    (-136056), (-2527517), (-4387229),
    (-1833301), (-1182070), (-4803482),
    (-2015153), (-1300405), 4629767,
    3040498, 633650, 376433,
    4562292, 1030800, 615392,
    4553746, 1718920, 333537,
    197402, 2733858, 589204,
    350714, 1071646, (-2778717),
    (-629820), (-376084), (-4584460),
    (-1174256), (-707623), 3540152,
    (-613462), (-421513), (-4706378),
    (-6830770), (-1343200), (-795491),
    (-11371287), (-2536643), (-1513130),
    6449004, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row54_slice :
    (completeFactorFlat.drop 3618).take 67 = fullFactorRow54List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row54_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 54 j = fullFactorRow54 j := by
  change IntegerResidualGenerated.H0.factorNumerators[3618 + j.val]! = fullFactorRow54 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow54List
    3618 67 j (fullFactorRow54 j) complete_factor_actual_toList full_factor_row54_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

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
