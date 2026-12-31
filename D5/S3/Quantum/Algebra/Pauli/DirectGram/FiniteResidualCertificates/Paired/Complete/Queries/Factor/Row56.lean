/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row56
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row56.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row56_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow56 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-3261693), (-3816642),
    (-1687177), (-1101503), (-2586829),
    (-1935670), (-390047), (-231291),
    (-2411563), (-1208489), (-230094),
    (-136056), 2902607, (-1512156),
    (-631888), (-407427), (-1655627),
    (-694568), (-448214), 3699287,
    (-708474), (-147648), (-87714),
    (-1063071), (-240189), (-143394),
    (-1402402), (-5482254), (-1063770),
    (-629587), (-8719256), (-1879185),
    (-1118553), 1071646, (-2778717),
    (-629820), (-376084), (-4584460),
    (-1174256), (-707623), 1470539,
    782045, 3211324, (-4706378),
    (-6830770), (-1343200), (-795491),
    (-11371287), (-2536643), (-1513130),
    3808417, 1932305, 4832371,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow56List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), (-3261693), (-3816642),
    (-1687177), (-1101503), (-2586829),
    (-1935670), (-390047), (-231291),
    (-2411563), (-1208489), (-230094),
    (-136056), 2902607, (-1512156),
    (-631888), (-407427), (-1655627),
    (-694568), (-448214), 3699287,
    (-708474), (-147648), (-87714),
    (-1063071), (-240189), (-143394),
    (-1402402), (-5482254), (-1063770),
    (-629587), (-8719256), (-1879185),
    (-1118553), 1071646, (-2778717),
    (-629820), (-376084), (-4584460),
    (-1174256), (-707623), 1470539,
    782045, 3211324, (-4706378),
    (-6830770), (-1343200), (-795491),
    (-11371287), (-2536643), (-1513130),
    3808417, 1932305, 4832371,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row56_slice :
    (completeFactorFlat.drop 3752).take 67 = fullFactorRow56List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row56_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 56 j = fullFactorRow56 j := by
  change IntegerResidualGenerated.H0.factorNumerators[3752 + j.val]! = fullFactorRow56 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow56List
    3752 67 j (fullFactorRow56 j) complete_factor_actual_toList full_factor_row56_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow56 : Index → Int :=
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
    (-964116), 1523263, 541114,
    261379, 174514, 804315,
    420142, 287034, (-1110836),
    (-744137), 1752505, (-2735239),
    (-2281088), (-937511), (-602409),
    (-3436914), (-1535730), (-1005168),
    2518470, 1488892, 4328822,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow56List : List Int :=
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
    (-964116), 1523263, 541114,
    261379, 174514, 804315,
    420142, 287034, (-1110836),
    (-744137), 1752505, (-2735239),
    (-2281088), (-937511), (-602409),
    (-3436914), (-1535730), (-1005168),
    2518470, 1488892, 4328822,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row56_slice :
    (completeFactorFlat.drop 3752).take 67 = fullFactorRow56List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row56_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 56 j = fullFactorRow56 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3752 + j.val]! = fullFactorRow56 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow56List
    3752 67 j (fullFactorRow56 j) complete_factor_actual_toList full_factor_row56_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
