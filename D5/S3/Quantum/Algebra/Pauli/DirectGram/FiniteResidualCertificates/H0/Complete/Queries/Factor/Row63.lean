/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row63
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row63_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row63.full_factor_row63_query
   digest: Exact full_factor_row63_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow63 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), (-3896540), (-3289076),
    (-1374414), (-886190), (-2514176),
    (-1054746), (-8915247), (-2717498),
    (-839155), (-174883), (-103893),
    (-1660320), (-375131), (-1900179),
    (-2800307), (-378751), (-73492),
    (-43496), (-963768), (-207712),
    (-1118553), 1071646, (-2778717),
    (-629820), (-376084), 4839460,
    1239571, 3320089, 50895,
    27067, 18598, 1246268,
    (-1902275), (-374063), (-221533),
    3308116, 737956, 1717894,
    (-54677), (-27742), (-18785),
    (-4564993), (-6589352), (-1250726),
    (-739454), 11693938, 2520330,
    4646713, 0, 0,
    0]

def fullFactorRow63List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), (-3896540), (-3289076),
    (-1374414), (-886190), (-2514176),
    (-1054746), (-8915247), (-2717498),
    (-839155), (-174883), (-103893),
    (-1660320), (-375131), (-1900179),
    (-2800307), (-378751), (-73492),
    (-43496), (-963768), (-207712),
    (-1118553), 1071646, (-2778717),
    (-629820), (-376084), 4839460,
    1239571, 3320089, 50895,
    27067, 18598, 1246268,
    (-1902275), (-374063), (-221533),
    3308116, 737956, 1717894,
    (-54677), (-27742), (-18785),
    (-4564993), (-6589352), (-1250726),
    (-739454), 11693938, 2520330,
    4646713, 0, 0,
    0]

theorem full_factor_row63_slice :
    (completeFactorFlat.drop 4221).take 67 = fullFactorRow63List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row63_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 63 j = fullFactorRow63 j := by
  change IntegerResidualGenerated.H0.factorNumerators[4221 + j.val]! = fullFactorRow63 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow63List
    4221 67 j (fullFactorRow63 j) complete_factor_actual_toList full_factor_row63_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
