/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row62
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row62_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row62.full_factor_row62_query
   digest: Exact full_factor_row62_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow62 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, (-2072894),
    (-4181646), (-842623), (-499660),
    3539326, 1998035, 380422,
    224946, (-3896540), (-3289076),
    (-1374414), (-886190), (-2514176),
    (-8557979), 2712031, (-2717498),
    (-839155), (-174883), (-103893),
    (-1660320), (-1850659), 571373,
    (-2800307), (-378751), (-73492),
    (-43496), (-963768), (-1082268),
    350714, 1071646, (-2778717),
    (-629820), (-376084), 4839460,
    3514592, (-455163), 50895,
    27067, 18598, 1246268,
    (-1902275), (-374063), (-221533),
    3308116, 1862229, (-166861),
    (-54677), (-27742), (-18785),
    (-4564993), (-6589352), (-1250726),
    (-739454), 11693938, 5286209,
    0, 0, 0,
    0]

def fullFactorRow62List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, (-2072894),
    (-4181646), (-842623), (-499660),
    3539326, 1998035, 380422,
    224946, (-3896540), (-3289076),
    (-1374414), (-886190), (-2514176),
    (-8557979), 2712031, (-2717498),
    (-839155), (-174883), (-103893),
    (-1660320), (-1850659), 571373,
    (-2800307), (-378751), (-73492),
    (-43496), (-963768), (-1082268),
    350714, 1071646, (-2778717),
    (-629820), (-376084), 4839460,
    3514592, (-455163), 50895,
    27067, 18598, 1246268,
    (-1902275), (-374063), (-221533),
    3308116, 1862229, (-166861),
    (-54677), (-27742), (-18785),
    (-4564993), (-6589352), (-1250726),
    (-739454), 11693938, 5286209,
    0, 0, 0,
    0]

theorem full_factor_row62_slice :
    (completeFactorFlat.drop 4154).take 67 = fullFactorRow62List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row62_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 62 j = fullFactorRow62 j := by
  change IntegerResidualGenerated.H0.factorNumerators[4154 + j.val]! = fullFactorRow62 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow62List
    4154 67 j (fullFactorRow62 j) complete_factor_actual_toList full_factor_row62_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
