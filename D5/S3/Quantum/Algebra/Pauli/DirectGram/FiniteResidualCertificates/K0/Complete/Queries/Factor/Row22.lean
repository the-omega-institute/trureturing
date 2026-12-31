/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row22
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row22_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row22.full_factor_row22_query
   digest: Exact full_factor_row22_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow22 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), 2291953,
    (-572064), (-202061), (-126379),
    (-1443556), (-2928372), (-954076),
    (-589864), (-3004190), (-3011911),
    (-1700496), (-1192590), 3888097,
    2438431, 7659860, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow22List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), 2291953,
    (-572064), (-202061), (-126379),
    (-1443556), (-2928372), (-954076),
    (-589864), (-3004190), (-3011911),
    (-1700496), (-1192590), 3888097,
    2438431, 7659860, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row22_slice :
    (completeFactorFlat.drop 1474).take 67 = fullFactorRow22List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row22_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 22 j = fullFactorRow22 j := by
  change IntegerResidualGenerated.K0.factorNumerators[1474 + j.val]! = fullFactorRow22 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow22List
    1474 67 j (fullFactorRow22 j) complete_factor_actual_toList full_factor_row22_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
