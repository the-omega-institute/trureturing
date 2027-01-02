/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row29
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row29_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row29.full_factor_row29_query
   digest: Exact full_factor_row29_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow29 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), 2291953,
    (-572064), (-202061), (-126379),
    (-1443556), (-2928372), (-954076),
    (-589864), 1421987, (-982024),
    (-554441), (-388840), (-371783),
    (-233165), 4531311, (-2775108),
    (-3244401), (-1171238), (-735072),
    5474267, 2209568, 4794554,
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

def fullFactorRow29List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), 2291953,
    (-572064), (-202061), (-126379),
    (-1443556), (-2928372), (-954076),
    (-589864), 1421987, (-982024),
    (-554441), (-388840), (-371783),
    (-233165), 4531311, (-2775108),
    (-3244401), (-1171238), (-735072),
    5474267, 2209568, 4794554,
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

theorem full_factor_row29_slice :
    (completeFactorFlat.drop 1943).take 67 = fullFactorRow29List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row29_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 29 j = fullFactorRow29 j := by
  change IntegerResidualGenerated.K0.factorNumerators[1943 + j.val]! = fullFactorRow29 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow29List
    1943 67 j (fullFactorRow29 j) complete_factor_actual_toList full_factor_row29_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
