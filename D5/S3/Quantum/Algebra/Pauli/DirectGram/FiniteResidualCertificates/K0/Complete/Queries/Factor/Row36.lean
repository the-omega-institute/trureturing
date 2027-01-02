/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row36
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row36_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row36.full_factor_row36_query
   digest: Exact full_factor_row36_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow36 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), 2291953,
    (-572064), (-202061), (-126379),
    (-1443556), (-2928372), (-954076),
    (-589864), 1421987, (-982024),
    (-554441), (-388840), (-371783),
    (-233165), 4531311, 1914265,
    (-941566), (-339908), (-213327),
    409895, 165445, 1608126,
    (-2186837), (-3244129), (-1075140),
    (-666243), 5543038, 2060048,
    4313707, 0, 0,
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

def fullFactorRow36List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), 2291953,
    (-572064), (-202061), (-126379),
    (-1443556), (-2928372), (-954076),
    (-589864), 1421987, (-982024),
    (-554441), (-388840), (-371783),
    (-233165), 4531311, 1914265,
    (-941566), (-339908), (-213327),
    409895, 165445, 1608126,
    (-2186837), (-3244129), (-1075140),
    (-666243), 5543038, 2060048,
    4313707, 0, 0,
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

theorem full_factor_row36_slice :
    (completeFactorFlat.drop 2412).take 67 = fullFactorRow36List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row36_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 36 j = fullFactorRow36 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2412 + j.val]! = fullFactorRow36 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow36List
    2412 67 j (fullFactorRow36 j) complete_factor_actual_toList full_factor_row36_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
