/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row43
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row43_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row43.full_factor_row43_query
   digest: Exact full_factor_row43_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow43 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), 2291953,
    (-572064), (-202061), (-126379),
    (-1443556), (-2928372), (-954076),
    (-589864), (-722772), 1847261,
    1042946, 731438, (-377845),
    (-236967), (-4172464), (-939599),
    1644341, 593612, 372552,
    (-1026612), (-414370), (-1543029),
    (-1531940), 1473815, 488438,
    302675, (-747300), (-277731),
    (-964116), (-3077614), (-2206253),
    (-1065706), (-711537), 3994828,
    2086741, 5346814, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow43List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), 1655379, (-538176),
    (-314086), (-223001), 2291953,
    (-572064), (-202061), (-126379),
    (-1443556), (-2928372), (-954076),
    (-589864), (-722772), 1847261,
    1042946, 731438, (-377845),
    (-236967), (-4172464), (-939599),
    1644341, 593612, 372552,
    (-1026612), (-414370), (-1543029),
    (-1531940), 1473815, 488438,
    302675, (-747300), (-277731),
    (-964116), (-3077614), (-2206253),
    (-1065706), (-711537), 3994828,
    2086741, 5346814, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row43_slice :
    (completeFactorFlat.drop 2881).take 67 = fullFactorRow43List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row43_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 43 j = fullFactorRow43 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2881 + j.val]! = fullFactorRow43 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow43List
    2881 67 j (fullFactorRow43 j) complete_factor_actual_toList full_factor_row43_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
