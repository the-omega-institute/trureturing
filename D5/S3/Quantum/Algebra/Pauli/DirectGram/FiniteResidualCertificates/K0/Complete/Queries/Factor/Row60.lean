/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row60
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row60_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row60.full_factor_row60_query
   digest: Exact full_factor_row60_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow60 : Index → Int :=
  ![5868668, 1526088, 2034922,
    (-1884070), (-611834), (-714675),
    (-417092), (-2798257), (-678519),
    (-972821), (-343614), (-937850),
    (-944341), (-738543), (-240620),
    (-589864), (-722772), (-1200374),
    (-677720), (-4418518), 872237,
    547026, 399935, (-939599),
    (-1683334), (-607688), (-1651846),
    841177, 339523, 217374,
    (-1531940), (-1354367), (-448852),
    (-1063247), 869100, 322998,
    203689, 1523263, (-1578766),
    (-762605), 1712209, 135910,
    70994, 48502, 270647,
    181304, 136624, 2385371,
    (-1653587), (-679612), 711526,
    55478, 24789, 16225,
    116108, 68642, 48979,
    (-1426754), 4874160, 1938027,
    4176132, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow60List : List Int :=
  [5868668, 1526088, 2034922,
    (-1884070), (-611834), (-714675),
    (-417092), (-2798257), (-678519),
    (-972821), (-343614), (-937850),
    (-944341), (-738543), (-240620),
    (-589864), (-722772), (-1200374),
    (-677720), (-4418518), 872237,
    547026, 399935, (-939599),
    (-1683334), (-607688), (-1651846),
    841177, 339523, 217374,
    (-1531940), (-1354367), (-448852),
    (-1063247), 869100, 322998,
    203689, 1523263, (-1578766),
    (-762605), 1712209, 135910,
    70994, 48502, 270647,
    181304, 136624, 2385371,
    (-1653587), (-679612), 711526,
    55478, 24789, 16225,
    116108, 68642, 48979,
    (-1426754), 4874160, 1938027,
    4176132, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row60_slice :
    (completeFactorFlat.drop 4020).take 67 = fullFactorRow60List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row60_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 60 j = fullFactorRow60 j := by
  change IntegerResidualGenerated.K0.factorNumerators[4020 + j.val]! = fullFactorRow60 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow60List
    4020 67 j (fullFactorRow60 j) complete_factor_actual_toList full_factor_row60_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
