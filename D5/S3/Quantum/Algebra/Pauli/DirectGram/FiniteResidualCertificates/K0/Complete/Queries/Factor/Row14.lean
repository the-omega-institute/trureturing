/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row14
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row14_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row14.full_factor_row14_query
   digest: Exact full_factor_row14_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow14 : Index → Int :=
  ![5868668, 1526088, (-2527273),
    1141718, 1517134, 475194,
    5314970, (-1562370), 1844307,
    1192207, 1807363, (-411309),
    (-2358595), 6675568, 4866420,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow14List : List Int :=
  [5868668, 1526088, (-2527273),
    1141718, 1517134, 475194,
    5314970, (-1562370), 1844307,
    1192207, 1807363, (-411309),
    (-2358595), 6675568, 4866420,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row14_slice :
    (completeFactorFlat.drop 938).take 67 = fullFactorRow14List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row14_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 14 j = fullFactorRow14 j := by
  change IntegerResidualGenerated.K0.factorNumerators[938 + j.val]! = fullFactorRow14 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow14List
    938 67 j (fullFactorRow14 j) complete_factor_actual_toList full_factor_row14_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
