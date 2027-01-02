/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row17
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row17_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row17.full_factor_row17_query
   digest: Exact full_factor_row17_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow17 : Index → Int :=
  ![5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, (-3004190), 9649988,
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

def fullFactorRow17List : List Int :=
  [5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, (-3004190), 9649988,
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

theorem full_factor_row17_slice :
    (completeFactorFlat.drop 1139).take 67 = fullFactorRow17List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row17_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 17 j = fullFactorRow17 j := by
  change IntegerResidualGenerated.K0.factorNumerators[1139 + j.val]! = fullFactorRow17 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow17List
    1139 67 j (fullFactorRow17 j) complete_factor_actual_toList full_factor_row17_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
