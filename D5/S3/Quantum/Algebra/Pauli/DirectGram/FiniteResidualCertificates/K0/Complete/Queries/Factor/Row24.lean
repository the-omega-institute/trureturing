/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row24
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row24_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row24.full_factor_row24_query
   digest: Exact full_factor_row24_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow24 : Index → Int :=
  ![5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, 1421987, 3840362,
    (-2190492), (-1536234), (-388229),
    (-243479), (-178010), (-2775108),
    8383067, 0, 0,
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

def fullFactorRow24List : List Int :=
  [5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, 1421987, 3840362,
    (-2190492), (-1536234), (-388229),
    (-243479), (-178010), (-2775108),
    8383067, 0, 0,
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

theorem full_factor_row24_slice :
    (completeFactorFlat.drop 1608).take 67 = fullFactorRow24List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row24_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 24 j = fullFactorRow24 j := by
  change IntegerResidualGenerated.K0.factorNumerators[1608 + j.val]! = fullFactorRow24 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow24List
    1608 67 j (fullFactorRow24 j) complete_factor_actual_toList full_factor_row24_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
