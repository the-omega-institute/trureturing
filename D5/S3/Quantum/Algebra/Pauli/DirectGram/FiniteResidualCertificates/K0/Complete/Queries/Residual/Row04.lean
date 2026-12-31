/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row04
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row04_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row04.full_residual_row04_query
   digest: Exact full_residual_row04_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow04 : Index → Int :=
  ![(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 7219889776601036469, (-3976614631847),
    16729701551926, (-2772616407275), 70637715142434,
    803910406068, 21510226589841, 2007908630640,
    70637715142434, 803910406068, 21510226589841,
    2007908630640, 105188282911404, (-65960158962852),
    (-45253842779079), (-64756160738280), 3423479418601,
    8204004456516, 8204004456516, 105188282911404,
    (-65960158962852), (-45253842779079), (-64756160738280),
    3423479418601, 8204004456516, 8204004456516,
    105188282911404, (-65960158962852), (-45253842779079),
    (-64756160738280), 3423479418601, 8204004456516,
    8204004456516, 105188282911404, (-65960158962852),
    (-45253842779079), (-64756160738280), 3423479418601,
    8204004456516, 8204004456516, (-58560064912404),
    (-58560064912404), (-58560064912404), 105188282911404,
    (-65960158962852), (-45253842779079), (-64756160738280),
    3423479418601, 8204004456516, 8204004456516,
    (-58560064912404), (-58560064912404), (-58560064912404),
    105188282911404, (-65960158962852), (-45253842779079),
    (-64756160738280), 3423479418601, 8204004456516,
    8204004456516, (-58560064912404), (-58560064912404),
    (-58560064912404)]

def fullResidualRow04List : List Int :=
  [(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 7219889776601036469, (-3976614631847),
    16729701551926, (-2772616407275), 70637715142434,
    803910406068, 21510226589841, 2007908630640,
    70637715142434, 803910406068, 21510226589841,
    2007908630640, 105188282911404, (-65960158962852),
    (-45253842779079), (-64756160738280), 3423479418601,
    8204004456516, 8204004456516, 105188282911404,
    (-65960158962852), (-45253842779079), (-64756160738280),
    3423479418601, 8204004456516, 8204004456516,
    105188282911404, (-65960158962852), (-45253842779079),
    (-64756160738280), 3423479418601, 8204004456516,
    8204004456516, 105188282911404, (-65960158962852),
    (-45253842779079), (-64756160738280), 3423479418601,
    8204004456516, 8204004456516, (-58560064912404),
    (-58560064912404), (-58560064912404), 105188282911404,
    (-65960158962852), (-45253842779079), (-64756160738280),
    3423479418601, 8204004456516, 8204004456516,
    (-58560064912404), (-58560064912404), (-58560064912404),
    105188282911404, (-65960158962852), (-45253842779079),
    (-64756160738280), 3423479418601, 8204004456516,
    8204004456516, (-58560064912404), (-58560064912404),
    (-58560064912404)]

theorem full_residual_row04_slice :
    (completeResidualFlat.drop 268).take 67 = fullResidualRow04List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row04_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 4 j = fullResidualRow04 j := by
  change IntegerResidualGenerated.K0.residualNumerators[268 + j.val]! = fullResidualRow04 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow04List
    268 67 j (fullResidualRow04 j) complete_residual_actual_toList full_residual_row04_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
