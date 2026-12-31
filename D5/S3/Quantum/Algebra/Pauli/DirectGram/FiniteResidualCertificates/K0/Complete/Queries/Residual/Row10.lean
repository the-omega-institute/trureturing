/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row10
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row10_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row10.full_residual_row10_query
   digest: Exact full_residual_row10_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow10 : Index → Int :=
  ![(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), 21510226589841, 16274429973846,
    35824927113987, 15609243408264, (-36165488827556),
    (-4115665736589), 7219828403390058093, (-13207482556851),
    (-78314888925603), 26383036304790, 70861633549773,
    (-5993082703674), 12781486647072, (-48392106179274),
    44174018753172, (-21557097970353), (-12857769669690),
    24706918846665, 2126082236553, 12781486647072,
    (-48392106179274), 44174018753172, (-21557097970353),
    (-12857769669690), 24706918846665, 2126082236553,
    12781486647072, (-48392106179274), 44174018753172,
    (-21557097970353), (-12857769669690), 24706918846665,
    2126082236553, 12781486647072, (-48392106179274),
    44174018753172, (-21557097970353), (-12857769669690),
    24706918846665, 2126082236553, 6677682688944,
    6677682688944, 6677682688944, 12781486647072,
    (-48392106179274), 44174018753172, (-21557097970353),
    (-12857769669690), 24706918846665, 2126082236553,
    6677682688944, 6677682688944, 6677682688944,
    12781486647072, (-48392106179274), 44174018753172,
    (-21557097970353), (-12857769669690), 24706918846665,
    2126082236553, 6677682688944, 6677682688944,
    6677682688944]

def fullResidualRow10List : List Int :=
  [(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), 21510226589841, 16274429973846,
    35824927113987, 15609243408264, (-36165488827556),
    (-4115665736589), 7219828403390058093, (-13207482556851),
    (-78314888925603), 26383036304790, 70861633549773,
    (-5993082703674), 12781486647072, (-48392106179274),
    44174018753172, (-21557097970353), (-12857769669690),
    24706918846665, 2126082236553, 12781486647072,
    (-48392106179274), 44174018753172, (-21557097970353),
    (-12857769669690), 24706918846665, 2126082236553,
    12781486647072, (-48392106179274), 44174018753172,
    (-21557097970353), (-12857769669690), 24706918846665,
    2126082236553, 12781486647072, (-48392106179274),
    44174018753172, (-21557097970353), (-12857769669690),
    24706918846665, 2126082236553, 6677682688944,
    6677682688944, 6677682688944, 12781486647072,
    (-48392106179274), 44174018753172, (-21557097970353),
    (-12857769669690), 24706918846665, 2126082236553,
    6677682688944, 6677682688944, 6677682688944,
    12781486647072, (-48392106179274), 44174018753172,
    (-21557097970353), (-12857769669690), 24706918846665,
    2126082236553, 6677682688944, 6677682688944,
    6677682688944]

theorem full_residual_row10_slice :
    (completeResidualFlat.drop 670).take 67 = fullResidualRow10List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row10_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 10 j = fullResidualRow10 j := by
  change IntegerResidualGenerated.K0.residualNumerators[670 + j.val]! = fullResidualRow10 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow10List
    670 67 j (fullResidualRow10 j) complete_residual_actual_toList full_residual_row10_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
