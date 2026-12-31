/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row29
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row29_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row29.full_residual_row29_query
   digest: Exact full_residual_row29_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow29 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, 8925476372406, 20863775696643,
    (-7981578304128), (-23044436186310), (-15643089053658),
    36614205502182, (-4674721639071), (-19875125139914),
    46115726163111, 28416698125893, 10703743146558,
    (-11063498766771), 35540179266867, 7219802129286013542,
    (-18814653118206), 57510585368478, 59595583613148,
    36573857349183, (-11361669807609), 39959790552198,
    20274503521569, (-5180954808051), (-12434897484171),
    15636792861693, (-291094902711), 1017883179918,
    38474159360967, (-2659204743228), (-14379871092642),
    49894122164931, (-9185814781209), (-5180954808051),
    (-12434897484171), 15636792861693, (-291094902711),
    1017883179918, 38474159360967, (-2659204743228),
    (-14379871092642), 49894122164931, (-9185814781209),
    (-5180954808051), (-12434897484171), 15636792861693,
    (-291094902711), 1017883179918, 38474159360967,
    (-2659204743228), (-14379871092642), 49894122164931,
    (-9185814781209)]

def fullResidualRow29List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, 8925476372406, 20863775696643,
    (-7981578304128), (-23044436186310), (-15643089053658),
    36614205502182, (-4674721639071), (-19875125139914),
    46115726163111, 28416698125893, 10703743146558,
    (-11063498766771), 35540179266867, 7219802129286013542,
    (-18814653118206), 57510585368478, 59595583613148,
    36573857349183, (-11361669807609), 39959790552198,
    20274503521569, (-5180954808051), (-12434897484171),
    15636792861693, (-291094902711), 1017883179918,
    38474159360967, (-2659204743228), (-14379871092642),
    49894122164931, (-9185814781209), (-5180954808051),
    (-12434897484171), 15636792861693, (-291094902711),
    1017883179918, 38474159360967, (-2659204743228),
    (-14379871092642), 49894122164931, (-9185814781209),
    (-5180954808051), (-12434897484171), 15636792861693,
    (-291094902711), 1017883179918, 38474159360967,
    (-2659204743228), (-14379871092642), 49894122164931,
    (-9185814781209)]

theorem full_residual_row29_slice :
    (completeResidualFlat.drop 1943).take 67 = fullResidualRow29List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row29_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 29 j = fullResidualRow29 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1943 + j.val]! = fullResidualRow29 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow29List
    1943 67 j (fullResidualRow29 j) complete_residual_actual_toList full_residual_row29_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
