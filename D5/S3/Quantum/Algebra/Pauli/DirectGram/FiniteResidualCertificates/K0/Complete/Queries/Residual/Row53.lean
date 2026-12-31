/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row53
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row53_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row53.full_residual_row53_query
   digest: Exact full_residual_row53_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow53 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, (-2115496950435), (-22610965374027),
    (-16565221320876), (-35560220270913), (-4283126848737),
    59540041899459, 29627490156858, (-2812464956763),
    (-19260434779506), (-26198578874322), (-26674917837543),
    (-43446503916090), 36690832111329, (-2659204743228),
    (-43001266383306), (-19288714630347), (-12337733779137),
    (-9159943473414), (-10160895663270), 54441676459368,
    19780615036710, (-35965296077436), 37732327685217,
    21916165907988, 16354717007904, (-21233323188693),
    (-23819388119109), (-44404461019182), 23738241679317,
    (-6465360996171), 38430104306121, 2809820372920,
    555789052764, 2325831920082, (-3172097417148),
    (-41227046141655), (-40977133699260), 7219699464157272180,
    (-19844524272177), (-45292036505958), (-4792257796986),
    (-41335731443259), 13821045970149, (-2392997497110),
    (-4203752664375), (-25946246607633), (-10399295726028),
    (-37077098961936), 36896379048639, 11448866814858,
    51948645523830]

def fullResidualRow53List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, (-2115496950435), (-22610965374027),
    (-16565221320876), (-35560220270913), (-4283126848737),
    59540041899459, 29627490156858, (-2812464956763),
    (-19260434779506), (-26198578874322), (-26674917837543),
    (-43446503916090), 36690832111329, (-2659204743228),
    (-43001266383306), (-19288714630347), (-12337733779137),
    (-9159943473414), (-10160895663270), 54441676459368,
    19780615036710, (-35965296077436), 37732327685217,
    21916165907988, 16354717007904, (-21233323188693),
    (-23819388119109), (-44404461019182), 23738241679317,
    (-6465360996171), 38430104306121, 2809820372920,
    555789052764, 2325831920082, (-3172097417148),
    (-41227046141655), (-40977133699260), 7219699464157272180,
    (-19844524272177), (-45292036505958), (-4792257796986),
    (-41335731443259), 13821045970149, (-2392997497110),
    (-4203752664375), (-25946246607633), (-10399295726028),
    (-37077098961936), 36896379048639, 11448866814858,
    51948645523830]

theorem full_residual_row53_slice :
    (completeResidualFlat.drop 3551).take 67 = fullResidualRow53List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row53_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 53 j = fullResidualRow53 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3551 + j.val]! = fullResidualRow53 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow53List
    3551 67 j (fullResidualRow53 j) complete_residual_actual_toList full_residual_row53_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
