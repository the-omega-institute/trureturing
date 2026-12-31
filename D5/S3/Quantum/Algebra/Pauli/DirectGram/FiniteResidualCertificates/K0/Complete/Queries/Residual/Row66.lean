/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row66
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row66_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row66.full_residual_row66_query
   digest: Exact full_residual_row66_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow66 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-42982186236363), 2605258570563,
    15927371424261, 4645039376934, 45781869196107,
    28177384086324, 41494760768934, (-22128774397488),
    22974671267064, 51692661252342, 25664534873901,
    7760977887366, (-21262191902622), (-9185814781209),
    5911644227137, 20692364070015, 24084430018605,
    (-5876162317476), 23988472015662, (-30031970524281),
    (-9100216928583), (-44994993970806), 21973974630399,
    73736209351629, 57606550591194, 25325465454729,
    25786014774399, 18106428871575, (-5180490032751),
    (-7968094926462), (-23311475452848), (-28130759406486),
    9145708689447, 48552471524403, 40927012259760,
    66360027189357, 52910579199258, 51948645523830,
    (-24587571966309), (-7605619003224), (-43712936721696),
    26403309339847, (-20249228647692), 30518626738248,
    (-450697841847), 41663386011060, 31525633456515,
    31930994831373, (-76590526723194), (-78218231765817),
    7219694098458077445]

def fullResidualRow66List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-42982186236363), 2605258570563,
    15927371424261, 4645039376934, 45781869196107,
    28177384086324, 41494760768934, (-22128774397488),
    22974671267064, 51692661252342, 25664534873901,
    7760977887366, (-21262191902622), (-9185814781209),
    5911644227137, 20692364070015, 24084430018605,
    (-5876162317476), 23988472015662, (-30031970524281),
    (-9100216928583), (-44994993970806), 21973974630399,
    73736209351629, 57606550591194, 25325465454729,
    25786014774399, 18106428871575, (-5180490032751),
    (-7968094926462), (-23311475452848), (-28130759406486),
    9145708689447, 48552471524403, 40927012259760,
    66360027189357, 52910579199258, 51948645523830,
    (-24587571966309), (-7605619003224), (-43712936721696),
    26403309339847, (-20249228647692), 30518626738248,
    (-450697841847), 41663386011060, 31525633456515,
    31930994831373, (-76590526723194), (-78218231765817),
    7219694098458077445]

theorem full_residual_row66_slice :
    (completeResidualFlat.drop 4422).take 67 = fullResidualRow66List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row66_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 66 j = fullResidualRow66 j := by
  change IntegerResidualGenerated.K0.residualNumerators[4422 + j.val]! = fullResidualRow66 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow66List
    4422 67 j (fullResidualRow66 j) complete_residual_actual_toList full_residual_row66_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
