/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row56
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row56_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row56.full_residual_row56_query
   digest: Exact full_residual_row56_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow56 : Index → Int :=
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
    (-7968094926462), (-23311475452848), 2167318334104,
    (-21077805896037), 48270633469740, 32204494272159,
    16766460886032, 9760118815458, (-4792257796986),
    (-51293864426475), (-38174742710445), 7219727450141692761,
    14508880602183, (-26028187872885), 25336165158315,
    12957200130699, 46784363556249, 27578583333477,
    18517797097569, (-42837808012758), (-21939958471068),
    (-43712936721696)]

def fullResidualRow56List : List Int :=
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
    (-7968094926462), (-23311475452848), 2167318334104,
    (-21077805896037), 48270633469740, 32204494272159,
    16766460886032, 9760118815458, (-4792257796986),
    (-51293864426475), (-38174742710445), 7219727450141692761,
    14508880602183, (-26028187872885), 25336165158315,
    12957200130699, 46784363556249, 27578583333477,
    18517797097569, (-42837808012758), (-21939958471068),
    (-43712936721696)]

theorem full_residual_row56_slice :
    (completeResidualFlat.drop 3752).take 67 = fullResidualRow56List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row56_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 56 j = fullResidualRow56 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3752 + j.val]! = fullResidualRow56 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow56List
    3752 67 j (fullResidualRow56 j) complete_residual_actual_toList full_residual_row56_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
