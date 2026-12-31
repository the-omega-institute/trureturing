/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row45
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row45_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row45.full_residual_row45_query
   digest: Exact full_residual_row45_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow45 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-42982186236363), 2605258570563,
    15927371424261, 4645039376934, 45781869196107,
    28177384086324, 41494760768934, (-24411756141740),
    (-8131323391983), (-14157155311200), (-15118735217751),
    61666207513713, 21351269433087, 49894122164931,
    14680552364577, (-6733452826980), 13854870606654,
    4981307524182, (-6640823139390), (-18858996602523),
    (-24090487436961), (-25371148457072), (-6509964529827),
    82931687896563, 36727747034616, 45947310518340,
    (-12773839584627), (-6571282061916), (-33253998125700),
    7219785355941171519, (-8433191067411), (-36959285544984),
    13302709587387, 86655884838534, 43945534373103,
    42754820530851, (-24780697735761), (-6465360996171),
    (-19380238492329), (-10315754096934), (-7968094926462),
    (-36959285544984), 13302709587387, 86655884838534,
    43945534373103, 42754820530851, (-24780697735761),
    (-6465360996171), (-19380238492329), (-10315754096934),
    (-7968094926462)]

def fullResidualRow45List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-42982186236363), 2605258570563,
    15927371424261, 4645039376934, 45781869196107,
    28177384086324, 41494760768934, (-24411756141740),
    (-8131323391983), (-14157155311200), (-15118735217751),
    61666207513713, 21351269433087, 49894122164931,
    14680552364577, (-6733452826980), 13854870606654,
    4981307524182, (-6640823139390), (-18858996602523),
    (-24090487436961), (-25371148457072), (-6509964529827),
    82931687896563, 36727747034616, 45947310518340,
    (-12773839584627), (-6571282061916), (-33253998125700),
    7219785355941171519, (-8433191067411), (-36959285544984),
    13302709587387, 86655884838534, 43945534373103,
    42754820530851, (-24780697735761), (-6465360996171),
    (-19380238492329), (-10315754096934), (-7968094926462),
    (-36959285544984), 13302709587387, 86655884838534,
    43945534373103, 42754820530851, (-24780697735761),
    (-6465360996171), (-19380238492329), (-10315754096934),
    (-7968094926462)]

theorem full_residual_row45_slice :
    (completeResidualFlat.drop 3015).take 67 = fullResidualRow45List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row45_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 45 j = fullResidualRow45 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3015 + j.val]! = fullResidualRow45 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow45List
    3015 67 j (fullResidualRow45 j) complete_residual_actual_toList full_residual_row45_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
