/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row55
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row55_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row55.full_residual_row55_query
   digest: Exact full_residual_row55_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow55 : Index → Int :=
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
    (-24090487436961), (-52356455015931), 29859612854643,
    90186072264387, 55580667847848, 5294912803983,
    (-10739834820594), (-15007464300213), (-6307178928039),
    (-10315754096934), (-12463710397875), (-21845776619810),
    (-20578053208977), 57334610845314, 22792725991629,
    (-10649977301898), (-34151616316719), (-45292036505958),
    (-48732390042897), 7219730256453018315, (-38174742710445),
    (-11651100490557), (-38679641573067), 21248936146647,
    (-9605774537073), 6216718981077, (-29484358185942),
    (-35133187998645), (-20309011750368), (-12184837810266),
    (-7605619003224)]

def fullResidualRow55List : List Int :=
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
    (-24090487436961), (-52356455015931), 29859612854643,
    90186072264387, 55580667847848, 5294912803983,
    (-10739834820594), (-15007464300213), (-6307178928039),
    (-10315754096934), (-12463710397875), (-21845776619810),
    (-20578053208977), 57334610845314, 22792725991629,
    (-10649977301898), (-34151616316719), (-45292036505958),
    (-48732390042897), 7219730256453018315, (-38174742710445),
    (-11651100490557), (-38679641573067), 21248936146647,
    (-9605774537073), 6216718981077, (-29484358185942),
    (-35133187998645), (-20309011750368), (-12184837810266),
    (-7605619003224)]

theorem full_residual_row55_slice :
    (completeResidualFlat.drop 3685).take 67 = fullResidualRow55List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row55_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 55 j = fullResidualRow55 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3685 + j.val]! = fullResidualRow55 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow55List
    3685 67 j (fullResidualRow55 j) complete_residual_actual_toList full_residual_row55_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
