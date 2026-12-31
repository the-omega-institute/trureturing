/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row65
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row65_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row65.full_residual_row65_query
   digest: Exact full_residual_row65_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow65 : Index → Int :=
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
    (-10315754096934), (-12463710397875), (-52143854360400),
    9645461376507, 57616448899977, 31515243979230,
    38943589001427, 8998844067081, 11448866814858,
    (-22026097582731), (-12184837810266), (-21939958471068),
    1822992920188, (-24509739431133), 34822340643321,
    (-14622729592878), 9486684352629, (-17146365146163),
    (-13329047348100), (-67077811576578), 7219681820822563884,
    (-78218231765817)]

def fullResidualRow65List : List Int :=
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
    (-10315754096934), (-12463710397875), (-52143854360400),
    9645461376507, 57616448899977, 31515243979230,
    38943589001427, 8998844067081, 11448866814858,
    (-22026097582731), (-12184837810266), (-21939958471068),
    1822992920188, (-24509739431133), 34822340643321,
    (-14622729592878), 9486684352629, (-17146365146163),
    (-13329047348100), (-67077811576578), 7219681820822563884,
    (-78218231765817)]

theorem full_residual_row65_slice :
    (completeResidualFlat.drop 4355).take 67 = fullResidualRow65List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row65_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 65 j = fullResidualRow65 j := by
  change IntegerResidualGenerated.K0.residualNumerators[4355 + j.val]! = fullResidualRow65 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow65List
    4355 67 j (fullResidualRow65 j) complete_residual_actual_toList full_residual_row65_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
