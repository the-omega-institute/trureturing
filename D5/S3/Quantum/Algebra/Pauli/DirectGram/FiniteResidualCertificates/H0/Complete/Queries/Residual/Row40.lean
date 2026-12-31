/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row40
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row40_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row40.full_residual_row40_query
   digest: Exact full_residual_row40_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow40 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, (-5088326693879), (-11512072667667),
    (-663966580563), (-20643119111394), (-7928347471616),
    (-4106019147516), 7643276855643, (-8468313766692),
    (-1212246661340), (-7225123040421), 8258832580713,
    (-8873247707103), (-64569881519), (-1346164212393),
    (-16490182841418), 4230295814823, (-9568847313597),
    7332537185259, (-3975662632227), 4683006457987,
    (-20372401751559), (-37629135621363), (-18725151230994),
    (-5281140391956), 2100250254531, (-3740341547085),
    (-5074981057718), (-10243938149016), (-29018242056375),
    (-4927820597193), (-26000590421091), (-9793259525049),
    (-15671424631863), 8422014314439, 15601109236097,
    (-295383944614), 1917216713364058392, 13393935682920,
    1681685754684, 5177755459812, 8756613738522,
    (-3462764612229), 1644944514720, (-4794706717398),
    6174522202992, 6023191776459, 28064543439746,
    9257631034080, (-2454618894156), 1041450810972,
    4620309089682, (-7599069261069), (-2491360134120),
    (-4794706717398), 6174522202992, 6023191776459,
    28064543439746, 9257631034080, (-2454618894156),
    1041450810972, 4620309089682, (-7599069261069),
    (-2491360134120)]

def fullResidualRow40List : List Int :=
  [(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, (-5088326693879), (-11512072667667),
    (-663966580563), (-20643119111394), (-7928347471616),
    (-4106019147516), 7643276855643, (-8468313766692),
    (-1212246661340), (-7225123040421), 8258832580713,
    (-8873247707103), (-64569881519), (-1346164212393),
    (-16490182841418), 4230295814823, (-9568847313597),
    7332537185259, (-3975662632227), 4683006457987,
    (-20372401751559), (-37629135621363), (-18725151230994),
    (-5281140391956), 2100250254531, (-3740341547085),
    (-5074981057718), (-10243938149016), (-29018242056375),
    (-4927820597193), (-26000590421091), (-9793259525049),
    (-15671424631863), 8422014314439, 15601109236097,
    (-295383944614), 1917216713364058392, 13393935682920,
    1681685754684, 5177755459812, 8756613738522,
    (-3462764612229), 1644944514720, (-4794706717398),
    6174522202992, 6023191776459, 28064543439746,
    9257631034080, (-2454618894156), 1041450810972,
    4620309089682, (-7599069261069), (-2491360134120),
    (-4794706717398), 6174522202992, 6023191776459,
    28064543439746, 9257631034080, (-2454618894156),
    1041450810972, 4620309089682, (-7599069261069),
    (-2491360134120)]

theorem full_residual_row40_slice :
    (completeResidualFlat.drop 2680).take 67 = fullResidualRow40List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row40_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 40 j = fullResidualRow40 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2680 + j.val]! = fullResidualRow40 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow40List
    2680 67 j (fullResidualRow40 j) complete_residual_actual_toList full_residual_row40_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
