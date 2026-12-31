/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row60
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row60_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row60.full_residual_row60_query
   digest: Exact full_residual_row60_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow60 : Index → Int :=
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
    (-15671424631863), 2628998472360, 19639178202072,
    12866383841025, 28064543439746, 196601680704,
    (-4280507444928), (-3828669182052), 7031003378685,
    (-12703846987689), (-8745783605988), 6606325889709,
    1684824735594, 1038568870911, 19820816872670,
    5495896703583, 702533769795, (-5524986324),
    480751958115, (-15033246202689), (-6664878564201),
    (-6347364067176), 17514441324479, (-3334020994348),
    1917208493058018732, 9844287878646, 3439985301402,
    4215805609665, 9607948759773, (-6687358655757),
    (-788945989182)]

def fullResidualRow60List : List Int :=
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
    (-15671424631863), 2628998472360, 19639178202072,
    12866383841025, 28064543439746, 196601680704,
    (-4280507444928), (-3828669182052), 7031003378685,
    (-12703846987689), (-8745783605988), 6606325889709,
    1684824735594, 1038568870911, 19820816872670,
    5495896703583, 702533769795, (-5524986324),
    480751958115, (-15033246202689), (-6664878564201),
    (-6347364067176), 17514441324479, (-3334020994348),
    1917208493058018732, 9844287878646, 3439985301402,
    4215805609665, 9607948759773, (-6687358655757),
    (-788945989182)]

theorem full_residual_row60_slice :
    (completeResidualFlat.drop 4020).take 67 = fullResidualRow60List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row60_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 60 j = fullResidualRow60 j := by
  change IntegerResidualGenerated.H0.residualNumerators[4020 + j.val]! = fullResidualRow60 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow60List
    4020 67 j (fullResidualRow60 j) complete_residual_actual_toList full_residual_row60_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
