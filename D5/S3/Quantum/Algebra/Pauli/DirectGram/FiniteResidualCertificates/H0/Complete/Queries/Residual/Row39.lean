/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row39
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row39_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row39.full_residual_row39_query
   digest: Exact full_residual_row39_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow39 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-11230553646026), (-2849015897871),
    (-1844367056883), 880375251756, (-21088277792153),
    5277406726020, 1066845145587, 8667919178490,
    (-15447289621049), 1415088362259, 3181333797291,
    3875114150193, (-7565333131070), 7701996887871,
    (-12186130773882), (-6698632805007), (-19735827484230),
    3419637307515, (-6725229866784), 6444542239993,
    (-8532032949297), (-20078953959129), (-17862810566172),
    (-6621099011670), 7014371927706, 2337112769277,
    420786806440, (-1280303310), (-6560301911085),
    (-14041531807017), (-27189657653301), (-4728246464370),
    (-9443078927997), 10004205528900, 37990376151398,
    1917214484531621847, (-295383944614), (-411961004949),
    (-5870130640296), (-1210728291981), 6069276931224,
    7224505565784, 14081457381927, (-6208270517904),
    26598278487495, 24526801453682, 12866383841025,
    (-5931877023072), (-11390046658419), (-6730644310104),
    549360913101, 1704589547661, 8561541363804,
    (-6208270517904), 26598278487495, 24526801453682,
    12866383841025, (-5931877023072), (-11390046658419),
    (-6730644310104), 549360913101, 1704589547661,
    8561541363804]

def fullResidualRow39List : List Int :=
  [(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-11230553646026), (-2849015897871),
    (-1844367056883), 880375251756, (-21088277792153),
    5277406726020, 1066845145587, 8667919178490,
    (-15447289621049), 1415088362259, 3181333797291,
    3875114150193, (-7565333131070), 7701996887871,
    (-12186130773882), (-6698632805007), (-19735827484230),
    3419637307515, (-6725229866784), 6444542239993,
    (-8532032949297), (-20078953959129), (-17862810566172),
    (-6621099011670), 7014371927706, 2337112769277,
    420786806440, (-1280303310), (-6560301911085),
    (-14041531807017), (-27189657653301), (-4728246464370),
    (-9443078927997), 10004205528900, 37990376151398,
    1917214484531621847, (-295383944614), (-411961004949),
    (-5870130640296), (-1210728291981), 6069276931224,
    7224505565784, 14081457381927, (-6208270517904),
    26598278487495, 24526801453682, 12866383841025,
    (-5931877023072), (-11390046658419), (-6730644310104),
    549360913101, 1704589547661, 8561541363804,
    (-6208270517904), 26598278487495, 24526801453682,
    12866383841025, (-5931877023072), (-11390046658419),
    (-6730644310104), 549360913101, 1704589547661,
    8561541363804]

theorem full_residual_row39_slice :
    (completeResidualFlat.drop 2613).take 67 = fullResidualRow39List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row39_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 39 j = fullResidualRow39 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2613 + j.val]! = fullResidualRow39 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow39List
    2613 67 j (fullResidualRow39 j) complete_residual_actual_toList full_residual_row39_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
