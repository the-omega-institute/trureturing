/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row49
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row49_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row49.full_residual_row49_query
   digest: Exact full_residual_row49_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow49 : Index → Int :=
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
    (-9443078927997), 4211189686821, 42028445117373,
    24526801453682, 6023191776459, (-13764431077683),
    (-11987459910426), (-10372289004363), 4188530500869,
    (-2171712880194), 3535593190701, (-208867988175),
    37436592642548, 1917221804955276534, 5273611411739,
    (-7643313418377), (-8757780442476), (-5925393959121),
    5260567039806, 1883567019984, 8025636761649,
    2516523958494, 35903864083230, 18204012511355,
    1038568870911, (-1339622722581), (-2454089746680),
    378296736675, 11564257735602, 8187257715780,
    14329327457445]

def fullResidualRow49List : List Int :=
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
    (-9443078927997), 4211189686821, 42028445117373,
    24526801453682, 6023191776459, (-13764431077683),
    (-11987459910426), (-10372289004363), 4188530500869,
    (-2171712880194), 3535593190701, (-208867988175),
    37436592642548, 1917221804955276534, 5273611411739,
    (-7643313418377), (-8757780442476), (-5925393959121),
    5260567039806, 1883567019984, 8025636761649,
    2516523958494, 35903864083230, 18204012511355,
    1038568870911, (-1339622722581), (-2454089746680),
    378296736675, 11564257735602, 8187257715780,
    14329327457445]

theorem full_residual_row49_slice :
    (completeResidualFlat.drop 3283).take 67 = fullResidualRow49List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row49_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 49 j = fullResidualRow49 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3283 + j.val]! = fullResidualRow49 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow49List
    3283 67 j (fullResidualRow49 j) complete_residual_actual_toList full_residual_row49_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
