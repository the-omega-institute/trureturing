/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row59
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row59_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row59.full_residual_row59_query
   digest: Exact full_residual_row59_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow59 : Index → Int :=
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
    (-2171712880194), 3535593190701, 6340329588567,
    23958386653344, 18204012511355, (-4085189145609),
    (-10002612390342), (-8541895031241), (-8086621144173),
    (-3899197255239), (-6038588430732), 4079021896950,
    (-6921414307797), 40639775385308, 1917216435095753649,
    (-3334020994348), (-9509198616411), (-9659420900766),
    (-7720267949316), 1373022145287, (-1547678284932),
    6099977070837]

def fullResidualRow59List : List Int :=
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
    (-2171712880194), 3535593190701, 6340329588567,
    23958386653344, 18204012511355, (-4085189145609),
    (-10002612390342), (-8541895031241), (-8086621144173),
    (-3899197255239), (-6038588430732), 4079021896950,
    (-6921414307797), 40639775385308, 1917216435095753649,
    (-3334020994348), (-9509198616411), (-9659420900766),
    (-7720267949316), 1373022145287, (-1547678284932),
    6099977070837]

theorem full_residual_row59_slice :
    (completeResidualFlat.drop 3953).take 67 = fullResidualRow59List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row59_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 59 j = fullResidualRow59 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3953 + j.val]! = fullResidualRow59 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow59List
    3953 67 j (fullResidualRow59 j) complete_residual_actual_toList full_residual_row59_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
