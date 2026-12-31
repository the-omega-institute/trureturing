/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row17
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row17_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row17.full_residual_row17_query
   digest: Exact full_residual_row17_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow17 : Index → Int :=
  ![(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, (-4874949891383), (-5330172067857),
    14977504357530, 7785464150607, (-4543920215120),
    (-1649868932634), 23756735839122, 18822997365315,
    2767782092218, (-7014252929463), 19215845270622,
    7341469157022, 14330530630284, 1917179213318945004,
    (-10467948921760), (-19516110022024), (-12035500125714),
    (-16860468117987), (-16643093951406), (-10113796840602),
    (-4502969119264), 8400766418187, (-647394682077),
    (-6506558022822), (-11331526015095), (-11114151848514),
    (-10113796840602), (-4502969119264), 8400766418187,
    (-647394682077), (-6506558022822), (-11331526015095),
    (-11114151848514), 24526935975256, 8138034587475,
    7701996887871, (-1346164212393), 9086910304329,
    4261942312056, 4479316478637, 16499381435901,
    (-17766053266104), (-17766053266104), 24526935975256,
    8138034587475, 7701996887871, (-1346164212393),
    9086910304329, 4261942312056, 4479316478637,
    16499381435901, (-17766053266104), (-17766053266104),
    24526935975256, 8138034587475, 7701996887871,
    (-1346164212393), 9086910304329, 4261942312056,
    4479316478637, 16499381435901, (-17766053266104),
    (-17766053266104)]

def fullResidualRow17List : List Int :=
  [(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, (-4874949891383), (-5330172067857),
    14977504357530, 7785464150607, (-4543920215120),
    (-1649868932634), 23756735839122, 18822997365315,
    2767782092218, (-7014252929463), 19215845270622,
    7341469157022, 14330530630284, 1917179213318945004,
    (-10467948921760), (-19516110022024), (-12035500125714),
    (-16860468117987), (-16643093951406), (-10113796840602),
    (-4502969119264), 8400766418187, (-647394682077),
    (-6506558022822), (-11331526015095), (-11114151848514),
    (-10113796840602), (-4502969119264), 8400766418187,
    (-647394682077), (-6506558022822), (-11331526015095),
    (-11114151848514), 24526935975256, 8138034587475,
    7701996887871, (-1346164212393), 9086910304329,
    4261942312056, 4479316478637, 16499381435901,
    (-17766053266104), (-17766053266104), 24526935975256,
    8138034587475, 7701996887871, (-1346164212393),
    9086910304329, 4261942312056, 4479316478637,
    16499381435901, (-17766053266104), (-17766053266104),
    24526935975256, 8138034587475, 7701996887871,
    (-1346164212393), 9086910304329, 4261942312056,
    4479316478637, 16499381435901, (-17766053266104),
    (-17766053266104)]

theorem full_residual_row17_slice :
    (completeResidualFlat.drop 1139).take 67 = fullResidualRow17List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row17_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 17 j = fullResidualRow17 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1139 + j.val]! = fullResidualRow17 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow17List
    1139 67 j (fullResidualRow17 j) complete_residual_actual_toList full_residual_row17_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
