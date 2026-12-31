/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row31
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row31_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row31.full_residual_row31_query
   digest: Exact full_residual_row31_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow31 : Index → Int :=
  ![(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, (-4874949891383), (-5330172067857),
    14977504357530, 7785464150607, (-4543920215120),
    (-1649868932634), 23756735839122, 18822997365315,
    2767782092218, (-7014252929463), 19215845270622,
    7341469157022, 19004924189940, (-4502969119264),
    6216976701936, 1061872449066, 9983299281384,
    (-41025797241), 307557771378, 4248032538438,
    8788561712315, 26786963658312, 17551382739891,
    (-2290284093240), (-8131351360704), (-11988685001865),
    19421809344663, 1917180256352977044, 1790417628527,
    (-6602173844596), 16812953079858, 10097049741285,
    7756291110360, 22360594705306, 8174371298028,
    (-1280303310), (-10243938149016), 6338006421318,
    2367038359686, 4382394299283, 4962663672252,
    (-6633325270143), (-7347404947233), 22360594705306,
    8174371298028, (-1280303310), (-10243938149016),
    6338006421318, 2367038359686, 4382394299283,
    4962663672252, (-6633325270143), (-7347404947233),
    22360594705306, 8174371298028, (-1280303310),
    (-10243938149016), 6338006421318, 2367038359686,
    4382394299283, 4962663672252, (-6633325270143),
    (-7347404947233)]

def fullResidualRow31List : List Int :=
  [(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, (-4874949891383), (-5330172067857),
    14977504357530, 7785464150607, (-4543920215120),
    (-1649868932634), 23756735839122, 18822997365315,
    2767782092218, (-7014252929463), 19215845270622,
    7341469157022, 19004924189940, (-4502969119264),
    6216976701936, 1061872449066, 9983299281384,
    (-41025797241), 307557771378, 4248032538438,
    8788561712315, 26786963658312, 17551382739891,
    (-2290284093240), (-8131351360704), (-11988685001865),
    19421809344663, 1917180256352977044, 1790417628527,
    (-6602173844596), 16812953079858, 10097049741285,
    7756291110360, 22360594705306, 8174371298028,
    (-1280303310), (-10243938149016), 6338006421318,
    2367038359686, 4382394299283, 4962663672252,
    (-6633325270143), (-7347404947233), 22360594705306,
    8174371298028, (-1280303310), (-10243938149016),
    6338006421318, 2367038359686, 4382394299283,
    4962663672252, (-6633325270143), (-7347404947233),
    22360594705306, 8174371298028, (-1280303310),
    (-10243938149016), 6338006421318, 2367038359686,
    4382394299283, 4962663672252, (-6633325270143),
    (-7347404947233)]

theorem full_residual_row31_slice :
    (completeResidualFlat.drop 2077).take 67 = fullResidualRow31List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row31_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 31 j = fullResidualRow31 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2077 + j.val]! = fullResidualRow31 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow31List
    2077 67 j (fullResidualRow31 j) complete_residual_actual_toList full_residual_row31_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
