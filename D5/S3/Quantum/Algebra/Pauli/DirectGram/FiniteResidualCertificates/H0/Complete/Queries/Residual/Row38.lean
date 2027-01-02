/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row38
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row38_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row38.full_residual_row38_query
   digest: Exact full_residual_row38_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow38 : Index → Int :=
  ![(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, (-4874949891383), (-5330172067857),
    14977504357530, 7785464150607, (-4543920215120),
    (-1649868932634), 23756735839122, 18822997365315,
    2767782092218, (-7014252929463), 19215845270622,
    7341469157022, 3404219970580, 8138034587475,
    13740263615793, 21086853229728, (-11832902566914),
    1129559885025, (-7854495765402), 13890753452290,
    (-9549523105044), (-4495621231530), 735082091172,
    (-1931000358144), 1511468241426, (-2004979393131),
    4790827925026, 8174371298028, 10421636614818,
    12317432065653, (-23926345735578), (-11657936886453),
    (-15211957826208), 9035570398866, 1917236821694765571,
    37990376151398, 15601109236097, 14038312690623,
    (-1612859284530), 4207354587657, (-4916566627323),
    1415844746823, 3174065688300, (-11361595608246),
    22813709506544, 42028445117373, 19639178202072,
    4780797985392, (-10870373989761), (-5050160117574),
    (-14174081332554), (-7841669958408), (-6083449016931),
    (-11361595608246), 22813709506544, 42028445117373,
    19639178202072, 4780797985392, (-10870373989761),
    (-5050160117574), (-14174081332554), (-7841669958408),
    (-6083449016931)]

def fullResidualRow38List : List Int :=
  [(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, (-4874949891383), (-5330172067857),
    14977504357530, 7785464150607, (-4543920215120),
    (-1649868932634), 23756735839122, 18822997365315,
    2767782092218, (-7014252929463), 19215845270622,
    7341469157022, 3404219970580, 8138034587475,
    13740263615793, 21086853229728, (-11832902566914),
    1129559885025, (-7854495765402), 13890753452290,
    (-9549523105044), (-4495621231530), 735082091172,
    (-1931000358144), 1511468241426, (-2004979393131),
    4790827925026, 8174371298028, 10421636614818,
    12317432065653, (-23926345735578), (-11657936886453),
    (-15211957826208), 9035570398866, 1917236821694765571,
    37990376151398, 15601109236097, 14038312690623,
    (-1612859284530), 4207354587657, (-4916566627323),
    1415844746823, 3174065688300, (-11361595608246),
    22813709506544, 42028445117373, 19639178202072,
    4780797985392, (-10870373989761), (-5050160117574),
    (-14174081332554), (-7841669958408), (-6083449016931),
    (-11361595608246), 22813709506544, 42028445117373,
    19639178202072, 4780797985392, (-10870373989761),
    (-5050160117574), (-14174081332554), (-7841669958408),
    (-6083449016931)]

theorem full_residual_row38_slice :
    (completeResidualFlat.drop 2546).take 67 = fullResidualRow38List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row38_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 38 j = fullResidualRow38 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2546 + j.val]! = fullResidualRow38 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow38List
    2546 67 j (fullResidualRow38 j) complete_residual_actual_toList full_residual_row38_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
