/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row48
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row48_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row48.full_residual_row48_query
   digest: Exact full_residual_row48_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow48 : Index → Int :=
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
    (-15211957826208), 3242554556787, 22813709506544,
    26598278487495, 6174522202992, 8460947744535,
    44916571986, 2820899001921, 977792068968,
    (-205268572509), 403306623720, (-3814601590503),
    1917225876361664154, 37436592642548, 15163030724798,
    12800320406094, 1492851042189, 5486049049416,
    268083610158, 2068266329922, 3111605196921,
    (-3066796723731), 25681870960559, 23958386653344,
    1684824735594, 11923991745237, 616522381332,
    4609720388559, (-608245050699), 1191937669065,
    2235276536064]

def fullResidualRow48List : List Int :=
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
    (-15211957826208), 3242554556787, 22813709506544,
    26598278487495, 6174522202992, 8460947744535,
    44916571986, 2820899001921, 977792068968,
    (-205268572509), 403306623720, (-3814601590503),
    1917225876361664154, 37436592642548, 15163030724798,
    12800320406094, 1492851042189, 5486049049416,
    268083610158, 2068266329922, 3111605196921,
    (-3066796723731), 25681870960559, 23958386653344,
    1684824735594, 11923991745237, 616522381332,
    4609720388559, (-608245050699), 1191937669065,
    2235276536064]

theorem full_residual_row48_slice :
    (completeResidualFlat.drop 3216).take 67 = fullResidualRow48List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row48_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 48 j = fullResidualRow48 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3216 + j.val]! = fullResidualRow48 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow48List
    3216 67 j (fullResidualRow48 j) complete_residual_actual_toList full_residual_row48_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
