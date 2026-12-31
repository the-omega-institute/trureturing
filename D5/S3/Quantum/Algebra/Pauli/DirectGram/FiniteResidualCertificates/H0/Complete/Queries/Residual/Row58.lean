/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row58
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row58_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row58.full_residual_row58_query
   digest: Exact full_residual_row58_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow58 : Index → Int :=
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
    (-205268572509), 403306623720, 2734595986239,
    25681870960559, 35903864083230, 11624240816331,
    2697389079099, (-6034895901606), (-4418810490666),
    (-16635313039917), (-13597521475824), (-8578642022808),
    (-11209497000834), 1917256176371842449, 40639775385308,
    17514441324479, (-5143028326644), (-15486252950805),
    (-12386288475483), (-19696924819065), (-17440442509698),
    (-14891518028595)]

def fullResidualRow58List : List Int :=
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
    (-205268572509), 403306623720, 2734595986239,
    25681870960559, 35903864083230, 11624240816331,
    2697389079099, (-6034895901606), (-4418810490666),
    (-16635313039917), (-13597521475824), (-8578642022808),
    (-11209497000834), 1917256176371842449, 40639775385308,
    17514441324479, (-5143028326644), (-15486252950805),
    (-12386288475483), (-19696924819065), (-17440442509698),
    (-14891518028595)]

theorem full_residual_row58_slice :
    (completeResidualFlat.drop 3886).take 67 = fullResidualRow58List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row58_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 58 j = fullResidualRow58 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3886 + j.val]! = fullResidualRow58 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow58List
    3886 67 j (fullResidualRow58 j) complete_residual_actual_toList full_residual_row58_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
