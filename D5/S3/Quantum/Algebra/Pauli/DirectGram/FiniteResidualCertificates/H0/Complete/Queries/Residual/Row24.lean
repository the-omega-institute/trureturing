/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row24
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row24_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row24.full_residual_row24_query
   digest: Exact full_residual_row24_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow24 : Index → Int :=
  ![(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, (-4874949891383), (-5330172067857),
    14977504357530, 7785464150607, (-4543920215120),
    (-1649868932634), 23756735839122, 18822997365315,
    2767782092218, (-7014252929463), 19215845270622,
    7341469157022, 19004924189940, (-4502969119264),
    6216976701936, 1061872449066, 9983299281384,
    (-41025797241), 307557771378, 19248101348058,
    1917193271523118875, 5747719881431, (-1126421558878),
    446381385957, (-6422629624476), (-7510815657267),
    15719190606522, 8788561712315, 26389180877631,
    19515039437322, 17622618647205, 10753607636772,
    9665421603981, 4287121706296, (-9549523105044),
    (-8532032949297), (-20372401751559), (-11147405432163),
    (-14412208932264), (-13414135180875), 7301039222334,
    (-25089622040262), (-7913384779014), 4287121706296,
    (-9549523105044), (-8532032949297), (-20372401751559),
    (-11147405432163), (-14412208932264), (-13414135180875),
    7301039222334, (-25089622040262), (-7913384779014),
    4287121706296, (-9549523105044), (-8532032949297),
    (-20372401751559), (-11147405432163), (-14412208932264),
    (-13414135180875), 7301039222334, (-25089622040262),
    (-7913384779014)]

def fullResidualRow24List : List Int :=
  [(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, (-4874949891383), (-5330172067857),
    14977504357530, 7785464150607, (-4543920215120),
    (-1649868932634), 23756735839122, 18822997365315,
    2767782092218, (-7014252929463), 19215845270622,
    7341469157022, 19004924189940, (-4502969119264),
    6216976701936, 1061872449066, 9983299281384,
    (-41025797241), 307557771378, 19248101348058,
    1917193271523118875, 5747719881431, (-1126421558878),
    446381385957, (-6422629624476), (-7510815657267),
    15719190606522, 8788561712315, 26389180877631,
    19515039437322, 17622618647205, 10753607636772,
    9665421603981, 4287121706296, (-9549523105044),
    (-8532032949297), (-20372401751559), (-11147405432163),
    (-14412208932264), (-13414135180875), 7301039222334,
    (-25089622040262), (-7913384779014), 4287121706296,
    (-9549523105044), (-8532032949297), (-20372401751559),
    (-11147405432163), (-14412208932264), (-13414135180875),
    7301039222334, (-25089622040262), (-7913384779014),
    4287121706296, (-9549523105044), (-8532032949297),
    (-20372401751559), (-11147405432163), (-14412208932264),
    (-13414135180875), 7301039222334, (-25089622040262),
    (-7913384779014)]

theorem full_residual_row24_slice :
    (completeResidualFlat.drop 1608).take 67 = fullResidualRow24List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row24_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 24 j = fullResidualRow24 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1608 + j.val]! = fullResidualRow24 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow24List
    1608 67 j (fullResidualRow24 j) complete_residual_actual_toList full_residual_row24_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
