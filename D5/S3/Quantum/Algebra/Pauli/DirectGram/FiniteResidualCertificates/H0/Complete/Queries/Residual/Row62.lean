/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row62
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row62_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row62.full_residual_row62_query
   digest: Exact full_residual_row62_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow62 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), 8558440420398,
    (-3614252249244), (-8611860357165), (-12615808110399),
    (-2286273521415), (-6719827462062), (-3263647040940),
    (-9609948536331), (-4017985967996), 4261942312056,
    15190394458668, 4178515310541, (-24416664407421),
    8298630846441, 6198115665456, 4510862897398,
    (-14412208932264), 644452433196, (-8324325042462),
    (-30788957396769), (-14350909525017), (-11066931187884),
    (-5564304434546), 2367038359686, 11026310574708,
    2688491616954, (-18835761315657), (-1910226745635),
    (-3745040874432), (-9905928156579), (-10870373989761),
    (-11390046658419), (-2454618894156), (-16665214093671),
    (-1280165741470), (-22694437384476), 11744256068688,
    1775483806239, (-16472032699551), 1348154828280,
    616522381332, (-2454089746680), 2846315335578,
    (-23675319594498), (-17448504603574), (-25371338866731),
    4614524894265, (-1133395162614), (-14970607411617),
    (-11955175074975), (-15486252950805), (-9659420900766),
    3439985301402, 2499954546617, 1917218268687618039,
    10954111178252, 23258159140437, 16728929828832,
    421762607916]

def fullResidualRow62List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), 8558440420398,
    (-3614252249244), (-8611860357165), (-12615808110399),
    (-2286273521415), (-6719827462062), (-3263647040940),
    (-9609948536331), (-4017985967996), 4261942312056,
    15190394458668, 4178515310541, (-24416664407421),
    8298630846441, 6198115665456, 4510862897398,
    (-14412208932264), 644452433196, (-8324325042462),
    (-30788957396769), (-14350909525017), (-11066931187884),
    (-5564304434546), 2367038359686, 11026310574708,
    2688491616954, (-18835761315657), (-1910226745635),
    (-3745040874432), (-9905928156579), (-10870373989761),
    (-11390046658419), (-2454618894156), (-16665214093671),
    (-1280165741470), (-22694437384476), 11744256068688,
    1775483806239, (-16472032699551), 1348154828280,
    616522381332, (-2454089746680), 2846315335578,
    (-23675319594498), (-17448504603574), (-25371338866731),
    4614524894265, (-1133395162614), (-14970607411617),
    (-11955175074975), (-15486252950805), (-9659420900766),
    3439985301402, 2499954546617, 1917218268687618039,
    10954111178252, 23258159140437, 16728929828832,
    421762607916]

theorem full_residual_row62_slice :
    (completeResidualFlat.drop 4154).take 67 = fullResidualRow62List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row62_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 62 j = fullResidualRow62 j := by
  change IntegerResidualGenerated.H0.residualNumerators[4154 + j.val]! = fullResidualRow62 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow62List
    4154 67 j (fullResidualRow62 j) complete_residual_actual_toList full_residual_row62_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
