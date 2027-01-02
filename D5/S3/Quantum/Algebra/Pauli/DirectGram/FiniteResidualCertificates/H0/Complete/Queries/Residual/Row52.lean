/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row52
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row52_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row52.full_residual_row52_query
   digest: Exact full_residual_row52_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow52 : Index → Int :=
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
    1775483806239, (-16472032699551), (-5201042748462),
    1492851042189, (-8757780442476), 537874052079,
    (-1959897852814), 1917200269220494830, (-15499788653536),
    10571645180031, 3586116278823, (-14226636556197),
    (-2891921151717), (-6034895901606), (-8541895031241),
    702533769795, (-23216945593413), (-17448504603574),
    (-30008733664767), 9033287841864, 2047758940656,
    (-15764993894364)]

def fullResidualRow52List : List Int :=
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
    1775483806239, (-16472032699551), (-5201042748462),
    1492851042189, (-8757780442476), 537874052079,
    (-1959897852814), 1917200269220494830, (-15499788653536),
    10571645180031, 3586116278823, (-14226636556197),
    (-2891921151717), (-6034895901606), (-8541895031241),
    702533769795, (-23216945593413), (-17448504603574),
    (-30008733664767), 9033287841864, 2047758940656,
    (-15764993894364)]

theorem full_residual_row52_slice :
    (completeResidualFlat.drop 3484).take 67 = fullResidualRow52List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row52_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 52 j = fullResidualRow52 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3484 + j.val]! = fullResidualRow52 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow52List
    3484 67 j (fullResidualRow52 j) complete_residual_actual_toList full_residual_row52_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
