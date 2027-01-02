/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row42
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row42_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row42.full_residual_row42_query
   digest: Exact full_residual_row42_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow42 : Index → Int :=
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
    (-3745040874432), (-4112912314500), (-1612859284530),
    (-5870130640296), 1681685754684, (-13048911748774),
    1917214935436207836, (-21815949832006), (-17590580437209),
    (-20043880684035), (-37141751444577), 3369500103801,
    44916571986, (-11987459910426), (-4280507444928),
    (-4404755877093), (-1280165741470), (-13021916772150),
    (-3245094286863), (-5698394533689), (-22796265294231),
    3369500103801, 44916571986, (-11987459910426),
    (-4280507444928), (-4404755877093), (-1280165741470),
    (-13021916772150), (-3245094286863), (-5698394533689),
    (-22796265294231)]

def fullResidualRow42List : List Int :=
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
    (-3745040874432), (-4112912314500), (-1612859284530),
    (-5870130640296), 1681685754684, (-13048911748774),
    1917214935436207836, (-21815949832006), (-17590580437209),
    (-20043880684035), (-37141751444577), 3369500103801,
    44916571986, (-11987459910426), (-4280507444928),
    (-4404755877093), (-1280165741470), (-13021916772150),
    (-3245094286863), (-5698394533689), (-22796265294231),
    3369500103801, 44916571986, (-11987459910426),
    (-4280507444928), (-4404755877093), (-1280165741470),
    (-13021916772150), (-3245094286863), (-5698394533689),
    (-22796265294231)]

theorem full_residual_row42_slice :
    (completeResidualFlat.drop 2814).take 67 = fullResidualRow42List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row42_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 42 j = fullResidualRow42 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2814 + j.val]! = fullResidualRow42 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow42List
    2814 67 j (fullResidualRow42 j) complete_residual_actual_toList full_residual_row42_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
