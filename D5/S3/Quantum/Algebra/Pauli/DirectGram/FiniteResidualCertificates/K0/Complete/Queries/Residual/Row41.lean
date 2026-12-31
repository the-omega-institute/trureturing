/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row41
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row41_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row41.full_residual_row41_query
   digest: Exact full_residual_row41_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow41 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 3423479418601, (-11807884495638),
    (-14120471644587), (-14978397270177), (-61164289285011),
    22184394914484, (-12857769669690), (-12758425593210),
    (-25887640913343), 3480778782954, (-18411948258363),
    (-15642898181262), (-20615219472672), (-13650728916690),
    (-996813273915), (-23500311451713), (-20669571051525),
    16566083082252, 11874840641631, (-10896466444182),
    8935312925817, 8605340420625, 4620502229643,
    (-32599083550572), 1306767956967, 1017883179918,
    (-45268116270300), 13093187416290, 26652339857124,
    26321630935086, 4860687000609, 43361375319900,
    20389075621893, 2510423606383, 11702930850666,
    31610133679707, 10941649106454, 7219671346679125950,
    (-55706214255879), (-77864953833381), 55204460140302,
    45947310518340, 65977863169086, (-10247020696836),
    2559940055442, 6378665709240, (-10796228467497),
    (-59933759555802), 925416388809, (-21233323188693),
    14552062425945, 5294912803983, 25325465454729,
    (-10247020696836), 2559940055442, 6378665709240,
    (-10796228467497), (-59933759555802), 925416388809,
    (-21233323188693), 14552062425945, 5294912803983,
    25325465454729]

def fullResidualRow41List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 3423479418601, (-11807884495638),
    (-14120471644587), (-14978397270177), (-61164289285011),
    22184394914484, (-12857769669690), (-12758425593210),
    (-25887640913343), 3480778782954, (-18411948258363),
    (-15642898181262), (-20615219472672), (-13650728916690),
    (-996813273915), (-23500311451713), (-20669571051525),
    16566083082252, 11874840641631, (-10896466444182),
    8935312925817, 8605340420625, 4620502229643,
    (-32599083550572), 1306767956967, 1017883179918,
    (-45268116270300), 13093187416290, 26652339857124,
    26321630935086, 4860687000609, 43361375319900,
    20389075621893, 2510423606383, 11702930850666,
    31610133679707, 10941649106454, 7219671346679125950,
    (-55706214255879), (-77864953833381), 55204460140302,
    45947310518340, 65977863169086, (-10247020696836),
    2559940055442, 6378665709240, (-10796228467497),
    (-59933759555802), 925416388809, (-21233323188693),
    14552062425945, 5294912803983, 25325465454729,
    (-10247020696836), 2559940055442, 6378665709240,
    (-10796228467497), (-59933759555802), 925416388809,
    (-21233323188693), 14552062425945, 5294912803983,
    25325465454729]

theorem full_residual_row41_slice :
    (completeResidualFlat.drop 2747).take 67 = fullResidualRow41List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row41_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 41 j = fullResidualRow41 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2747 + j.val]! = fullResidualRow41 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow41List
    2747 67 j (fullResidualRow41 j) complete_residual_actual_toList full_residual_row41_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
