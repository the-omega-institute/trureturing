/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row61
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row61_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row61.full_residual_row61_query
   digest: Exact full_residual_row61_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow61 : Index → Int :=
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
    20389075621893, (-24474882952476), 48072508235136,
    38864518047531, 29794569919686, (-59933759555802),
    (-20442303199494), (-51146149506606), 67917332225457,
    42754820530851, 74566945312101, (-18017669596509),
    42799741958457, 21236279884578, 20670531252525,
    (-42612802151502), (-28035251826318), (-25946246607633),
    33748189812216, 6216718981077, 46784363556249,
    37481155756495, 1261991148759, (-8940378374136),
    (-32849992321641), 7219709315956277514, (-59309263630848),
    (-67991849277924), 32102428341258, 9486684352629,
    41663386011060]

def fullResidualRow61List : List Int :=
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
    20389075621893, (-24474882952476), 48072508235136,
    38864518047531, 29794569919686, (-59933759555802),
    (-20442303199494), (-51146149506606), 67917332225457,
    42754820530851, 74566945312101, (-18017669596509),
    42799741958457, 21236279884578, 20670531252525,
    (-42612802151502), (-28035251826318), (-25946246607633),
    33748189812216, 6216718981077, 46784363556249,
    37481155756495, 1261991148759, (-8940378374136),
    (-32849992321641), 7219709315956277514, (-59309263630848),
    (-67991849277924), 32102428341258, 9486684352629,
    41663386011060]

theorem full_residual_row61_slice :
    (completeResidualFlat.drop 4087).take 67 = fullResidualRow61List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row61_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 61 j = fullResidualRow61 j := by
  change IntegerResidualGenerated.K0.residualNumerators[4087 + j.val]! = fullResidualRow61 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow61List
    4087 67 j (fullResidualRow61 j) complete_residual_actual_toList full_residual_row61_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
