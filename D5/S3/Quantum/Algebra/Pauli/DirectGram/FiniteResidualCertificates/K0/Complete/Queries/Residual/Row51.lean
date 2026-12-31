/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row51
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row51_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row51.full_residual_row51_query
   digest: Exact full_residual_row51_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow51 : Index → Int :=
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
    42754820530851, 74566945312101, 12280408144081,
    12576227372973, 20954441829915, 11948013264924,
    7219730902117317705, (-27077164654188), (-41227046141655),
    9756443951001, (-10649977301898), 16766460886032,
    (-24216703869996), 11973477180357, 2367605302722,
    (-2951649092304), (-42612802151502), (-3305153996001),
    (-17455035483468), 59350010254326, 38943589001427,
    66360027189357]

def fullResidualRow51List : List Int :=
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
    42754820530851, 74566945312101, 12280408144081,
    12576227372973, 20954441829915, 11948013264924,
    7219730902117317705, (-27077164654188), (-41227046141655),
    9756443951001, (-10649977301898), 16766460886032,
    (-24216703869996), 11973477180357, 2367605302722,
    (-2951649092304), (-42612802151502), (-3305153996001),
    (-17455035483468), 59350010254326, 38943589001427,
    66360027189357]

theorem full_residual_row51_slice :
    (completeResidualFlat.drop 3417).take 67 = fullResidualRow51List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row51_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 51 j = fullResidualRow51 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3417 + j.val]! = fullResidualRow51 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow51List
    3417 67 j (fullResidualRow51 j) complete_residual_actual_toList full_residual_row51_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
