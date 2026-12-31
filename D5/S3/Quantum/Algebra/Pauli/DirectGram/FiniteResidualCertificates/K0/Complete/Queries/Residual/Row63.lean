/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row63
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row63_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row63.full_residual_row63_query
   digest: Exact full_residual_row63_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow63 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, (-2115496950435), (-22610965374027),
    (-16565221320876), (-35560220270913), (-4283126848737),
    59540041899459, 29627490156858, (-2812464956763),
    (-19260434779506), (-26198578874322), (-26674917837543),
    (-43446503916090), 36690832111329, (-2659204743228),
    (-43001266383306), (-19288714630347), (-12337733779137),
    (-9159943473414), (-10160895663270), 54441676459368,
    19780615036710, (-35965296077436), 37732327685217,
    21916165907988, 16354717007904, (-21233323188693),
    (-23819388119109), (-44404461019182), 23738241679317,
    (-6465360996171), 38430104306121, (-27488257367670),
    30779303638248, 2607669974745, 5550420570453,
    (-17455035483468), (-7683188244336), (-37077098961936),
    (-2560626186624), (-35133187998645), 18517797097569,
    27874395846781, (-5502048120162), (-22312589232681),
    (-42713703952425), (-67991849277924), (-67930156317639),
    7219698549520329675, 14327787621411, (-13329047348100),
    31930994831373]

def fullResidualRow63List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, (-2115496950435), (-22610965374027),
    (-16565221320876), (-35560220270913), (-4283126848737),
    59540041899459, 29627490156858, (-2812464956763),
    (-19260434779506), (-26198578874322), (-26674917837543),
    (-43446503916090), 36690832111329, (-2659204743228),
    (-43001266383306), (-19288714630347), (-12337733779137),
    (-9159943473414), (-10160895663270), 54441676459368,
    19780615036710, (-35965296077436), 37732327685217,
    21916165907988, 16354717007904, (-21233323188693),
    (-23819388119109), (-44404461019182), 23738241679317,
    (-6465360996171), 38430104306121, (-27488257367670),
    30779303638248, 2607669974745, 5550420570453,
    (-17455035483468), (-7683188244336), (-37077098961936),
    (-2560626186624), (-35133187998645), 18517797097569,
    27874395846781, (-5502048120162), (-22312589232681),
    (-42713703952425), (-67991849277924), (-67930156317639),
    7219698549520329675, 14327787621411, (-13329047348100),
    31930994831373]

theorem full_residual_row63_slice :
    (completeResidualFlat.drop 4221).take 67 = fullResidualRow63List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row63_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 63 j = fullResidualRow63 j := by
  change IntegerResidualGenerated.K0.residualNumerators[4221 + j.val]! = fullResidualRow63 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow63List
    4221 67 j (fullResidualRow63 j) complete_residual_actual_toList full_residual_row63_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
