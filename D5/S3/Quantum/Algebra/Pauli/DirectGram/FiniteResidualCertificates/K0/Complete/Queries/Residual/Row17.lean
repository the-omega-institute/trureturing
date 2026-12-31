/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row17
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row17_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row17.full_residual_row17_query
   digest: Exact full_residual_row17_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow17 : Index → Int :=
  ![(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-65960158962852), 32000716179234,
    (-17554506357564), 9945681197166, 5361184451997,
    35882809780653, (-48392106179274), (-10813794175206),
    (-1528370570529), 31631605284609, (-32016643027281),
    (-2704790613888), (-64286815112795), 7219749531413105973,
    (-1942701777687), 3246972131535, 34398604946178,
    19003168220751, 25438368488841, (-29765814178023),
    (-22666785822813), (-6589111063689), (-1399437154467),
    29824012153980, 14428575428553, 20863775696643,
    (-29765814178023), (-22666785822813), (-6589111063689),
    (-1399437154467), 29824012153980, 14428575428553,
    20863775696643, (-9874240444431), 8602753104693,
    (-44918478455103), (-39728804545881), (-13650728916690),
    (-29046165642117), (-22610965374027), (-14509718486109),
    2605258570563, 2605258570563, (-9874240444431),
    8602753104693, (-44918478455103), (-39728804545881),
    (-13650728916690), (-29046165642117), (-22610965374027),
    (-14509718486109), 2605258570563, 2605258570563,
    (-9874240444431), 8602753104693, (-44918478455103),
    (-39728804545881), (-13650728916690), (-29046165642117),
    (-22610965374027), (-14509718486109), 2605258570563,
    2605258570563]

def fullResidualRow17List : List Int :=
  [(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-65960158962852), 32000716179234,
    (-17554506357564), 9945681197166, 5361184451997,
    35882809780653, (-48392106179274), (-10813794175206),
    (-1528370570529), 31631605284609, (-32016643027281),
    (-2704790613888), (-64286815112795), 7219749531413105973,
    (-1942701777687), 3246972131535, 34398604946178,
    19003168220751, 25438368488841, (-29765814178023),
    (-22666785822813), (-6589111063689), (-1399437154467),
    29824012153980, 14428575428553, 20863775696643,
    (-29765814178023), (-22666785822813), (-6589111063689),
    (-1399437154467), 29824012153980, 14428575428553,
    20863775696643, (-9874240444431), 8602753104693,
    (-44918478455103), (-39728804545881), (-13650728916690),
    (-29046165642117), (-22610965374027), (-14509718486109),
    2605258570563, 2605258570563, (-9874240444431),
    8602753104693, (-44918478455103), (-39728804545881),
    (-13650728916690), (-29046165642117), (-22610965374027),
    (-14509718486109), 2605258570563, 2605258570563,
    (-9874240444431), 8602753104693, (-44918478455103),
    (-39728804545881), (-13650728916690), (-29046165642117),
    (-22610965374027), (-14509718486109), 2605258570563,
    2605258570563]

theorem full_residual_row17_slice :
    (completeResidualFlat.drop 1139).take 67 = fullResidualRow17List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row17_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 17 j = fullResidualRow17 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1139 + j.val]! = fullResidualRow17 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow17List
    1139 67 j (fullResidualRow17 j) complete_residual_actual_toList full_residual_row17_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
