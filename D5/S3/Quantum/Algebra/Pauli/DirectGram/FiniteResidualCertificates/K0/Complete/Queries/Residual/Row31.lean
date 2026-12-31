/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row31
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row31_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row31.full_residual_row31_query
   digest: Exact full_residual_row31_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow31 : Index → Int :=
  ![(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-65960158962852), 32000716179234,
    (-17554506357564), 9945681197166, 5361184451997,
    35882809780653, (-48392106179274), (-10813794175206),
    (-1528370570529), 31631605284609, (-32016643027281),
    (-2704790613888), (-4501756376172), (-22666785822813),
    (-58844080852623), (-40404795050169), (-6775630740846),
    (-18264780405531), 13472460890163, (-52825704162066),
    49181456625576, 23586356156418, 24393454580088,
    33737287954986, 32223056084604, 57510585368478,
    (-58266520759469), 7219795143606933294, 20833942072020,
    24270387965241, 54319323190275, 46458896413347,
    71818796701773, 15121068527268, 16612087699746,
    (-41894028908127), (-50274474274926), 13093187416290,
    (-7699044066183), (-19288714630347), 29302462972233,
    (-6733452826980), 20692364070015, 15121068527268,
    16612087699746, (-41894028908127), (-50274474274926),
    13093187416290, (-7699044066183), (-19288714630347),
    29302462972233, (-6733452826980), 20692364070015,
    15121068527268, 16612087699746, (-41894028908127),
    (-50274474274926), 13093187416290, (-7699044066183),
    (-19288714630347), 29302462972233, (-6733452826980),
    20692364070015]

def fullResidualRow31List : List Int :=
  [(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-65960158962852), 32000716179234,
    (-17554506357564), 9945681197166, 5361184451997,
    35882809780653, (-48392106179274), (-10813794175206),
    (-1528370570529), 31631605284609, (-32016643027281),
    (-2704790613888), (-4501756376172), (-22666785822813),
    (-58844080852623), (-40404795050169), (-6775630740846),
    (-18264780405531), 13472460890163, (-52825704162066),
    49181456625576, 23586356156418, 24393454580088,
    33737287954986, 32223056084604, 57510585368478,
    (-58266520759469), 7219795143606933294, 20833942072020,
    24270387965241, 54319323190275, 46458896413347,
    71818796701773, 15121068527268, 16612087699746,
    (-41894028908127), (-50274474274926), 13093187416290,
    (-7699044066183), (-19288714630347), 29302462972233,
    (-6733452826980), 20692364070015, 15121068527268,
    16612087699746, (-41894028908127), (-50274474274926),
    13093187416290, (-7699044066183), (-19288714630347),
    29302462972233, (-6733452826980), 20692364070015,
    15121068527268, 16612087699746, (-41894028908127),
    (-50274474274926), 13093187416290, (-7699044066183),
    (-19288714630347), 29302462972233, (-6733452826980),
    20692364070015]

theorem full_residual_row31_slice :
    (completeResidualFlat.drop 2077).take 67 = fullResidualRow31List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row31_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 31 j = fullResidualRow31 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2077 + j.val]! = fullResidualRow31 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow31List
    2077 67 j (fullResidualRow31 j) complete_residual_actual_toList full_residual_row31_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
