/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row46
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row46_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row46.full_residual_row46_query
   digest: Exact full_residual_row46_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow46 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-42982186236363), 2605258570563,
    15927371424261, 4645039376934, 45781869196107,
    28177384086324, 41494760768934, (-22128774397488),
    22974671267064, 51692661252342, 25664534873901,
    7760977887366, (-21262191902622), (-9185814781209),
    5911644227137, 20692364070015, 24084430018605,
    (-5876162317476), 23988472015662, (-30031970524281),
    (-9100216928583), (-18009687411947), (-14395602754071),
    66481824983805, 38753629777962, 65977863169086,
    23752010010366, 26542611109872, (-32127309230412),
    (-8433191067411), 7219753925453591049, (-4906778421699),
    17198643493647, 81987594056280, 57752989246953,
    74566945312101, 23526723989736, 38430104306121,
    (-14520291616017), (-12463710397875), (-23311475452848),
    (-4906778421699), 17198643493647, 81987594056280,
    57752989246953, 74566945312101, 23526723989736,
    38430104306121, (-14520291616017), (-12463710397875),
    (-23311475452848)]

def fullResidualRow46List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-42982186236363), 2605258570563,
    15927371424261, 4645039376934, 45781869196107,
    28177384086324, 41494760768934, (-22128774397488),
    22974671267064, 51692661252342, 25664534873901,
    7760977887366, (-21262191902622), (-9185814781209),
    5911644227137, 20692364070015, 24084430018605,
    (-5876162317476), 23988472015662, (-30031970524281),
    (-9100216928583), (-18009687411947), (-14395602754071),
    66481824983805, 38753629777962, 65977863169086,
    23752010010366, 26542611109872, (-32127309230412),
    (-8433191067411), 7219753925453591049, (-4906778421699),
    17198643493647, 81987594056280, 57752989246953,
    74566945312101, 23526723989736, 38430104306121,
    (-14520291616017), (-12463710397875), (-23311475452848),
    (-4906778421699), 17198643493647, 81987594056280,
    57752989246953, 74566945312101, 23526723989736,
    38430104306121, (-14520291616017), (-12463710397875),
    (-23311475452848)]

theorem full_residual_row46_slice :
    (completeResidualFlat.drop 3082).take 67 = fullResidualRow46List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row46_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 46 j = fullResidualRow46 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3082 + j.val]! = fullResidualRow46 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow46List
    3082 67 j (fullResidualRow46 j) complete_residual_actual_toList full_residual_row46_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
