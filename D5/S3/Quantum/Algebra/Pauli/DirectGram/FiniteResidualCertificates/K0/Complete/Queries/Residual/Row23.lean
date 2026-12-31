/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row23
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row23_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row23.full_residual_row23_query
   digest: Exact full_residual_row23_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow23 : Index → Int :=
  ![(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 105188282911404, (-9843152101893),
    (-4712196606480), (-19200844282653), 56198996944695,
    14162766397659, 12781486647072, 9419527151892,
    96096913717068, (-42396249405906), (-40713103726416),
    (-46474143251085), 78459963759738, (-29765814178023),
    14147956930140, (-2304808331364), (-53125339181112),
    (-62181093235239), (-21450917130291), 7219891835174911959,
    (-55108685906318), (-14991591265211), (-32248899150743),
    (-49366930395332), (-53942172743162), (-19875125139914),
    43695493304463, (-52825704162066), (-12708609520959),
    (-29965917406491), (-47083948651080), (-51659190998910),
    (-17592143395662), 69107395146174, (-5064846418665),
    9909511486083, (-15492689452350), (-10896466444182),
    10501561751175, (-2812464956763), (-5763245653143),
    (-24411756141740), (-22128774397488), 69107395146174,
    (-5064846418665), 9909511486083, (-15492689452350),
    (-10896466444182), 10501561751175, (-2812464956763),
    (-5763245653143), (-24411756141740), (-22128774397488),
    69107395146174, (-5064846418665), 9909511486083,
    (-15492689452350), (-10896466444182), 10501561751175,
    (-2812464956763), (-5763245653143), (-24411756141740),
    (-22128774397488)]

def fullResidualRow23List : List Int :=
  [(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 105188282911404, (-9843152101893),
    (-4712196606480), (-19200844282653), 56198996944695,
    14162766397659, 12781486647072, 9419527151892,
    96096913717068, (-42396249405906), (-40713103726416),
    (-46474143251085), 78459963759738, (-29765814178023),
    14147956930140, (-2304808331364), (-53125339181112),
    (-62181093235239), (-21450917130291), 7219891835174911959,
    (-55108685906318), (-14991591265211), (-32248899150743),
    (-49366930395332), (-53942172743162), (-19875125139914),
    43695493304463, (-52825704162066), (-12708609520959),
    (-29965917406491), (-47083948651080), (-51659190998910),
    (-17592143395662), 69107395146174, (-5064846418665),
    9909511486083, (-15492689452350), (-10896466444182),
    10501561751175, (-2812464956763), (-5763245653143),
    (-24411756141740), (-22128774397488), 69107395146174,
    (-5064846418665), 9909511486083, (-15492689452350),
    (-10896466444182), 10501561751175, (-2812464956763),
    (-5763245653143), (-24411756141740), (-22128774397488),
    69107395146174, (-5064846418665), 9909511486083,
    (-15492689452350), (-10896466444182), 10501561751175,
    (-2812464956763), (-5763245653143), (-24411756141740),
    (-22128774397488)]

theorem full_residual_row23_slice :
    (completeResidualFlat.drop 1541).take 67 = fullResidualRow23List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row23_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 23 j = fullResidualRow23 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1541 + j.val]! = fullResidualRow23 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow23List
    1541 67 j (fullResidualRow23 j) complete_residual_actual_toList full_residual_row23_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
