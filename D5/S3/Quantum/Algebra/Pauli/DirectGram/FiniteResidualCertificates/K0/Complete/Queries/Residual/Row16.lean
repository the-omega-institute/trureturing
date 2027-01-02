/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row16
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row16_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row16.full_residual_row16_query
   digest: Exact full_residual_row16_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow16 : Index → Int :=
  ![(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 105188282911404, (-9843152101893),
    (-4712196606480), (-19200844282653), 56198996944695,
    14162766397659, 12781486647072, 9419527151892,
    96096913717068, (-42396249405906), (-40713103726416),
    (-46474143251085), 7219882864729695600, (-64286815112795),
    (-38306317576835), (-60700241259812), (-69359304886454),
    (-57910210522373), (-50859582364217), 78459963759738,
    (-4501756376172), 21478741159788, (-915182523189),
    (-9574246149831), 1874848214250, 8925476372406,
    78459963759738, (-4501756376172), 21478741159788,
    (-915182523189), (-9574246149831), 1874848214250,
    8925476372406, 113603332650192, (-15542729699013),
    10437767836947, (-11956155846030), (-20615219472672),
    (-9166125108591), (-2115496950435), (-24836748079385),
    (-42982186236363), (-42982186236363), 113603332650192,
    (-15542729699013), 10437767836947, (-11956155846030),
    (-20615219472672), (-9166125108591), (-2115496950435),
    (-24836748079385), (-42982186236363), (-42982186236363),
    113603332650192, (-15542729699013), 10437767836947,
    (-11956155846030), (-20615219472672), (-9166125108591),
    (-2115496950435), (-24836748079385), (-42982186236363),
    (-42982186236363)]

def fullResidualRow16List : List Int :=
  [(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 105188282911404, (-9843152101893),
    (-4712196606480), (-19200844282653), 56198996944695,
    14162766397659, 12781486647072, 9419527151892,
    96096913717068, (-42396249405906), (-40713103726416),
    (-46474143251085), 7219882864729695600, (-64286815112795),
    (-38306317576835), (-60700241259812), (-69359304886454),
    (-57910210522373), (-50859582364217), 78459963759738,
    (-4501756376172), 21478741159788, (-915182523189),
    (-9574246149831), 1874848214250, 8925476372406,
    78459963759738, (-4501756376172), 21478741159788,
    (-915182523189), (-9574246149831), 1874848214250,
    8925476372406, 113603332650192, (-15542729699013),
    10437767836947, (-11956155846030), (-20615219472672),
    (-9166125108591), (-2115496950435), (-24836748079385),
    (-42982186236363), (-42982186236363), 113603332650192,
    (-15542729699013), 10437767836947, (-11956155846030),
    (-20615219472672), (-9166125108591), (-2115496950435),
    (-24836748079385), (-42982186236363), (-42982186236363),
    113603332650192, (-15542729699013), 10437767836947,
    (-11956155846030), (-20615219472672), (-9166125108591),
    (-2115496950435), (-24836748079385), (-42982186236363),
    (-42982186236363)]

theorem full_residual_row16_slice :
    (completeResidualFlat.drop 1072).take 67 = fullResidualRow16List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row16_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 16 j = fullResidualRow16 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1072 + j.val]! = fullResidualRow16 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow16List
    1072 67 j (fullResidualRow16 j) complete_residual_actual_toList full_residual_row16_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
