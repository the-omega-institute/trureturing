/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row39
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row39_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row39.full_residual_row39_query
   digest: Exact full_residual_row39_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow39 : Index → Int :=
  ![(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), (-45253842779079), 8398635458499,
    77646936796704, 12714500241531, 35072817355719,
    (-11672080789446), 44174018753172, 14359568838219,
    31687292521467, (-25369383586635), 18577634800131,
    (-4622781069522), 10437767836947, (-44918478455103),
    (-27407619137646), (-41473260537687), 69241217641830,
    29894285065725, 67048774735374, 9909511486083,
    (-47057199030666), (-37784678288049), (-51798784948416),
    40465079604810, (-10604381798205), 15636792861693,
    (-32466130303068), (-41894028908127), 3099842124093,
    (-19025982732240), 58087621366866, 10532773683,
    43492157149158, (-19318877729129), (-8955476666004),
    7219757089851217857, 4784588846664, 31610133679707,
    2483771674230, 14661781540164, 35020061346699,
    82931687896563, 66481824983805, (-27688050145899),
    1489027968054, 11443486561386, 23172475449420,
    38864518047531, 9738156042054, 21916165907988,
    42274445714523, 90186072264387, 73736209351629,
    (-27688050145899), 1489027968054, 11443486561386,
    23172475449420, 38864518047531, 9738156042054,
    21916165907988, 42274445714523, 90186072264387,
    73736209351629]

def fullResidualRow39List : List Int :=
  [(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), (-45253842779079), 8398635458499,
    77646936796704, 12714500241531, 35072817355719,
    (-11672080789446), 44174018753172, 14359568838219,
    31687292521467, (-25369383586635), 18577634800131,
    (-4622781069522), 10437767836947, (-44918478455103),
    (-27407619137646), (-41473260537687), 69241217641830,
    29894285065725, 67048774735374, 9909511486083,
    (-47057199030666), (-37784678288049), (-51798784948416),
    40465079604810, (-10604381798205), 15636792861693,
    (-32466130303068), (-41894028908127), 3099842124093,
    (-19025982732240), 58087621366866, 10532773683,
    43492157149158, (-19318877729129), (-8955476666004),
    7219757089851217857, 4784588846664, 31610133679707,
    2483771674230, 14661781540164, 35020061346699,
    82931687896563, 66481824983805, (-27688050145899),
    1489027968054, 11443486561386, 23172475449420,
    38864518047531, 9738156042054, 21916165907988,
    42274445714523, 90186072264387, 73736209351629,
    (-27688050145899), 1489027968054, 11443486561386,
    23172475449420, 38864518047531, 9738156042054,
    21916165907988, 42274445714523, 90186072264387,
    73736209351629]

theorem full_residual_row39_slice :
    (completeResidualFlat.drop 2613).take 67 = fullResidualRow39List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row39_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 39 j = fullResidualRow39 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2613 + j.val]! = fullResidualRow39 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow39List
    2613 67 j (fullResidualRow39 j) complete_residual_actual_toList full_residual_row39_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
