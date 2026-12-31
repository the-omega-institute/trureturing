/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row49
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row49_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row49.full_residual_row49_query
   digest: Exact full_residual_row49_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow49 : Index → Int :=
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
    43492157149158, (-46304184287988), (-18508328166438),
    11443486561386, 34736089852827, 6378665709240,
    (-20753479477269), (-13916137853079), 54649620361314,
    86655884838534, 81987594056280, (-17434957382282),
    (-23971954726434), 7219764194194487133, 1024032903927,
    20954441829915, (-6335542033920), 2325831920082,
    20572255926387, 57334610845314, 48270633469740,
    (-10500088180032), (-18548267950674), 27525437061837,
    26600726900286, 21236279884578, (-6053703979257),
    2607669974745, 20854093981050, 57616448899977,
    48552471524403]

def fullResidualRow49List : List Int :=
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
    43492157149158, (-46304184287988), (-18508328166438),
    11443486561386, 34736089852827, 6378665709240,
    (-20753479477269), (-13916137853079), 54649620361314,
    86655884838534, 81987594056280, (-17434957382282),
    (-23971954726434), 7219764194194487133, 1024032903927,
    20954441829915, (-6335542033920), 2325831920082,
    20572255926387, 57334610845314, 48270633469740,
    (-10500088180032), (-18548267950674), 27525437061837,
    26600726900286, 21236279884578, (-6053703979257),
    2607669974745, 20854093981050, 57616448899977,
    48552471524403]

theorem full_residual_row49_slice :
    (completeResidualFlat.drop 3283).take 67 = fullResidualRow49List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row49_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 49 j = fullResidualRow49 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3283 + j.val]! = fullResidualRow49 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow49List
    3283 67 j (fullResidualRow49 j) complete_residual_actual_toList full_residual_row49_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
