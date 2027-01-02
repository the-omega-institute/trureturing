/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row18
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row18_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row18.full_residual_row18_query
   digest: Exact full_residual_row18_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow18 : Index → Int :=
  ![(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), (-45253842779079), 8398635458499,
    77646936796704, 12714500241531, 35072817355719,
    (-11672080789446), 44174018753172, 14359568838219,
    31687292521467, (-25369383586635), 18577634800131,
    (-4622781069522), (-38306317576835), (-1942701777687),
    7219833474327580557, 49851249406332, 10646771917815,
    (-25241145754671), (-4921636129146), 14147956930140,
    (-58844080852623), (-17544328000221), (-28574908198749),
    7586829742833, (-28301087929653), (-7981578304128),
    14147956930140, (-58844080852623), (-17544328000221),
    (-28574908198749), 7586829742833, (-28301087929653),
    (-7981578304128), 12505099297086, (-19452447503577),
    (-27407619137646), (-23950178368479), (-996813273915),
    (-36884730946401), (-16565221320876), (-2702256249627),
    15927371424261, 15927371424261, 12505099297086,
    (-19452447503577), (-27407619137646), (-23950178368479),
    (-996813273915), (-36884730946401), (-16565221320876),
    (-2702256249627), 15927371424261, 15927371424261,
    12505099297086, (-19452447503577), (-27407619137646),
    (-23950178368479), (-996813273915), (-36884730946401),
    (-16565221320876), (-2702256249627), 15927371424261,
    15927371424261]

def fullResidualRow18List : List Int :=
  [(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), (-45253842779079), 8398635458499,
    77646936796704, 12714500241531, 35072817355719,
    (-11672080789446), 44174018753172, 14359568838219,
    31687292521467, (-25369383586635), 18577634800131,
    (-4622781069522), (-38306317576835), (-1942701777687),
    7219833474327580557, 49851249406332, 10646771917815,
    (-25241145754671), (-4921636129146), 14147956930140,
    (-58844080852623), (-17544328000221), (-28574908198749),
    7586829742833, (-28301087929653), (-7981578304128),
    14147956930140, (-58844080852623), (-17544328000221),
    (-28574908198749), 7586829742833, (-28301087929653),
    (-7981578304128), 12505099297086, (-19452447503577),
    (-27407619137646), (-23950178368479), (-996813273915),
    (-36884730946401), (-16565221320876), (-2702256249627),
    15927371424261, 15927371424261, 12505099297086,
    (-19452447503577), (-27407619137646), (-23950178368479),
    (-996813273915), (-36884730946401), (-16565221320876),
    (-2702256249627), 15927371424261, 15927371424261,
    12505099297086, (-19452447503577), (-27407619137646),
    (-23950178368479), (-996813273915), (-36884730946401),
    (-16565221320876), (-2702256249627), 15927371424261,
    15927371424261]

theorem full_residual_row18_slice :
    (completeResidualFlat.drop 1206).take 67 = fullResidualRow18List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row18_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 18 j = fullResidualRow18 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1206 + j.val]! = fullResidualRow18 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow18List
    1206 67 j (fullResidualRow18 j) complete_residual_actual_toList full_residual_row18_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
