/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row11
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row11_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row11.full_residual_row11_query
   digest: Exact full_residual_row11_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow11 : Index → Int :=
  ![(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), 2007908630640, 32168716914708,
    (-8146972022310), 69367140538773, (-22057250990753),
    2419398431637, (-13207482556851), 7219823553168216012,
    (-72962567970237), 19370066482602, (-13837741496370),
    78655003075077, 9419527151892, (-10813794175206),
    14359568838219, 13377152890728, (-12758425593210),
    31038074966052, (-17634653057637), 9419527151892,
    (-10813794175206), 14359568838219, 13377152890728,
    (-12758425593210), 31038074966052, (-17634653057637),
    9419527151892, (-10813794175206), 14359568838219,
    13377152890728, (-12758425593210), 31038074966052,
    (-17634653057637), 9419527151892, (-10813794175206),
    14359568838219, 13377152890728, (-12758425593210),
    31038074966052, (-17634653057637), (-11180794034979),
    (-11180794034979), (-11180794034979), 9419527151892,
    (-10813794175206), 14359568838219, 13377152890728,
    (-12758425593210), 31038074966052, (-17634653057637),
    (-11180794034979), (-11180794034979), (-11180794034979),
    9419527151892, (-10813794175206), 14359568838219,
    13377152890728, (-12758425593210), 31038074966052,
    (-17634653057637), (-11180794034979), (-11180794034979),
    (-11180794034979)]

def fullResidualRow11List : List Int :=
  [(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), 2007908630640, 32168716914708,
    (-8146972022310), 69367140538773, (-22057250990753),
    2419398431637, (-13207482556851), 7219823553168216012,
    (-72962567970237), 19370066482602, (-13837741496370),
    78655003075077, 9419527151892, (-10813794175206),
    14359568838219, 13377152890728, (-12758425593210),
    31038074966052, (-17634653057637), 9419527151892,
    (-10813794175206), 14359568838219, 13377152890728,
    (-12758425593210), 31038074966052, (-17634653057637),
    9419527151892, (-10813794175206), 14359568838219,
    13377152890728, (-12758425593210), 31038074966052,
    (-17634653057637), 9419527151892, (-10813794175206),
    14359568838219, 13377152890728, (-12758425593210),
    31038074966052, (-17634653057637), (-11180794034979),
    (-11180794034979), (-11180794034979), 9419527151892,
    (-10813794175206), 14359568838219, 13377152890728,
    (-12758425593210), 31038074966052, (-17634653057637),
    (-11180794034979), (-11180794034979), (-11180794034979),
    9419527151892, (-10813794175206), 14359568838219,
    13377152890728, (-12758425593210), 31038074966052,
    (-17634653057637), (-11180794034979), (-11180794034979),
    (-11180794034979)]

theorem full_residual_row11_slice :
    (completeResidualFlat.drop 737).take 67 = fullResidualRow11List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row11_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 11 j = fullResidualRow11 j := by
  change IntegerResidualGenerated.K0.residualNumerators[737 + j.val]! = fullResidualRow11 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow11List
    737 67 j (fullResidualRow11 j) complete_residual_actual_toList full_residual_row11_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
