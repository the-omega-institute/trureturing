/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row35
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row35_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row35.full_residual_row35_query
   digest: Exact full_residual_row35_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow35 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-67938554636876),
    6084207491373, 24706918846665, 31038074966052,
    (-27731830849371), (-17603189286903), 20900892549636,
    15368770367478, 1874848214250, 14428575428553,
    (-28301087929653), (-41094309092463), 5356205518455,
    23082345438999, 58772526332850, (-51659190998910),
    50576325511536, 15076586154168, (-3584007350055),
    14270329285641, 2728520232405, 39959790552198,
    (-56721041711543), 46458896413347, 11881295342631,
    (-360436239801), (-5373956654121), 7219768918106400579,
    37280216757597, (-25529509580355), (-18067937653323),
    10532773683, (-8374280555781), 43361375319900,
    38883751746741, 54441676459368, (-16249445750538),
    (-18858996602523), (-30031970524281), (-25529509580355),
    (-18067937653323), 10532773683, (-8374280555781),
    43361375319900, 38883751746741, 54441676459368,
    (-16249445750538), (-18858996602523), (-30031970524281),
    (-25529509580355), (-18067937653323), 10532773683,
    (-8374280555781), 43361375319900, 38883751746741,
    54441676459368, (-16249445750538), (-18858996602523),
    (-30031970524281)]

def fullResidualRow35List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-67938554636876),
    6084207491373, 24706918846665, 31038074966052,
    (-27731830849371), (-17603189286903), 20900892549636,
    15368770367478, 1874848214250, 14428575428553,
    (-28301087929653), (-41094309092463), 5356205518455,
    23082345438999, 58772526332850, (-51659190998910),
    50576325511536, 15076586154168, (-3584007350055),
    14270329285641, 2728520232405, 39959790552198,
    (-56721041711543), 46458896413347, 11881295342631,
    (-360436239801), (-5373956654121), 7219768918106400579,
    37280216757597, (-25529509580355), (-18067937653323),
    10532773683, (-8374280555781), 43361375319900,
    38883751746741, 54441676459368, (-16249445750538),
    (-18858996602523), (-30031970524281), (-25529509580355),
    (-18067937653323), 10532773683, (-8374280555781),
    43361375319900, 38883751746741, 54441676459368,
    (-16249445750538), (-18858996602523), (-30031970524281),
    (-25529509580355), (-18067937653323), 10532773683,
    (-8374280555781), 43361375319900, 38883751746741,
    54441676459368, (-16249445750538), (-18858996602523),
    (-30031970524281)]

theorem full_residual_row35_slice :
    (completeResidualFlat.drop 2345).take 67 = fullResidualRow35List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row35_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 35 j = fullResidualRow35 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2345 + j.val]! = fullResidualRow35 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow35List
    2345 67 j (fullResidualRow35 j) complete_residual_actual_toList full_residual_row35_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
