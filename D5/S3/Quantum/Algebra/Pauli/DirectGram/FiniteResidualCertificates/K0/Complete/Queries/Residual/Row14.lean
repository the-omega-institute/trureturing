/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row14
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row14_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row14.full_residual_row14_query
   digest: Exact full_residual_row14_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow14 : Index → Int :=
  ![(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), 21510226589841, 16274429973846,
    35824927113987, 15609243408264, (-37700857308906),
    22703818324671, 70861633549773, (-13837741496370),
    (-44335037405252), 9049850240739, 7219792263726120870,
    (-25466187825606), (-40713103726416), (-32016643027281),
    18577634800131, (-29356214434965), (-18411948258363),
    20900892549636, 21294543676626, (-40713103726416),
    (-32016643027281), 18577634800131, (-29356214434965),
    (-18411948258363), 20900892549636, 21294543676626,
    (-40713103726416), (-32016643027281), 18577634800131,
    (-29356214434965), (-18411948258363), 20900892549636,
    21294543676626, (-40713103726416), (-32016643027281),
    18577634800131, (-29356214434965), (-18411948258363),
    20900892549636, 21294543676626, (-24566419231758),
    (-24566419231758), (-24566419231758), (-40713103726416),
    (-32016643027281), 18577634800131, (-29356214434965),
    (-18411948258363), 20900892549636, 21294543676626,
    (-24566419231758), (-24566419231758), (-24566419231758),
    (-40713103726416), (-32016643027281), 18577634800131,
    (-29356214434965), (-18411948258363), 20900892549636,
    21294543676626, (-24566419231758), (-24566419231758),
    (-24566419231758)]

def fullResidualRow14List : List Int :=
  [(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), 21510226589841, 16274429973846,
    35824927113987, 15609243408264, (-37700857308906),
    22703818324671, 70861633549773, (-13837741496370),
    (-44335037405252), 9049850240739, 7219792263726120870,
    (-25466187825606), (-40713103726416), (-32016643027281),
    18577634800131, (-29356214434965), (-18411948258363),
    20900892549636, 21294543676626, (-40713103726416),
    (-32016643027281), 18577634800131, (-29356214434965),
    (-18411948258363), 20900892549636, 21294543676626,
    (-40713103726416), (-32016643027281), 18577634800131,
    (-29356214434965), (-18411948258363), 20900892549636,
    21294543676626, (-40713103726416), (-32016643027281),
    18577634800131, (-29356214434965), (-18411948258363),
    20900892549636, 21294543676626, (-24566419231758),
    (-24566419231758), (-24566419231758), (-40713103726416),
    (-32016643027281), 18577634800131, (-29356214434965),
    (-18411948258363), 20900892549636, 21294543676626,
    (-24566419231758), (-24566419231758), (-24566419231758),
    (-40713103726416), (-32016643027281), 18577634800131,
    (-29356214434965), (-18411948258363), 20900892549636,
    21294543676626, (-24566419231758), (-24566419231758),
    (-24566419231758)]

theorem full_residual_row14_slice :
    (completeResidualFlat.drop 938).take 67 = fullResidualRow14List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row14_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 14 j = fullResidualRow14 j := by
  change IntegerResidualGenerated.K0.residualNumerators[938 + j.val]! = fullResidualRow14 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow14List
    938 67 j (fullResidualRow14 j) complete_residual_actual_toList full_residual_row14_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
