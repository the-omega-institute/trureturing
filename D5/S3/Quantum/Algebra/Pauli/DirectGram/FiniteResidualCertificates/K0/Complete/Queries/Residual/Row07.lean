/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row07
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row07_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row07.full_residual_row07_query
   digest: Exact full_residual_row07_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow07 : Index → Int :=
  ![(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-2772616407275), (-50728664497170),
    (-35870790410004), 7219787744314277649, (-25062377540805),
    (-46257966098091), 15609243408264, 69367140538773,
    (-25062377540805), (-46257966098091), 15609243408264,
    69367140538773, (-19200844282653), 9945681197166,
    12714500241531, 34339359488940, (-14978397270177),
    (-795536083584), (-795536083584), (-19200844282653),
    9945681197166, 12714500241531, 34339359488940,
    (-14978397270177), (-795536083584), (-795536083584),
    (-19200844282653), 9945681197166, 12714500241531,
    34339359488940, (-14978397270177), (-795536083584),
    (-795536083584), (-19200844282653), 9945681197166,
    12714500241531, 34339359488940, (-14978397270177),
    (-795536083584), (-795536083584), (-35486058762657),
    (-35486058762657), (-35486058762657), (-19200844282653),
    9945681197166, 12714500241531, 34339359488940,
    (-14978397270177), (-795536083584), (-795536083584),
    (-35486058762657), (-35486058762657), (-35486058762657),
    (-19200844282653), 9945681197166, 12714500241531,
    34339359488940, (-14978397270177), (-795536083584),
    (-795536083584), (-35486058762657), (-35486058762657),
    (-35486058762657)]

def fullResidualRow07List : List Int :=
  [(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-2772616407275), (-50728664497170),
    (-35870790410004), 7219787744314277649, (-25062377540805),
    (-46257966098091), 15609243408264, 69367140538773,
    (-25062377540805), (-46257966098091), 15609243408264,
    69367140538773, (-19200844282653), 9945681197166,
    12714500241531, 34339359488940, (-14978397270177),
    (-795536083584), (-795536083584), (-19200844282653),
    9945681197166, 12714500241531, 34339359488940,
    (-14978397270177), (-795536083584), (-795536083584),
    (-19200844282653), 9945681197166, 12714500241531,
    34339359488940, (-14978397270177), (-795536083584),
    (-795536083584), (-19200844282653), 9945681197166,
    12714500241531, 34339359488940, (-14978397270177),
    (-795536083584), (-795536083584), (-35486058762657),
    (-35486058762657), (-35486058762657), (-19200844282653),
    9945681197166, 12714500241531, 34339359488940,
    (-14978397270177), (-795536083584), (-795536083584),
    (-35486058762657), (-35486058762657), (-35486058762657),
    (-19200844282653), 9945681197166, 12714500241531,
    34339359488940, (-14978397270177), (-795536083584),
    (-795536083584), (-35486058762657), (-35486058762657),
    (-35486058762657)]

theorem full_residual_row07_slice :
    (completeResidualFlat.drop 469).take 67 = fullResidualRow07List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row07_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 7 j = fullResidualRow07 j := by
  change IntegerResidualGenerated.K0.residualNumerators[469 + j.val]! = fullResidualRow07 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow07List
    469 67 j (fullResidualRow07 j) complete_residual_actual_toList full_residual_row07_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
