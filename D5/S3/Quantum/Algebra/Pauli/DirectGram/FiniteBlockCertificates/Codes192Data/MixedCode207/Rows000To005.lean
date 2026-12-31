/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/MixedCode207/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code207 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/MixedCode207/Rows000To005.mixed_rows_code207
   digest: Exact mixed_rows_code207 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code207Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code207_index000 :
    MixedNaturalRow directData (207 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 207 0 714 (10,44) 1
  · change directData.mixedMaps[207]!.pairNumbers[0]! = 714
    rw [mixed_numbers_code207]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,44) 12 12 3 0 207
      masks010 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[207]!.signs[0]! = 1
    rw [mixed_signs_code207]
    decide
  · exact Or.inl rfl

theorem mixed_row_code207_index001 :
    MixedNaturalRow directData (207 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 207 1 1248 (18,42) 1
  · change directData.mixedMaps[207]!.pairNumbers[1]! = 1248
    rw [mixed_numbers_code207]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,42) 10 8 5 4 207
      masks018 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[207]!.signs[1]! = 1
    rw [mixed_signs_code207]
    decide
  · exact Or.inl rfl

theorem mixed_row_code207_index002 :
    MixedNaturalRow directData (207 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 207 2 1446 (21,39) 1
  · change directData.mixedMaps[207]!.pairNumbers[2]! = 1446
    rw [mixed_numbers_code207]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,39) 6 4 9 8 207
      masks021 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[207]!.signs[2]! = 1
    rw [mixed_signs_code207]
    decide
  · exact Or.inl rfl

theorem mixed_row_code207_index003 :
    MixedNaturalRow directData (207 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 207 3 2634 (39,21) 1
  · change directData.mixedMaps[207]!.pairNumbers[3]! = 2634
    rw [mixed_numbers_code207]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,21) 9 8 6 4 207
      masks039 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[207]!.signs[3]! = 1
    rw [mixed_signs_code207]
    decide
  · exact Or.inl rfl

theorem mixed_row_code207_index004 :
    MixedNaturalRow directData (207 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 207 4 2832 (42,18) 1
  · change directData.mixedMaps[207]!.pairNumbers[4]! = 2832
    rw [mixed_numbers_code207]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,18) 5 4 10 8 207
      masks042 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[207]!.signs[4]! = 1
    rw [mixed_signs_code207]
    decide
  · exact Or.inl rfl

theorem mixed_row_code207_index005 :
    MixedNaturalRow directData (207 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 207 5 2958 (44,10) 1
  · change directData.mixedMaps[207]!.pairNumbers[5]! = 2958
    rw [mixed_numbers_code207]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,10) 3 0 12 12 207
      masks044 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[207]!.signs[5]! = 1
    rw [mixed_signs_code207]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code207 :
    ∀ i : Fin ((mixedCoordinates directData).gram 207).dimension,
      MixedRowSound directData (207 : Fin 256) i := by
  apply mixed_rows_of_natural directData 207 6 mixed_dimension_code207
  intro j
  fin_cases j
  · exact mixed_row_code207_index000
  · exact mixed_row_code207_index001
  · exact mixed_row_code207_index002
  · exact mixed_row_code207_index003
  · exact mixed_row_code207_index004
  · exact mixed_row_code207_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
