/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/MixedCode167/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code167 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/MixedCode167/Rows000To005.mixed_rows_code167
   digest: Exact mixed_rows_code167 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code167Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code167_index000 :
    MixedNaturalRow directData (167 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 167 0 514 (7,45) 1
  · change directData.mixedMaps[167]!.pairNumbers[0]! = 514
    rw [mixed_numbers_code167]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,45) 4 8 3 2 167
      masks007 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[167]!.signs[0]! = 1
    rw [mixed_signs_code167]
    decide
  · exact Or.inl rfl

theorem mixed_row_code167_index001 :
    MixedNaturalRow directData (167 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 167 1 1783 (26,41) 1
  · change directData.mixedMaps[167]!.pairNumbers[1]! = 1783
    rw [mixed_numbers_code167]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,41) 2 10 5 0 167
      masks026 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[167]!.signs[1]! = 1
    rw [mixed_signs_code167]
    decide
  · exact Or.inl rfl

theorem mixed_row_code167_index002 :
    MixedNaturalRow directData (167 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 167 2 1849 (27,40) 1
  · change directData.mixedMaps[167]!.pairNumbers[2]! = 1849
    rw [mixed_numbers_code167]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,40) 6 2 1 8 167
      masks027 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[167]!.signs[2]! = 1
    rw [mixed_signs_code167]
    decide
  · exact Or.inl rfl

theorem mixed_row_code167_index003 :
    MixedNaturalRow directData (167 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 167 3 2707 (40,27) 1
  · change directData.mixedMaps[167]!.pairNumbers[3]! = 2707
    rw [mixed_numbers_code167]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,27) 1 8 6 2 167
      masks040 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[167]!.signs[3]! = 1
    rw [mixed_signs_code167]
    decide
  · exact Or.inl rfl

theorem mixed_row_code167_index004 :
    MixedNaturalRow directData (167 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 167 4 2773 (41,26) 1
  · change directData.mixedMaps[167]!.pairNumbers[4]! = 2773
    rw [mixed_numbers_code167]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,26) 5 0 2 10 167
      masks041 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[167]!.signs[4]! = 1
    rw [mixed_signs_code167]
    decide
  · exact Or.inl rfl

theorem mixed_row_code167_index005 :
    MixedNaturalRow directData (167 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 167 5 3022 (45,7) 1
  · change directData.mixedMaps[167]!.pairNumbers[5]! = 3022
    rw [mixed_numbers_code167]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,7) 3 2 4 8 167
      masks045 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[167]!.signs[5]! = 1
    rw [mixed_signs_code167]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code167 :
    ∀ i : Fin ((mixedCoordinates directData).gram 167).dimension,
      MixedRowSound directData (167 : Fin 256) i := by
  apply mixed_rows_of_natural directData 167 6 mixed_dimension_code167
  intro j
  fin_cases j
  · exact mixed_row_code167_index000
  · exact mixed_row_code167_index001
  · exact mixed_row_code167_index002
  · exact mixed_row_code167_index003
  · exact mixed_row_code167_index004
  · exact mixed_row_code167_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
