/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode250/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code250 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode250/Rows000To005.mixed_rows_code250
   digest: Exact mixed_rows_code250 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code250Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code250_index000 :
    MixedNaturalRow directData (250 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 250 0 1003 (14,65) 1
  · change directData.mixedMaps[250]!.pairNumbers[0]! = 1003
    rw [mixed_numbers_code250]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,65) 8 12 2 3 250
      masks014 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[250]!.signs[0]! = 1
    rw [mixed_signs_code250]
    decide
  · exact Or.inl rfl

theorem mixed_row_code250_index001 :
    MixedNaturalRow directData (250 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 250 1 1738 (25,63) 1
  · change directData.mixedMaps[250]!.pairNumbers[1]! = 1738
    rw [mixed_numbers_code250]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,63) 10 10 0 5 250
      masks025 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[250]!.signs[1]! = 1
    rw [mixed_signs_code250]
    decide
  · exact Or.inl rfl

theorem mixed_row_code250_index002 :
    MixedNaturalRow directData (250 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 250 2 2002 (29,59) 1
  · change directData.mixedMaps[250]!.pairNumbers[2]! = 2002
    rw [mixed_numbers_code250]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,59) 2 6 8 9 250
      masks029 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[250]!.signs[2]! = 1
    rw [mixed_signs_code250]
    decide
  · exact Or.inl rfl

theorem mixed_row_code250_index003 :
    MixedNaturalRow directData (250 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 250 3 3982 (59,29) 1
  · change directData.mixedMaps[250]!.pairNumbers[3]! = 3982
    rw [mixed_numbers_code250]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,29) 8 9 2 6 250
      masks059 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[250]!.signs[3]! = 1
    rw [mixed_signs_code250]
    decide
  · exact Or.inl rfl

theorem mixed_row_code250_index004 :
    MixedNaturalRow directData (250 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 250 4 4246 (63,25) 1
  · change directData.mixedMaps[250]!.pairNumbers[4]! = 4246
    rw [mixed_numbers_code250]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,25) 0 5 10 10 250
      masks063 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[250]!.signs[4]! = 1
    rw [mixed_signs_code250]
    decide
  · exact Or.inl rfl

theorem mixed_row_code250_index005 :
    MixedNaturalRow directData (250 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 250 5 4369 (65,14) 1
  · change directData.mixedMaps[250]!.pairNumbers[5]! = 4369
    rw [mixed_numbers_code250]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,14) 2 3 8 12 250
      masks065 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[250]!.signs[5]! = 1
    rw [mixed_signs_code250]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code250 :
    ∀ i : Fin ((mixedCoordinates directData).gram 250).dimension,
      MixedRowSound directData (250 : Fin 256) i := by
  apply mixed_rows_of_natural directData 250 6 mixed_dimension_code250
  intro j
  fin_cases j
  · exact mixed_row_code250_index000
  · exact mixed_row_code250_index001
  · exact mixed_row_code250_index002
  · exact mixed_row_code250_index003
  · exact mixed_row_code250_index004
  · exact mixed_row_code250_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
