/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart14.holo_row_code254_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code254_index000 :
    HoloNaturalRow directData (254 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 254 0 680 (sortPair 10 65) 1
  · change directData.holoMaps[254]!.pairNumbers[0]! = 680
    rw [holo_numbers_code254]
    decide
  · exact row_decode_of_list_query directData 680 (sortPair 10 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 65) 12 12 2 3 254
      masks010 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[254]!.signs[0]! = 1
    rw [holo_signs_code254]
    decide
  · exact Or.inl rfl

theorem holo_row_code254_index001 :
    HoloNaturalRow directData (254 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 254 1 1412 (sortPair 25 62) 1
  · change directData.holoMaps[254]!.pairNumbers[1]! = 1412
    rw [holo_numbers_code254]
    decide
  · exact row_decode_of_list_query directData 1412 (sortPair 25 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 62) 10 10 4 5 254
      masks025 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[254]!.signs[1]! = 1
    rw [holo_signs_code254]
    decide
  · exact Or.inl rfl

theorem holo_row_code254_index002 :
    HoloNaturalRow directData (254 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 254 2 1529 (sortPair 28 59) 1
  · change directData.holoMaps[254]!.pairNumbers[2]! = 1529
    rw [holo_numbers_code254]
    decide
  · exact row_decode_of_list_query directData 1529 (sortPair 28 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 59) 6 6 8 9 254
      masks028 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[254]!.signs[2]! = 1
    rw [holo_signs_code254]
    decide
  · exact Or.inl rfl

theorem holo_rows_code254 :
    ∀ i : Fin ((holoCoordinates directData).gram 254).dimension,
      HoloRowSound directData (254 : Fin 256) i := by
  apply holo_rows_of_natural directData 254 3 holo_dimension_code254
  intro j
  fin_cases j
  · exact holo_row_code254_index000
  · exact holo_row_code254_index001
  · exact holo_row_code254_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code254_index000 :
    MixedNaturalRow directData (254 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 254 0 735 (10,65) 1
  · change directData.mixedMaps[254]!.pairNumbers[0]! = 735
    rw [mixed_numbers_code254]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,65) 12 12 2 3 254
      masks010 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[254]!.signs[0]! = 1
    rw [mixed_signs_code254]
    decide
  · exact Or.inl rfl

theorem mixed_row_code254_index001 :
    MixedNaturalRow directData (254 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 254 1 1737 (25,62) 1
  · change directData.mixedMaps[254]!.pairNumbers[1]! = 1737
    rw [mixed_numbers_code254]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,62) 10 10 4 5 254
      masks025 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[254]!.signs[1]! = 1
    rw [mixed_signs_code254]
    decide
  · exact Or.inl rfl

theorem mixed_row_code254_index002 :
    MixedNaturalRow directData (254 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 254 2 1935 (28,59) 1
  · change directData.mixedMaps[254]!.pairNumbers[2]! = 1935
    rw [mixed_numbers_code254]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,59) 6 6 8 9 254
      masks028 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[254]!.signs[2]! = 1
    rw [mixed_signs_code254]
    decide
  · exact Or.inl rfl

theorem mixed_row_code254_index003 :
    MixedNaturalRow directData (254 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 254 3 3981 (59,28) 1
  · change directData.mixedMaps[254]!.pairNumbers[3]! = 3981
    rw [mixed_numbers_code254]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,28) 8 9 6 6 254
      masks059 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[254]!.signs[3]! = 1
    rw [mixed_signs_code254]
    decide
  · exact Or.inl rfl

theorem mixed_row_code254_index004 :
    MixedNaturalRow directData (254 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 254 4 4179 (62,25) 1
  · change directData.mixedMaps[254]!.pairNumbers[4]! = 4179
    rw [mixed_numbers_code254]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,25) 4 5 10 10 254
      masks062 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[254]!.signs[4]! = 1
    rw [mixed_signs_code254]
    decide
  · exact Or.inl rfl

theorem mixed_row_code254_index005 :
    MixedNaturalRow directData (254 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 254 5 4365 (65,10) 1
  · change directData.mixedMaps[254]!.pairNumbers[5]! = 4365
    rw [mixed_numbers_code254]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,10) 2 3 12 12 254
      masks065 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[254]!.signs[5]! = 1
    rw [mixed_signs_code254]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code254 :
    ∀ i : Fin ((mixedCoordinates directData).gram 254).dimension,
      MixedRowSound directData (254 : Fin 256) i := by
  apply mixed_rows_of_natural directData 254 6 mixed_dimension_code254
  intro j
  fin_cases j
  · exact mixed_row_code254_index000
  · exact mixed_row_code254_index001
  · exact mixed_row_code254_index002
  · exact mixed_row_code254_index003
  · exact mixed_row_code254_index004
  · exact mixed_row_code254_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
