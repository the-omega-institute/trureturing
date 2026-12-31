/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode050/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code050 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode050/Rows000To013.holo_rows_code050
   digest: Exact holo_rows_code050 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code050Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code050_index000 :
    HoloNaturalRow directData (50 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 50 0 65 (sortPair 0 65) 1
  · change directData.holoMaps[50]!.pairNumbers[0]! = 65
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 65 (sortPair 0 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 65) 0 0 2 3 50
      masks000 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[0]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index001 :
    HoloNaturalRow directData (50 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 50 1 1322 (sortPair 23 57) 1
  · change directData.holoMaps[50]!.pairNumbers[1]! = 1322
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1322 (sortPair 23 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 57) 2 2 0 1 50
      masks023 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[1]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index002 :
    HoloNaturalRow directData (50 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 50 2 1366 (sortPair 24 58) 1
  · change directData.holoMaps[50]!.pairNumbers[2]! = 1366
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1366 (sortPair 24 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 58) 10 2 8 1 50
      masks024 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[2]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index003 :
    HoloNaturalRow directData (50 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 50 3 1409 (sortPair 25 59) 1
  · change directData.holoMaps[50]!.pairNumbers[3]! = 1409
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1409 (sortPair 25 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 59) 10 10 8 9 50
      masks025 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[3]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index004 :
    HoloNaturalRow directData (50 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 50 4 1451 (sortPair 26 60) 1
  · change directData.holoMaps[50]!.pairNumbers[4]! = 1451
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1451 (sortPair 26 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 60) 2 10 0 9 50
      masks026 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[4]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index005 :
    HoloNaturalRow directData (50 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 50 5 1492 (sortPair 27 61) 1
  · change directData.holoMaps[50]!.pairNumbers[5]! = 1492
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1492 (sortPair 27 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 61) 6 2 4 1 50
      masks027 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[5]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index006 :
    HoloNaturalRow directData (50 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 50 6 1532 (sortPair 28 62) 1
  · change directData.holoMaps[50]!.pairNumbers[6]! = 1532
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1532 (sortPair 28 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 62) 6 6 4 5 50
      masks028 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[6]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index007 :
    HoloNaturalRow directData (50 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 50 7 1571 (sortPair 29 63) 1
  · change directData.holoMaps[50]!.pairNumbers[7]! = 1571
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1571 (sortPair 29 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 63) 2 6 0 5 50
      masks029 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[7]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index008 :
    HoloNaturalRow directData (50 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 50 8 1002 (sortPair 16 66) (-1)
  · change directData.holoMaps[50]!.pairNumbers[8]! = 1002
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1002 (sortPair 16 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 66) 2 0 0 3 50
      masks016 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[8]! = (-1)
    rw [holo_signs_code050]
    decide
  · exact Or.inr rfl

theorem holo_row_code050_index009 :
    HoloNaturalRow directData (50 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 50 9 1609 (sortPair 30 64) (-1)
  · change directData.holoMaps[50]!.pairNumbers[9]! = 1609
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1609 (sortPair 30 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 64) 0 2 2 1 50
      masks030 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[9]! = (-1)
    rw [holo_signs_code050]
    decide
  · exact Or.inr rfl

theorem holo_row_code050_index010 :
    HoloNaturalRow directData (50 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 50 10 2027 (sortPair 45 47) (-1)
  · change directData.holoMaps[50]!.pairNumbers[10]! = 2027
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 2027 (sortPair 45 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 47) 3 2 1 1 50
      masks045 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[10]! = (-1)
    rw [holo_signs_code050]
    decide
  · exact Or.inr rfl

theorem holo_row_code050_index011 :
    HoloNaturalRow directData (50 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 50 11 1831 (sortPair 37 55) (-1)
  · change directData.holoMaps[50]!.pairNumbers[11]! = 1831
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1831 (sortPair 37 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 55) 1 0 3 3 50
      masks037 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[11]! = (-1)
    rw [holo_signs_code050]
    decide
  · exact Or.inr rfl

theorem holo_row_code050_index012 :
    HoloNaturalRow directData (50 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 50 12 2055 (sortPair 46 54) 1
  · change directData.holoMaps[50]!.pairNumbers[12]! = 2055
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 2055 (sortPair 46 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 54) 1 2 3 1 50
      masks046 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[12]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index013 :
    HoloNaturalRow directData (50 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 50 13 2014 (sortPair 44 56) 1
  · change directData.holoMaps[50]!.pairNumbers[13]! = 2014
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 2014 (sortPair 44 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 56) 3 0 1 3 50
      masks044 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[13]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_rows_code050 :
    ∀ i : Fin ((holoCoordinates directData).gram 50).dimension,
      HoloRowSound directData (50 : Fin 256) i := by
  apply holo_rows_of_natural directData 50 14 holo_dimension_code050
  intro j
  fin_cases j
  · exact holo_row_code050_index000
  · exact holo_row_code050_index001
  · exact holo_row_code050_index002
  · exact holo_row_code050_index003
  · exact holo_row_code050_index004
  · exact holo_row_code050_index005
  · exact holo_row_code050_index006
  · exact holo_row_code050_index007
  · exact holo_row_code050_index008
  · exact holo_row_code050_index009
  · exact holo_row_code050_index010
  · exact holo_row_code050_index011
  · exact holo_row_code050_index012
  · exact holo_row_code050_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
