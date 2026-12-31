/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode048/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code048 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode048/Rows000To013.holo_rows_code048
   digest: Exact holo_rows_code048 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code048Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code048_index000 :
    HoloNaturalRow directData (48 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 48 0 66 (sortPair 0 66) 1
  · change directData.holoMaps[48]!.pairNumbers[0]! = 66
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 66 (sortPair 0 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 66) 0 0 0 3 48
      masks000 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[0]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index001 :
    HoloNaturalRow directData (48 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 48 1 1602 (sortPair 30 57) 1
  · change directData.holoMaps[48]!.pairNumbers[1]! = 1602
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1602 (sortPair 30 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 57) 0 2 0 1 48
      masks030 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[1]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index002 :
    HoloNaturalRow directData (48 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 48 2 1639 (sortPair 31 58) 1
  · change directData.holoMaps[48]!.pairNumbers[2]! = 1639
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1639 (sortPair 31 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 58) 8 2 8 1 48
      masks031 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[2]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index003 :
    HoloNaturalRow directData (48 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 48 3 1675 (sortPair 32 59) 1
  · change directData.holoMaps[48]!.pairNumbers[3]! = 1675
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1675 (sortPair 32 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 59) 8 10 8 9 48
      masks032 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[3]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index004 :
    HoloNaturalRow directData (48 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 48 4 1710 (sortPair 33 60) 1
  · change directData.holoMaps[48]!.pairNumbers[4]! = 1710
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1710 (sortPair 33 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 60) 0 10 0 9 48
      masks033 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[4]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index005 :
    HoloNaturalRow directData (48 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 48 5 1744 (sortPair 34 61) 1
  · change directData.holoMaps[48]!.pairNumbers[5]! = 1744
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1744 (sortPair 34 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 61) 4 2 4 1 48
      masks034 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[5]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index006 :
    HoloNaturalRow directData (48 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 48 6 1777 (sortPair 35 62) 1
  · change directData.holoMaps[48]!.pairNumbers[6]! = 1777
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1777 (sortPair 35 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 62) 4 6 4 5 48
      masks035 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[6]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index007 :
    HoloNaturalRow directData (48 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 48 7 1809 (sortPair 36 63) 1
  · change directData.holoMaps[48]!.pairNumbers[7]! = 1809
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1809 (sortPair 36 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 63) 0 6 0 5 48
      masks036 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[7]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index008 :
    HoloNaturalRow directData (48 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 48 8 1329 (sortPair 23 64) (-1)
  · change directData.holoMaps[48]!.pairNumbers[8]! = 1329
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1329 (sortPair 23 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 64) 2 2 2 1 48
      masks023 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[8]! = (-1)
    rw [holo_signs_code048]
    decide
  · exact Or.inr rfl

theorem holo_row_code048_index009 :
    HoloNaturalRow directData (48 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 48 9 1001 (sortPair 16 65) (-1)
  · change directData.holoMaps[48]!.pairNumbers[9]! = 1001
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1001 (sortPair 16 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 65) 2 0 2 3 48
      masks016 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[9]! = (-1)
    rw [holo_signs_code048]
    decide
  · exact Or.inr rfl

theorem holo_row_code048_index010 :
    HoloNaturalRow directData (48 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 48 10 2048 (sortPair 46 47) (-1)
  · change directData.holoMaps[48]!.pairNumbers[10]! = 2048
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 2048 (sortPair 46 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 47) 1 2 1 1 48
      masks046 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[10]! = (-1)
    rw [holo_signs_code048]
    decide
  · exact Or.inr rfl

theorem holo_row_code048_index011 :
    HoloNaturalRow directData (48 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 48 11 1832 (sortPair 37 56) (-1)
  · change directData.holoMaps[48]!.pairNumbers[11]! = 1832
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 1832 (sortPair 37 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 56) 1 0 1 3 48
      masks037 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[11]! = (-1)
    rw [holo_signs_code048]
    decide
  · exact Or.inr rfl

theorem holo_row_code048_index012 :
    HoloNaturalRow directData (48 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 48 12 2013 (sortPair 44 55) 1
  · change directData.holoMaps[48]!.pairNumbers[12]! = 2013
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 2013 (sortPair 44 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 55) 3 0 3 3 48
      masks044 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[12]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_row_code048_index013 :
    HoloNaturalRow directData (48 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 48 13 2034 (sortPair 45 54) 1
  · change directData.holoMaps[48]!.pairNumbers[13]! = 2034
    rw [holo_numbers_code048]
    decide
  · exact row_decode_of_list_query directData 2034 (sortPair 45 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 54) 3 2 3 1 48
      masks045 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[48]!.signs[13]! = 1
    rw [holo_signs_code048]
    decide
  · exact Or.inl rfl

theorem holo_rows_code048 :
    ∀ i : Fin ((holoCoordinates directData).gram 48).dimension,
      HoloRowSound directData (48 : Fin 256) i := by
  apply holo_rows_of_natural directData 48 14 holo_dimension_code048
  intro j
  fin_cases j
  · exact holo_row_code048_index000
  · exact holo_row_code048_index001
  · exact holo_row_code048_index002
  · exact holo_row_code048_index003
  · exact holo_row_code048_index004
  · exact holo_row_code048_index005
  · exact holo_row_code048_index006
  · exact holo_row_code048_index007
  · exact holo_row_code048_index008
  · exact holo_row_code048_index009
  · exact holo_row_code048_index010
  · exact holo_row_code048_index011
  · exact holo_row_code048_index012
  · exact holo_row_code048_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
