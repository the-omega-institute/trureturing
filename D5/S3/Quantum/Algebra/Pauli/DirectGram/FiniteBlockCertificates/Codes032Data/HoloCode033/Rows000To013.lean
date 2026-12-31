/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode033/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code033 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode033/Rows000To013.holo_rows_code033
   digest: Exact holo_rows_code033 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code033Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code033_index000 :
    HoloNaturalRow directData (33 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 33 0 46 (sortPair 0 46) 1
  · change directData.holoMaps[33]!.pairNumbers[0]! = 46
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 46 (sortPair 0 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 46) 0 0 1 2 33
      masks000 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[0]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index001 :
    HoloNaturalRow directData (33 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 33 1 1582 (sortPair 30 37) 1
  · change directData.holoMaps[33]!.pairNumbers[1]! = 1582
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1582 (sortPair 30 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 37) 0 2 1 0 33
      masks030 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[1]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index002 :
    HoloNaturalRow directData (33 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 33 2 1619 (sortPair 31 38) 1
  · change directData.holoMaps[33]!.pairNumbers[2]! = 1619
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1619 (sortPair 31 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 38) 8 2 9 0 33
      masks031 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[2]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index003 :
    HoloNaturalRow directData (33 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 33 3 1655 (sortPair 32 39) 1
  · change directData.holoMaps[33]!.pairNumbers[3]! = 1655
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1655 (sortPair 32 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 39) 8 10 9 8 33
      masks032 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[3]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index004 :
    HoloNaturalRow directData (33 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 33 4 1690 (sortPair 33 40) 1
  · change directData.holoMaps[33]!.pairNumbers[4]! = 1690
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1690 (sortPair 33 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 40) 0 10 1 8 33
      masks033 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[4]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index005 :
    HoloNaturalRow directData (33 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 33 5 1724 (sortPair 34 41) 1
  · change directData.holoMaps[33]!.pairNumbers[5]! = 1724
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1724 (sortPair 34 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 41) 4 2 5 0 33
      masks034 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[5]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index006 :
    HoloNaturalRow directData (33 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 33 6 1757 (sortPair 35 42) 1
  · change directData.holoMaps[33]!.pairNumbers[6]! = 1757
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1757 (sortPair 35 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 42) 4 6 5 4 33
      masks035 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[6]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index007 :
    HoloNaturalRow directData (33 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 33 7 1789 (sortPair 36 43) 1
  · change directData.holoMaps[33]!.pairNumbers[7]! = 1789
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1789 (sortPair 36 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 43) 0 6 1 4 33
      masks036 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[7]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index008 :
    HoloNaturalRow directData (33 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 33 8 1309 (sortPair 23 44) (-1)
  · change directData.holoMaps[33]!.pairNumbers[8]! = 1309
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1309 (sortPair 23 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 44) 2 2 3 0 33
      masks023 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[8]! = (-1)
    rw [holo_signs_code033]
    decide
  · exact Or.inr rfl

theorem holo_row_code033_index009 :
    HoloNaturalRow directData (33 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 33 9 981 (sortPair 16 45) (-1)
  · change directData.holoMaps[33]!.pairNumbers[9]! = 981
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 981 (sortPair 16 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 45) 2 0 3 2 33
      masks016 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[9]! = (-1)
    rw [holo_signs_code033]
    decide
  · exact Or.inr rfl

theorem holo_row_code033_index010 :
    HoloNaturalRow directData (33 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 33 10 2087 (sortPair 47 66) 1
  · change directData.holoMaps[33]!.pairNumbers[10]! = 2087
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 2087 (sortPair 47 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 66) 1 1 0 3 33
      masks047 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[10]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index011 :
    HoloNaturalRow directData (33 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 33 11 2213 (sortPair 56 57) 1
  · change directData.holoMaps[33]!.pairNumbers[11]! = 2213
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 2213 (sortPair 56 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 57) 1 3 0 1 33
      masks056 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[11]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index012 :
    HoloNaturalRow directData (33 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 33 12 2209 (sortPair 55 64) (-1)
  · change directData.holoMaps[33]!.pairNumbers[12]! = 2209
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 2209 (sortPair 55 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 64) 3 3 2 1 33
      masks055 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[12]! = (-1)
    rw [holo_signs_code033]
    decide
  · exact Or.inr rfl

theorem holo_row_code033_index013 :
    HoloNaturalRow directData (33 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 33 13 2198 (sortPair 54 65) (-1)
  · change directData.holoMaps[33]!.pairNumbers[13]! = 2198
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 2198 (sortPair 54 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 65) 3 1 2 3 33
      masks054 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[13]! = (-1)
    rw [holo_signs_code033]
    decide
  · exact Or.inr rfl

theorem holo_rows_code033 :
    ∀ i : Fin ((holoCoordinates directData).gram 33).dimension,
      HoloRowSound directData (33 : Fin 256) i := by
  apply holo_rows_of_natural directData 33 14 holo_dimension_code033
  intro j
  fin_cases j
  · exact holo_row_code033_index000
  · exact holo_row_code033_index001
  · exact holo_row_code033_index002
  · exact holo_row_code033_index003
  · exact holo_row_code033_index004
  · exact holo_row_code033_index005
  · exact holo_row_code033_index006
  · exact holo_row_code033_index007
  · exact holo_row_code033_index008
  · exact holo_row_code033_index009
  · exact holo_row_code033_index010
  · exact holo_row_code033_index011
  · exact holo_row_code033_index012
  · exact holo_row_code033_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
