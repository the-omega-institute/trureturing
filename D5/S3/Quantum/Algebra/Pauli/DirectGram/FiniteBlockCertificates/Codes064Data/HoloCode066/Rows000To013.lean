/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode066/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code066 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode066/Rows000To013.holo_rows_code066
   digest: Exact holo_rows_code066 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code066Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code066_index000 :
    HoloNaturalRow directData (66 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 66 0 22 (sortPair 0 22) 1
  · change directData.holoMaps[66]!.pairNumbers[0]! = 22
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 22 (sortPair 0 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 22) 0 0 2 4 66
      masks000 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[0]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index001 :
    HoloNaturalRow directData (66 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 66 1 742 (sortPair 12 16) 1
  · change directData.holoMaps[66]!.pairNumbers[1]! = 742
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 742 (sortPair 12 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 16) 0 4 2 0 66
      masks012 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[1]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index002 :
    HoloNaturalRow directData (66 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 66 2 797 (sortPair 13 17) 1
  · change directData.holoMaps[66]!.pairNumbers[2]! = 797
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 797 (sortPair 13 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 17) 8 4 10 0 66
      masks013 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[2]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index003 :
    HoloNaturalRow directData (66 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 66 3 851 (sortPair 14 18) 1
  · change directData.holoMaps[66]!.pairNumbers[3]! = 851
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 851 (sortPair 14 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 18) 8 12 10 8 66
      masks014 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[3]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index004 :
    HoloNaturalRow directData (66 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 66 4 904 (sortPair 15 19) 1
  · change directData.holoMaps[66]!.pairNumbers[4]! = 904
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 904 (sortPair 15 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 19) 0 12 2 8 66
      masks015 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[4]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index005 :
    HoloNaturalRow directData (66 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 66 5 1979 (sortPair 43 44) 1
  · change directData.holoMaps[66]!.pairNumbers[5]! = 1979
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1979 (sortPair 43 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 44) 1 4 3 0 66
      masks043 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[5]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index006 :
    HoloNaturalRow directData (66 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 66 6 2174 (sortPair 53 54) 1
  · change directData.holoMaps[66]!.pairNumbers[6]! = 2174
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 2174 (sortPair 53 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 54) 1 5 3 1 66
      masks053 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[6]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index007 :
    HoloNaturalRow directData (66 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 66 7 2269 (sortPair 63 64) 1
  · change directData.holoMaps[66]!.pairNumbers[7]! = 2269
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 2269 (sortPair 63 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 63 64) 0 5 2 1 66
      masks063 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[7]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index008 :
    HoloNaturalRow directData (66 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 66 8 520 (sortPair 8 20) (-1)
  · change directData.holoMaps[66]!.pairNumbers[8]! = 520
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 520 (sortPair 8 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 20) 4 4 6 0 66
      masks008 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[8]! = (-1)
    rw [holo_signs_code066]
    decide
  · exact Or.inr rfl

theorem holo_row_code066_index009 :
    HoloNaturalRow directData (66 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 66 9 279 (sortPair 4 21) (-1)
  · change directData.holoMaps[66]!.pairNumbers[9]! = 279
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 279 (sortPair 4 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 21) 4 0 6 4 66
      masks004 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[9]! = (-1)
    rw [holo_signs_code066]
    decide
  · exact Or.inr rfl

theorem holo_row_code066_index010 :
    HoloNaturalRow directData (66 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 66 10 1301 (sortPair 23 36) 1
  · change directData.holoMaps[66]!.pairNumbers[10]! = 1301
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1301 (sortPair 23 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 36) 2 2 0 6 66
      masks023 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[10]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index011 :
    HoloNaturalRow directData (66 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 66 11 1538 (sortPair 29 30) 1
  · change directData.holoMaps[66]!.pairNumbers[11]! = 1538
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1538 (sortPair 29 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 30) 2 6 0 2 66
      masks029 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[11]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index012 :
    HoloNaturalRow directData (66 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 66 12 1504 (sortPair 28 34) (-1)
  · change directData.holoMaps[66]!.pairNumbers[12]! = 1504
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1504 (sortPair 28 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 34) 6 6 4 2 66
      masks028 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[12]! = (-1)
    rw [holo_signs_code066]
    decide
  · exact Or.inr rfl

theorem holo_row_code066_index013 :
    HoloNaturalRow directData (66 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 66 13 1466 (sortPair 27 35) (-1)
  · change directData.holoMaps[66]!.pairNumbers[13]! = 1466
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1466 (sortPair 27 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 35) 6 2 4 6 66
      masks027 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[13]! = (-1)
    rw [holo_signs_code066]
    decide
  · exact Or.inr rfl

theorem holo_rows_code066 :
    ∀ i : Fin ((holoCoordinates directData).gram 66).dimension,
      HoloRowSound directData (66 : Fin 256) i := by
  apply holo_rows_of_natural directData 66 14 holo_dimension_code066
  intro j
  fin_cases j
  · exact holo_row_code066_index000
  · exact holo_row_code066_index001
  · exact holo_row_code066_index002
  · exact holo_row_code066_index003
  · exact holo_row_code066_index004
  · exact holo_row_code066_index005
  · exact holo_row_code066_index006
  · exact holo_row_code066_index007
  · exact holo_row_code066_index008
  · exact holo_row_code066_index009
  · exact holo_row_code066_index010
  · exact holo_row_code066_index011
  · exact holo_row_code066_index012
  · exact holo_row_code066_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
