/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode185/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code185 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode185/Rows000To008.holo_rows_code185
   digest: Exact holo_rows_code185 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code185Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code185_index000 :
    HoloNaturalRow directData (185 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 185 0 187 (sortPair 2 56) 1
  · change directData.holoMaps[185]!.pairNumbers[0]! = 187
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 187 (sortPair 2 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 56) 8 8 1 3 185
      masks002 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[0]! = 1
    rw [holo_signs_code185]
    decide
  · exact Or.inl rfl

theorem holo_row_code185_index001 :
    HoloNaturalRow directData (185 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 185 1 1594 (sortPair 30 49) 1
  · change directData.holoMaps[185]!.pairNumbers[1]! = 1594
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1594 (sortPair 30 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 49) 0 2 9 9 185
      masks030 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[1]! = 1
    rw [holo_signs_code185]
    decide
  · exact Or.inl rfl

theorem holo_row_code185_index002 :
    HoloNaturalRow directData (185 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 185 2 1663 (sortPair 32 47) 1
  · change directData.holoMaps[185]!.pairNumbers[2]! = 1663
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1663 (sortPair 32 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 47) 8 10 1 1 185
      masks032 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[2]! = 1
    rw [holo_signs_code185]
    decide
  · exact Or.inl rfl

theorem holo_row_code185_index003 :
    HoloNaturalRow directData (185 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 185 3 1631 (sortPair 31 50) (-1)
  · change directData.holoMaps[185]!.pairNumbers[3]! = 1631
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1631 (sortPair 31 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 50) 8 2 1 9 185
      masks031 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[3]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index004 :
    HoloNaturalRow directData (185 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 185 4 1698 (sortPair 33 48) (-1)
  · change directData.holoMaps[185]!.pairNumbers[4]! = 1698
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1698 (sortPair 33 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 48) 0 10 9 1 185
      masks033 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[4]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index005 :
    HoloNaturalRow directData (185 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 185 5 1404 (sortPair 25 54) (-1)
  · change directData.holoMaps[185]!.pairNumbers[5]! = 1404
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1404 (sortPair 25 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 54) 10 10 3 1 185
      masks025 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[5]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index006 :
    HoloNaturalRow directData (185 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 185 6 1090 (sortPair 18 55) (-1)
  · change directData.holoMaps[185]!.pairNumbers[6]! = 1090
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1090 (sortPair 18 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 55) 10 8 3 3 185
      masks018 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[6]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index007 :
    HoloNaturalRow directData (185 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 185 7 1899 (sortPair 39 66) (-1)
  · change directData.holoMaps[185]!.pairNumbers[7]! = 1899
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1899 (sortPair 39 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 66) 9 8 0 3 185
      masks039 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[7]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index008 :
    HoloNaturalRow directData (185 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 185 8 2060 (sortPair 46 59) (-1)
  · change directData.holoMaps[185]!.pairNumbers[8]! = 2060
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 2060 (sortPair 46 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 59) 1 2 8 9 185
      masks046 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[8]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_rows_code185 :
    ∀ i : Fin ((holoCoordinates directData).gram 185).dimension,
      HoloRowSound directData (185 : Fin 256) i := by
  apply holo_rows_of_natural directData 185 9 holo_dimension_code185
  intro j
  fin_cases j
  · exact holo_row_code185_index000
  · exact holo_row_code185_index001
  · exact holo_row_code185_index002
  · exact holo_row_code185_index003
  · exact holo_row_code185_index004
  · exact holo_row_code185_index005
  · exact holo_row_code185_index006
  · exact holo_row_code185_index007
  · exact holo_row_code185_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
