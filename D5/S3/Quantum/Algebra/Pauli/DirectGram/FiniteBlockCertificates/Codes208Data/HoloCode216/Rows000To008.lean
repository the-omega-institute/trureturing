/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode216/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code216 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode216/Rows000To008.holo_rows_code216
   digest: Exact holo_rows_code216 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code216Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code216_index000 :
    HoloNaturalRow directData (216 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 216 0 194 (sortPair 2 63) 1
  · change directData.holoMaps[216]!.pairNumbers[0]! = 194
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 194 (sortPair 2 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 63) 8 8 0 5 216
      masks002 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[0]! = 1
    rw [holo_signs_code216]
    decide
  · exact Or.inl rfl

theorem holo_row_code216_index001 :
    HoloNaturalRow directData (216 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 216 1 785 (sortPair 12 59) 1
  · change directData.holoMaps[216]!.pairNumbers[1]! = 785
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 785 (sortPair 12 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 59) 0 4 8 9 216
      masks012 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[1]! = 1
    rw [holo_signs_code216]
    decide
  · exact Or.inl rfl

theorem holo_row_code216_index002 :
    HoloNaturalRow directData (216 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 216 2 890 (sortPair 14 57) 1
  · change directData.holoMaps[216]!.pairNumbers[2]! = 890
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 890 (sortPair 14 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 57) 8 12 0 1 216
      masks014 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[2]! = 1
    rw [holo_signs_code216]
    decide
  · exact Or.inl rfl

theorem holo_row_code216_index003 :
    HoloNaturalRow directData (216 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 216 3 840 (sortPair 13 60) (-1)
  · change directData.holoMaps[216]!.pairNumbers[3]! = 840
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 840 (sortPair 13 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 60) 8 4 0 9 216
      masks013 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[3]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index004 :
    HoloNaturalRow directData (216 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 216 4 943 (sortPair 15 58) (-1)
  · change directData.holoMaps[216]!.pairNumbers[4]! = 943
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 943 (sortPair 15 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 58) 0 12 8 1 216
      masks015 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[4]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index005 :
    HoloNaturalRow directData (216 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 216 5 676 (sortPair 10 61) (-1)
  · change directData.holoMaps[216]!.pairNumbers[5]! = 676
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 676 (sortPair 10 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 61) 12 12 4 1 216
      masks010 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[5]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index006 :
    HoloNaturalRow directData (216 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 216 6 443 (sortPair 6 62) (-1)
  · change directData.holoMaps[216]!.pairNumbers[6]! = 443
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 443 (sortPair 6 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 62) 12 8 4 5 216
      masks006 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[6]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index007 :
    HoloNaturalRow directData (216 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 216 7 1984 (sortPair 43 49) (-1)
  · change directData.holoMaps[216]!.pairNumbers[7]! = 1984
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 1984 (sortPair 43 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 49) 1 4 9 9 216
      masks043 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[7]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index008 :
    HoloNaturalRow directData (216 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 216 8 1886 (sortPair 39 53) (-1)
  · change directData.holoMaps[216]!.pairNumbers[8]! = 1886
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 1886 (sortPair 39 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 53) 9 8 1 5 216
      masks039 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[8]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_rows_code216 :
    ∀ i : Fin ((holoCoordinates directData).gram 216).dimension,
      HoloRowSound directData (216 : Fin 256) i := by
  apply holo_rows_of_natural directData 216 9 holo_dimension_code216
  intro j
  fin_cases j
  · exact holo_row_code216_index000
  · exact holo_row_code216_index001
  · exact holo_row_code216_index002
  · exact holo_row_code216_index003
  · exact holo_row_code216_index004
  · exact holo_row_code216_index005
  · exact holo_row_code216_index006
  · exact holo_row_code216_index007
  · exact holo_row_code216_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
