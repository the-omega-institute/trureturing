/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode228/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code228 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode228/Rows000To008.holo_rows_code228
   digest: Exact holo_rows_code228 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code228Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code228_index000 :
    HoloNaturalRow directData (228 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 228 0 230 (sortPair 3 35) 1
  · change directData.holoMaps[228]!.pairNumbers[0]! = 230
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 230 (sortPair 3 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 35) 0 8 4 6 228
      masks003 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[0]! = 1
    rw [holo_signs_code228]
    decide
  · exact Or.inl rfl

theorem holo_row_code228_index001 :
    HoloNaturalRow directData (228 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 228 1 533 (sortPair 8 33) 1
  · change directData.holoMaps[228]!.pairNumbers[1]! = 533
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 533 (sortPair 8 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 33) 4 4 0 10 228
      masks008 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[1]! = 1
    rw [holo_signs_code228]
    decide
  · exact Or.inl rfl

theorem holo_row_code228_index002 :
    HoloNaturalRow directData (228 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 228 2 701 (sortPair 11 30) 1
  · change directData.holoMaps[228]!.pairNumbers[2]! = 701
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 701 (sortPair 11 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 30) 4 12 0 2 228
      masks011 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[2]! = 1
    rw [holo_signs_code228]
    decide
  · exact Or.inl rfl

theorem holo_row_code228_index003 :
    HoloNaturalRow directData (228 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 228 3 646 (sortPair 10 31) (-1)
  · change directData.holoMaps[228]!.pairNumbers[3]! = 646
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 646 (sortPair 10 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 31) 12 12 8 2 228
      masks010 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[3]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index004 :
    HoloNaturalRow directData (228 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 228 4 590 (sortPair 9 32) (-1)
  · change directData.holoMaps[228]!.pairNumbers[4]! = 590
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 590 (sortPair 9 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 32) 12 4 8 10 228
      masks009 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[4]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index005 :
    HoloNaturalRow directData (228 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 228 5 477 (sortPair 7 36) (-1)
  · change directData.holoMaps[228]!.pairNumbers[5]! = 477
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 477 (sortPair 7 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 36) 4 8 0 6 228
      masks007 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[5]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index006 :
    HoloNaturalRow directData (228 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 228 6 919 (sortPair 15 34) (-1)
  · change directData.holoMaps[228]!.pairNumbers[6]! = 919
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 919 (sortPair 15 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 34) 0 12 4 2 228
      masks015 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[6]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index007 :
    HoloNaturalRow directData (228 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 228 7 1202 (sortPair 21 26) (-1)
  · change directData.holoMaps[228]!.pairNumbers[7]! = 1202
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 1202 (sortPair 21 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 26) 6 4 2 10 228
      masks021 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[7]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index008 :
    HoloNaturalRow directData (228 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 228 8 1111 (sortPair 19 28) (-1)
  · change directData.holoMaps[228]!.pairNumbers[8]! = 1111
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 1111 (sortPair 19 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 28) 2 8 6 6 228
      masks019 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[8]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_rows_code228 :
    ∀ i : Fin ((holoCoordinates directData).gram 228).dimension,
      HoloRowSound directData (228 : Fin 256) i := by
  apply holo_rows_of_natural directData 228 9 holo_dimension_code228
  intro j
  fin_cases j
  · exact holo_row_code228_index000
  · exact holo_row_code228_index001
  · exact holo_row_code228_index002
  · exact holo_row_code228_index003
  · exact holo_row_code228_index004
  · exact holo_row_code228_index005
  · exact holo_row_code228_index006
  · exact holo_row_code228_index007
  · exact holo_row_code228_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
