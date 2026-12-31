/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode086/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code086 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode086/Rows000To008.holo_rows_code086
   digest: Exact holo_rows_code086 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code086Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code086_index000 :
    HoloNaturalRow directData (86 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 86 0 564 (sortPair 8 64) 1
  · change directData.holoMaps[86]!.pairNumbers[0]! = 564
    rw [holo_numbers_code086]
    decide
  · exact row_decode_of_list_query directData 564 (sortPair 8 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 64) 4 4 2 1 86
      masks008 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[86]!.signs[0]! = 1
    rw [holo_signs_code086]
    decide
  · exact Or.inl rfl

theorem holo_row_code086_index001 :
    HoloNaturalRow directData (86 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 86 1 998 (sortPair 16 62) 1
  · change directData.holoMaps[86]!.pairNumbers[1]! = 998
    rw [holo_numbers_code086]
    decide
  · exact row_decode_of_list_query directData 998 (sortPair 16 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 62) 2 0 4 5 86
      masks016 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[86]!.signs[1]! = 1
    rw [holo_signs_code086]
    decide
  · exact Or.inl rfl

theorem holo_row_code086_index002 :
    HoloNaturalRow directData (86 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 86 2 1233 (sortPair 21 57) 1
  · change directData.holoMaps[86]!.pairNumbers[2]! = 1233
    rw [holo_numbers_code086]
    decide
  · exact row_decode_of_list_query directData 1233 (sortPair 21 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 57) 6 4 0 1 86
      masks021 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[86]!.signs[2]! = 1
    rw [holo_signs_code086]
    decide
  · exact Or.inl rfl

theorem holo_row_code086_index003 :
    HoloNaturalRow directData (86 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 86 3 1193 (sortPair 20 63) (-1)
  · change directData.holoMaps[86]!.pairNumbers[3]! = 1193
    rw [holo_numbers_code086]
    decide
  · exact row_decode_of_list_query directData 1193 (sortPair 20 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 63) 6 0 0 5 86
      masks020 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[86]!.signs[3]! = (-1)
    rw [holo_signs_code086]
    decide
  · exact Or.inr rfl

theorem holo_row_code086_index004 :
    HoloNaturalRow directData (86 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 86 4 1282 (sortPair 22 61) (-1)
  · change directData.holoMaps[86]!.pairNumbers[4]! = 1282
    rw [holo_numbers_code086]
    decide
  · exact row_decode_of_list_query directData 1282 (sortPair 22 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 61) 2 4 4 1 86
      masks022 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[86]!.signs[4]! = (-1)
    rw [holo_signs_code086]
    decide
  · exact Or.inr rfl

theorem holo_row_code086_index005 :
    HoloNaturalRow directData (86 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 86 5 1536 (sortPair 28 66) 1
  · change directData.holoMaps[86]!.pairNumbers[5]! = 1536
    rw [holo_numbers_code086]
    decide
  · exact row_decode_of_list_query directData 1536 (sortPair 28 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 66) 6 6 0 3 86
      masks028 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[86]!.signs[5]! = 1
    rw [holo_signs_code086]
    decide
  · exact Or.inl rfl

theorem holo_row_code086_index006 :
    HoloNaturalRow directData (86 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 86 6 1780 (sortPair 35 65) 1
  · change directData.holoMaps[86]!.pairNumbers[6]! = 1780
    rw [holo_numbers_code086]
    decide
  · exact row_decode_of_list_query directData 1780 (sortPair 35 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 65) 4 6 2 3 86
      masks035 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[86]!.signs[6]! = 1
    rw [holo_signs_code086]
    decide
  · exact Or.inl rfl

theorem holo_row_code086_index007 :
    HoloNaturalRow directData (86 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 86 7 2010 (sortPair 44 52) (-1)
  · change directData.holoMaps[86]!.pairNumbers[7]! = 2010
    rw [holo_numbers_code086]
    decide
  · exact row_decode_of_list_query directData 2010 (sortPair 44 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 52) 3 0 5 5 86
      masks044 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[86]!.signs[7]! = (-1)
    rw [holo_signs_code086]
    decide
  · exact Or.inr rfl

theorem holo_row_code086_index008 :
    HoloNaturalRow directData (86 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 86 8 1965 (sortPair 42 54) (-1)
  · change directData.holoMaps[86]!.pairNumbers[8]! = 1965
    rw [holo_numbers_code086]
    decide
  · exact row_decode_of_list_query directData 1965 (sortPair 42 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 54) 5 4 3 1 86
      masks042 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[86]!.signs[8]! = (-1)
    rw [holo_signs_code086]
    decide
  · exact Or.inr rfl

theorem holo_rows_code086 :
    ∀ i : Fin ((holoCoordinates directData).gram 86).dimension,
      HoloRowSound directData (86 : Fin 256) i := by
  apply holo_rows_of_natural directData 86 9 holo_dimension_code086
  intro j
  fin_cases j
  · exact holo_row_code086_index000
  · exact holo_row_code086_index001
  · exact holo_row_code086_index002
  · exact holo_row_code086_index003
  · exact holo_row_code086_index004
  · exact holo_row_code086_index005
  · exact holo_row_code086_index006
  · exact holo_row_code086_index007
  · exact holo_row_code086_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
