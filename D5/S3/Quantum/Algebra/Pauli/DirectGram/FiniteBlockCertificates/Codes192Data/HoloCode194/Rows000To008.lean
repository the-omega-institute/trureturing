/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode194/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code194 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode194/Rows000To008.holo_rows_code194
   digest: Exact holo_rows_code194 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code194Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code194_index000 :
    HoloNaturalRow directData (194 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 194 0 217 (sortPair 3 22) 1
  · change directData.holoMaps[194]!.pairNumbers[0]! = 217
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 217 (sortPair 3 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 22) 0 8 2 4 194
      masks003 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[0]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_row_code194_index001 :
    HoloNaturalRow directData (194 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 194 1 745 (sortPair 12 19) 1
  · change directData.holoMaps[194]!.pairNumbers[1]! = 745
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 745 (sortPair 12 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 19) 0 4 2 8 194
      masks012 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[1]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_row_code194_index002 :
    HoloNaturalRow directData (194 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 194 2 901 (sortPair 15 16) 1
  · change directData.holoMaps[194]!.pairNumbers[2]! = 901
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 901 (sortPair 15 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 16) 0 12 2 0 194
      masks015 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[2]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_row_code194_index003 :
    HoloNaturalRow directData (194 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 194 3 850 (sortPair 14 17) (-1)
  · change directData.holoMaps[194]!.pairNumbers[3]! = 850
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 850 (sortPair 14 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 17) 8 12 10 0 194
      masks014 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[3]! = (-1)
    rw [holo_signs_code194]
    decide
  · exact Or.inr rfl

theorem holo_row_code194_index004 :
    HoloNaturalRow directData (194 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 194 4 798 (sortPair 13 18) (-1)
  · change directData.holoMaps[194]!.pairNumbers[4]! = 798
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 798 (sortPair 13 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 18) 8 4 10 8 194
      masks013 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[4]! = (-1)
    rw [holo_signs_code194]
    decide
  · exact Or.inr rfl

theorem holo_row_code194_index005 :
    HoloNaturalRow directData (194 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 194 5 691 (sortPair 11 20) (-1)
  · change directData.holoMaps[194]!.pairNumbers[5]! = 691
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 691 (sortPair 11 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 20) 4 12 6 0 194
      masks011 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[5]! = (-1)
    rw [holo_signs_code194]
    decide
  · exact Or.inr rfl

theorem holo_row_code194_index006 :
    HoloNaturalRow directData (194 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 194 6 462 (sortPair 7 21) (-1)
  · change directData.holoMaps[194]!.pairNumbers[6]! = 462
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 462 (sortPair 7 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 21) 4 8 6 4 194
      masks007 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[6]! = (-1)
    rw [holo_signs_code194]
    decide
  · exact Or.inr rfl

theorem holo_row_code194_index007 :
    HoloNaturalRow directData (194 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 194 7 1427 (sortPair 26 36) 1
  · change directData.holoMaps[194]!.pairNumbers[7]! = 1427
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 1427 (sortPair 26 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 36) 2 10 0 6 194
      masks026 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[7]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_row_code194_index008 :
    HoloNaturalRow directData (194 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 194 8 1541 (sortPair 29 33) 1
  · change directData.holoMaps[194]!.pairNumbers[8]! = 1541
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 1541 (sortPair 29 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 33) 2 6 0 10 194
      masks029 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[8]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_rows_code194 :
    ∀ i : Fin ((holoCoordinates directData).gram 194).dimension,
      HoloRowSound directData (194 : Fin 256) i := by
  apply holo_rows_of_natural directData 194 9 holo_dimension_code194
  intro j
  fin_cases j
  · exact holo_row_code194_index000
  · exact holo_row_code194_index001
  · exact holo_row_code194_index002
  · exact holo_row_code194_index003
  · exact holo_row_code194_index004
  · exact holo_row_code194_index005
  · exact holo_row_code194_index006
  · exact holo_row_code194_index007
  · exact holo_row_code194_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
