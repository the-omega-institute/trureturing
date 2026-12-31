/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode202/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code202 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode202/Rows000To008.holo_rows_code202
   digest: Exact holo_rows_code202 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code202Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code202_index000 :
    HoloNaturalRow directData (202 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 202 0 153 (sortPair 2 22) 1
  · change directData.holoMaps[202]!.pairNumbers[0]! = 153
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 153 (sortPair 2 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 22) 8 8 2 4 202
      masks002 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[0]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_row_code202_index001 :
    HoloNaturalRow directData (202 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 202 1 744 (sortPair 12 18) 1
  · change directData.holoMaps[202]!.pairNumbers[1]! = 744
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 744 (sortPair 12 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 18) 0 4 10 8 202
      masks012 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[1]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_row_code202_index002 :
    HoloNaturalRow directData (202 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 202 2 849 (sortPair 14 16) 1
  · change directData.holoMaps[202]!.pairNumbers[2]! = 849
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 849 (sortPair 14 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 16) 8 12 2 0 202
      masks014 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[2]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_row_code202_index003 :
    HoloNaturalRow directData (202 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 202 3 799 (sortPair 13 19) (-1)
  · change directData.holoMaps[202]!.pairNumbers[3]! = 799
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 799 (sortPair 13 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 19) 8 4 2 8 202
      masks013 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[3]! = (-1)
    rw [holo_signs_code202]
    decide
  · exact Or.inr rfl

theorem holo_row_code202_index004 :
    HoloNaturalRow directData (202 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 202 4 902 (sortPair 15 17) (-1)
  · change directData.holoMaps[202]!.pairNumbers[4]! = 902
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 902 (sortPair 15 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 17) 0 12 10 0 202
      masks015 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[4]! = (-1)
    rw [holo_signs_code202]
    decide
  · exact Or.inr rfl

theorem holo_row_code202_index005 :
    HoloNaturalRow directData (202 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 202 5 635 (sortPair 10 20) (-1)
  · change directData.holoMaps[202]!.pairNumbers[5]! = 635
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 635 (sortPair 10 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 20) 12 12 6 0 202
      masks010 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[5]! = (-1)
    rw [holo_signs_code202]
    decide
  · exact Or.inr rfl

theorem holo_row_code202_index006 :
    HoloNaturalRow directData (202 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 202 6 402 (sortPair 6 21) (-1)
  · change directData.holoMaps[202]!.pairNumbers[6]! = 402
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 402 (sortPair 6 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 21) 12 8 6 4 202
      masks006 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[6]! = (-1)
    rw [holo_signs_code202]
    decide
  · exact Or.inr rfl

theorem holo_row_code202_index007 :
    HoloNaturalRow directData (202 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 202 7 1386 (sortPair 25 36) 1
  · change directData.holoMaps[202]!.pairNumbers[7]! = 1386
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 1386 (sortPair 25 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 36) 10 10 0 6 202
      masks025 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[7]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_row_code202_index008 :
    HoloNaturalRow directData (202 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 202 8 1540 (sortPair 29 32) 1
  · change directData.holoMaps[202]!.pairNumbers[8]! = 1540
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 1540 (sortPair 29 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 32) 2 6 8 10 202
      masks029 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[8]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_rows_code202 :
    ∀ i : Fin ((holoCoordinates directData).gram 202).dimension,
      HoloRowSound directData (202 : Fin 256) i := by
  apply holo_rows_of_natural directData 202 9 holo_dimension_code202
  intro j
  fin_cases j
  · exact holo_row_code202_index000
  · exact holo_row_code202_index001
  · exact holo_row_code202_index002
  · exact holo_row_code202_index003
  · exact holo_row_code202_index004
  · exact holo_row_code202_index005
  · exact holo_row_code202_index006
  · exact holo_row_code202_index007
  · exact holo_row_code202_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
