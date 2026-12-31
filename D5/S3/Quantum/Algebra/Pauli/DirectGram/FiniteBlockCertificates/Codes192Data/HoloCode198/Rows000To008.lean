/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode198/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code198 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode198/Rows000To008.holo_rows_code198
   digest: Exact holo_rows_code198 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code198Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code198_index000 :
    HoloNaturalRow directData (198 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 198 0 216 (sortPair 3 21) 1
  · change directData.holoMaps[198]!.pairNumbers[0]! = 216
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 216 (sortPair 3 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 21) 0 8 6 4 198
      masks003 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[0]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_row_code198_index001 :
    HoloNaturalRow directData (198 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 198 1 519 (sortPair 8 19) 1
  · change directData.holoMaps[198]!.pairNumbers[1]! = 519
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 519 (sortPair 8 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 19) 4 4 2 8 198
      masks008 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[1]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_row_code198_index002 :
    HoloNaturalRow directData (198 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 198 2 687 (sortPair 11 16) 1
  · change directData.holoMaps[198]!.pairNumbers[2]! = 687
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 687 (sortPair 11 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 16) 4 12 2 0 198
      masks011 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[2]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_row_code198_index003 :
    HoloNaturalRow directData (198 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 198 3 632 (sortPair 10 17) (-1)
  · change directData.holoMaps[198]!.pairNumbers[3]! = 632
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 632 (sortPair 10 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 17) 12 12 10 0 198
      masks010 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[3]! = (-1)
    rw [holo_signs_code198]
    decide
  · exact Or.inr rfl

theorem holo_row_code198_index004 :
    HoloNaturalRow directData (198 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 198 4 576 (sortPair 9 18) (-1)
  · change directData.holoMaps[198]!.pairNumbers[4]! = 576
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 576 (sortPair 9 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 18) 12 4 10 8 198
      masks009 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[4]! = (-1)
    rw [holo_signs_code198]
    decide
  · exact Or.inr rfl

theorem holo_row_code198_index005 :
    HoloNaturalRow directData (198 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 198 5 463 (sortPair 7 22) (-1)
  · change directData.holoMaps[198]!.pairNumbers[5]! = 463
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 463 (sortPair 7 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 22) 4 8 2 4 198
      masks007 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[5]! = (-1)
    rw [holo_signs_code198]
    decide
  · exact Or.inr rfl

theorem holo_row_code198_index006 :
    HoloNaturalRow directData (198 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 198 6 905 (sortPair 15 20) (-1)
  · change directData.holoMaps[198]!.pairNumbers[6]! = 905
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 905 (sortPair 15 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 20) 0 12 6 0 198
      masks015 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[6]! = (-1)
    rw [holo_signs_code198]
    decide
  · exact Or.inr rfl

theorem holo_row_code198_index007 :
    HoloNaturalRow directData (198 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 198 7 1426 (sortPair 26 35) 1
  · change directData.holoMaps[198]!.pairNumbers[7]! = 1426
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 1426 (sortPair 26 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 35) 2 10 4 6 198
      masks026 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[7]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_row_code198_index008 :
    HoloNaturalRow directData (198 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 198 8 1503 (sortPair 28 33) 1
  · change directData.holoMaps[198]!.pairNumbers[8]! = 1503
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 1503 (sortPair 28 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 33) 6 6 0 10 198
      masks028 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[8]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_rows_code198 :
    ∀ i : Fin ((holoCoordinates directData).gram 198).dimension,
      HoloRowSound directData (198 : Fin 256) i := by
  apply holo_rows_of_natural directData 198 9 holo_dimension_code198
  intro j
  fin_cases j
  · exact holo_row_code198_index000
  · exact holo_row_code198_index001
  · exact holo_row_code198_index002
  · exact holo_row_code198_index003
  · exact holo_row_code198_index004
  · exact holo_row_code198_index005
  · exact holo_row_code198_index006
  · exact holo_row_code198_index007
  · exact holo_row_code198_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
