/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode242/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code242 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode242/Rows000To002.holo_rows_code242
   digest: Exact holo_rows_code242 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code242Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code242_index000 :
    HoloNaturalRow directData (242 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 242 0 950 (sortPair 15 65) 1
  · change directData.holoMaps[242]!.pairNumbers[0]! = 950
    rw [holo_numbers_code242]
    decide
  · exact row_decode_of_list_query directData 950 (sortPair 15 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 65) 0 12 2 3 242
      masks015 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[242]!.signs[0]! = 1
    rw [holo_signs_code242]
    decide
  · exact Or.inl rfl

theorem holo_row_code242_index001 :
    HoloNaturalRow directData (242 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 242 1 1454 (sortPair 26 63) 1
  · change directData.holoMaps[242]!.pairNumbers[1]! = 1454
    rw [holo_numbers_code242]
    decide
  · exact row_decode_of_list_query directData 1454 (sortPair 26 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 63) 2 10 0 5 242
      masks026 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[242]!.signs[1]! = 1
    rw [holo_signs_code242]
    decide
  · exact Or.inl rfl

theorem holo_row_code242_index002 :
    HoloNaturalRow directData (242 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 242 2 1568 (sortPair 29 60) 1
  · change directData.holoMaps[242]!.pairNumbers[2]! = 1568
    rw [holo_numbers_code242]
    decide
  · exact row_decode_of_list_query directData 1568 (sortPair 29 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 60) 2 6 0 9 242
      masks029 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[242]!.signs[2]! = 1
    rw [holo_signs_code242]
    decide
  · exact Or.inl rfl

theorem holo_rows_code242 :
    ∀ i : Fin ((holoCoordinates directData).gram 242).dimension,
      HoloRowSound directData (242 : Fin 256) i := by
  apply holo_rows_of_natural directData 242 3 holo_dimension_code242
  intro j
  fin_cases j
  · exact holo_row_code242_index000
  · exact holo_row_code242_index001
  · exact holo_row_code242_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
