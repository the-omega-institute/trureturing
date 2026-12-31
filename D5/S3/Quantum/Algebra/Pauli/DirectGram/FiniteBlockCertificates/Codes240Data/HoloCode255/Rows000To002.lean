/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode255/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code255 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode255/Rows000To002.holo_rows_code255
   digest: Exact holo_rows_code255 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code255Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code255_index000 :
    HoloNaturalRow directData (255 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 255 0 670 (sortPair 10 55) 1
  · change directData.holoMaps[255]!.pairNumbers[0]! = 670
    rw [holo_numbers_code255]
    decide
  · exact row_decode_of_list_query directData 670 (sortPair 10 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 55) 12 12 3 3 255
      masks010 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[255]!.signs[0]! = 1
    rw [holo_signs_code255]
    decide
  · exact Or.inl rfl

theorem holo_row_code255_index001 :
    HoloNaturalRow directData (255 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 255 1 1402 (sortPair 25 52) 1
  · change directData.holoMaps[255]!.pairNumbers[1]! = 1402
    rw [holo_numbers_code255]
    decide
  · exact row_decode_of_list_query directData 1402 (sortPair 25 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 52) 10 10 5 5 255
      masks025 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[255]!.signs[1]! = 1
    rw [holo_signs_code255]
    decide
  · exact Or.inl rfl

theorem holo_row_code255_index002 :
    HoloNaturalRow directData (255 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 255 2 1519 (sortPair 28 49) 1
  · change directData.holoMaps[255]!.pairNumbers[2]! = 1519
    rw [holo_numbers_code255]
    decide
  · exact row_decode_of_list_query directData 1519 (sortPair 28 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 49) 6 6 9 9 255
      masks028 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[255]!.signs[2]! = 1
    rw [holo_signs_code255]
    decide
  · exact Or.inl rfl

theorem holo_rows_code255 :
    ∀ i : Fin ((holoCoordinates directData).gram 255).dimension,
      HoloRowSound directData (255 : Fin 256) i := by
  apply holo_rows_of_natural directData 255 3 holo_dimension_code255
  intro j
  fin_cases j
  · exact holo_row_code255_index000
  · exact holo_row_code255_index001
  · exact holo_row_code255_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
