/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode173/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code173 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode173/Rows000To002.holo_rows_code173
   digest: Exact holo_rows_code173 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code173Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code173_index000 :
    HoloNaturalRow directData (173 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 173 0 427 (sortPair 6 46) 1
  · change directData.holoMaps[173]!.pairNumbers[0]! = 427
    rw [holo_numbers_code173]
    decide
  · exact row_decode_of_list_query directData 427 (sortPair 6 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 46) 12 8 1 2 173
      masks006 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[173]!.signs[0]! = 1
    rw [holo_signs_code173]
    decide
  · exact Or.inl rfl

theorem holo_row_code173_index001 :
    HoloNaturalRow directData (173 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 173 1 1657 (sortPair 32 41) 1
  · change directData.holoMaps[173]!.pairNumbers[1]! = 1657
    rw [holo_numbers_code173]
    decide
  · exact row_decode_of_list_query directData 1657 (sortPair 32 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 41) 8 10 5 0 173
      masks032 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[173]!.signs[1]! = 1
    rw [holo_signs_code173]
    decide
  · exact Or.inl rfl

theorem holo_row_code173_index002 :
    HoloNaturalRow directData (173 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 173 2 1722 (sortPair 34 39) 1
  · change directData.holoMaps[173]!.pairNumbers[2]! = 1722
    rw [holo_numbers_code173]
    decide
  · exact row_decode_of_list_query directData 1722 (sortPair 34 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 39) 4 2 9 8 173
      masks034 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[173]!.signs[2]! = 1
    rw [holo_signs_code173]
    decide
  · exact Or.inl rfl

theorem holo_rows_code173 :
    ∀ i : Fin ((holoCoordinates directData).gram 173).dimension,
      HoloRowSound directData (173 : Fin 256) i := by
  apply holo_rows_of_natural directData 173 3 holo_dimension_code173
  intro j
  fin_cases j
  · exact holo_row_code173_index000
  · exact holo_row_code173_index001
  · exact holo_row_code173_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
