/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode235/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code235 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode235/Rows000To002.holo_rows_code235
   digest: Exact holo_rows_code235 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code235Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code235_index000 :
    HoloNaturalRow directData (235 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 235 0 878 (sortPair 14 45) 1
  · change directData.holoMaps[235]!.pairNumbers[0]! = 878
    rw [holo_numbers_code235]
    decide
  · exact row_decode_of_list_query directData 878 (sortPair 14 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 45) 8 12 3 2 235
      masks014 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[235]!.signs[0]! = 1
    rw [holo_signs_code235]
    decide
  · exact Or.inl rfl

theorem holo_row_code235_index001 :
    HoloNaturalRow directData (235 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 235 1 1393 (sortPair 25 43) 1
  · change directData.holoMaps[235]!.pairNumbers[1]! = 1393
    rw [holo_numbers_code235]
    decide
  · exact row_decode_of_list_query directData 1393 (sortPair 25 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 43) 10 10 1 4 235
      masks025 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[235]!.signs[1]! = 1
    rw [holo_signs_code235]
    decide
  · exact Or.inl rfl

theorem holo_row_code235_index002 :
    HoloNaturalRow directData (235 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 235 2 1547 (sortPair 29 39) 1
  · change directData.holoMaps[235]!.pairNumbers[2]! = 1547
    rw [holo_numbers_code235]
    decide
  · exact row_decode_of_list_query directData 1547 (sortPair 29 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 39) 2 6 9 8 235
      masks029 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[235]!.signs[2]! = 1
    rw [holo_signs_code235]
    decide
  · exact Or.inl rfl

theorem holo_rows_code235 :
    ∀ i : Fin ((holoCoordinates directData).gram 235).dimension,
      HoloRowSound directData (235 : Fin 256) i := by
  apply holo_rows_of_natural directData 235 3 holo_dimension_code235
  intro j
  fin_cases j
  · exact holo_row_code235_index000
  · exact holo_row_code235_index001
  · exact holo_row_code235_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
