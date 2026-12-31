/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode195/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code195 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode195/Rows000To002.holo_rows_code195
   digest: Exact holo_rows_code195 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code195Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code195_index000 :
    HoloNaturalRow directData (195 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 195 0 929 (sortPair 15 44) 1
  · change directData.holoMaps[195]!.pairNumbers[0]! = 929
    rw [holo_numbers_code195]
    decide
  · exact row_decode_of_list_query directData 929 (sortPair 15 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 44) 0 12 3 0 195
      masks015 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[195]!.signs[0]! = 1
    rw [holo_signs_code195]
    decide
  · exact Or.inl rfl

theorem holo_row_code195_index001 :
    HoloNaturalRow directData (195 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 195 1 1126 (sortPair 19 43) 1
  · change directData.holoMaps[195]!.pairNumbers[1]! = 1126
    rw [holo_numbers_code195]
    decide
  · exact row_decode_of_list_query directData 1126 (sortPair 19 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 43) 2 8 1 4 195
      masks019 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[195]!.signs[1]! = 1
    rw [holo_signs_code195]
    decide
  · exact Or.inl rfl

theorem holo_row_code195_index002 :
    HoloNaturalRow directData (195 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 195 2 1261 (sortPair 22 40) 1
  · change directData.holoMaps[195]!.pairNumbers[2]! = 1261
    rw [holo_numbers_code195]
    decide
  · exact row_decode_of_list_query directData 1261 (sortPair 22 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 40) 2 4 1 8 195
      masks022 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[195]!.signs[2]! = 1
    rw [holo_signs_code195]
    decide
  · exact Or.inl rfl

theorem holo_rows_code195 :
    ∀ i : Fin ((holoCoordinates directData).gram 195).dimension,
      HoloRowSound directData (195 : Fin 256) i := by
  apply holo_rows_of_natural directData 195 3 holo_dimension_code195
  intro j
  fin_cases j
  · exact holo_row_code195_index000
  · exact holo_row_code195_index001
  · exact holo_row_code195_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
