/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode203/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code203 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode203/Rows000To002.holo_rows_code203
   digest: Exact holo_rows_code203 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code203Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code203_index000 :
    HoloNaturalRow directData (203 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 203 0 877 (sortPair 14 44) 1
  · change directData.holoMaps[203]!.pairNumbers[0]! = 877
    rw [holo_numbers_code203]
    decide
  · exact row_decode_of_list_query directData 877 (sortPair 14 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 44) 8 12 3 0 203
      masks014 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[203]!.signs[0]! = 1
    rw [holo_signs_code203]
    decide
  · exact Or.inl rfl

theorem holo_row_code203_index001 :
    HoloNaturalRow directData (203 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 203 1 1078 (sortPair 18 43) 1
  · change directData.holoMaps[203]!.pairNumbers[1]! = 1078
    rw [holo_numbers_code203]
    decide
  · exact row_decode_of_list_query directData 1078 (sortPair 18 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 43) 10 8 1 4 203
      masks018 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[203]!.signs[1]! = 1
    rw [holo_signs_code203]
    decide
  · exact Or.inl rfl

theorem holo_row_code203_index002 :
    HoloNaturalRow directData (203 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 203 2 1260 (sortPair 22 39) 1
  · change directData.holoMaps[203]!.pairNumbers[2]! = 1260
    rw [holo_numbers_code203]
    decide
  · exact row_decode_of_list_query directData 1260 (sortPair 22 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 39) 2 4 9 8 203
      masks022 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[203]!.signs[2]! = 1
    rw [holo_signs_code203]
    decide
  · exact Or.inl rfl

theorem holo_rows_code203 :
    ∀ i : Fin ((holoCoordinates directData).gram 203).dimension,
      HoloRowSound directData (203 : Fin 256) i := by
  apply holo_rows_of_natural directData 203 3 holo_dimension_code203
  intro j
  fin_cases j
  · exact holo_row_code203_index000
  · exact holo_row_code203_index001
  · exact holo_row_code203_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
