/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode227/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code227 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode227/Rows000To002.holo_rows_code227
   digest: Exact holo_rows_code227 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code227Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code227_index000 :
    HoloNaturalRow directData (227 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 227 0 930 (sortPair 15 45) 1
  · change directData.holoMaps[227]!.pairNumbers[0]! = 930
    rw [holo_numbers_code227]
    decide
  · exact row_decode_of_list_query directData 930 (sortPair 15 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 45) 0 12 3 2 227
      masks015 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[227]!.signs[0]! = 1
    rw [holo_signs_code227]
    decide
  · exact Or.inl rfl

theorem holo_row_code227_index001 :
    HoloNaturalRow directData (227 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 227 1 1434 (sortPair 26 43) 1
  · change directData.holoMaps[227]!.pairNumbers[1]! = 1434
    rw [holo_numbers_code227]
    decide
  · exact row_decode_of_list_query directData 1434 (sortPair 26 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 43) 2 10 1 4 227
      masks026 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[227]!.signs[1]! = 1
    rw [holo_signs_code227]
    decide
  · exact Or.inl rfl

theorem holo_row_code227_index002 :
    HoloNaturalRow directData (227 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 227 2 1548 (sortPair 29 40) 1
  · change directData.holoMaps[227]!.pairNumbers[2]! = 1548
    rw [holo_numbers_code227]
    decide
  · exact row_decode_of_list_query directData 1548 (sortPair 29 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 40) 2 6 1 8 227
      masks029 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[227]!.signs[2]! = 1
    rw [holo_signs_code227]
    decide
  · exact Or.inl rfl

theorem holo_rows_code227 :
    ∀ i : Fin ((holoCoordinates directData).gram 227).dimension,
      HoloRowSound directData (227 : Fin 256) i := by
  apply holo_rows_of_natural directData 227 3 holo_dimension_code227
  intro j
  fin_cases j
  · exact holo_row_code227_index000
  · exact holo_row_code227_index001
  · exact holo_row_code227_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
