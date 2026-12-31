/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode233/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code233 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode233/Rows000To002.holo_rows_code233
   digest: Exact holo_rows_code233 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code233Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code233_index000 :
    HoloNaturalRow directData (233 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 233 0 879 (sortPair 14 46) 1
  · change directData.holoMaps[233]!.pairNumbers[0]! = 879
    rw [holo_numbers_code233]
    decide
  · exact row_decode_of_list_query directData 879 (sortPair 14 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 46) 8 12 1 2 233
      masks014 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[233]!.signs[0]! = 1
    rw [holo_signs_code233]
    decide
  · exact Or.inl rfl

theorem holo_row_code233_index001 :
    HoloNaturalRow directData (233 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 233 1 1659 (sortPair 32 43) 1
  · change directData.holoMaps[233]!.pairNumbers[1]! = 1659
    rw [holo_numbers_code233]
    decide
  · exact row_decode_of_list_query directData 1659 (sortPair 32 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 43) 8 10 1 4 233
      masks032 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[233]!.signs[1]! = 1
    rw [holo_signs_code233]
    decide
  · exact Or.inl rfl

theorem holo_row_code233_index002 :
    HoloNaturalRow directData (233 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 233 2 1785 (sortPair 36 39) 1
  · change directData.holoMaps[233]!.pairNumbers[2]! = 1785
    rw [holo_numbers_code233]
    decide
  · exact row_decode_of_list_query directData 1785 (sortPair 36 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 39) 0 6 9 8 233
      masks036 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[233]!.signs[2]! = 1
    rw [holo_signs_code233]
    decide
  · exact Or.inl rfl

theorem holo_rows_code233 :
    ∀ i : Fin ((holoCoordinates directData).gram 233).dimension,
      HoloRowSound directData (233 : Fin 256) i := by
  apply holo_rows_of_natural directData 233 3 holo_dimension_code233
  intro j
  fin_cases j
  · exact holo_row_code233_index000
  · exact holo_row_code233_index001
  · exact holo_row_code233_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
