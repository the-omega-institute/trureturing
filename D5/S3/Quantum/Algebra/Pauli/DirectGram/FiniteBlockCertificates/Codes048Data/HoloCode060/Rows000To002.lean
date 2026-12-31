/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode060/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code060 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode060/Rows000To002.holo_rows_code060
   digest: Exact holo_rows_code060 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code060Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code060_index000 :
    HoloNaturalRow directData (60 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 60 0 386 (sortPair 5 66) 1
  · change directData.holoMaps[60]!.pairNumbers[0]! = 386
    rw [holo_numbers_code060]
    decide
  · exact row_decode_of_list_query directData 386 (sortPair 5 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 66) 12 0 0 3 60
      masks005 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[60]!.signs[0]! = 1
    rw [holo_signs_code060]
    decide
  · exact Or.inl rfl

theorem holo_row_code060_index001 :
    HoloNaturalRow directData (60 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 60 1 1642 (sortPair 31 61) 1
  · change directData.holoMaps[60]!.pairNumbers[1]! = 1642
    rw [holo_numbers_code060]
    decide
  · exact row_decode_of_list_query directData 1642 (sortPair 31 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 61) 8 2 4 1 60
      masks031 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[60]!.signs[1]! = 1
    rw [holo_signs_code060]
    decide
  · exact Or.inl rfl

theorem holo_row_code060_index002 :
    HoloNaturalRow directData (60 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 60 2 1741 (sortPair 34 58) 1
  · change directData.holoMaps[60]!.pairNumbers[2]! = 1741
    rw [holo_numbers_code060]
    decide
  · exact row_decode_of_list_query directData 1741 (sortPair 34 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 58) 4 2 8 1 60
      masks034 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[60]!.signs[2]! = 1
    rw [holo_signs_code060]
    decide
  · exact Or.inl rfl

theorem holo_rows_code060 :
    ∀ i : Fin ((holoCoordinates directData).gram 60).dimension,
      HoloRowSound directData (60 : Fin 256) i := by
  apply holo_rows_of_natural directData 60 3 holo_dimension_code060
  intro j
  fin_cases j
  · exact holo_row_code060_index000
  · exact holo_row_code060_index001
  · exact holo_row_code060_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
