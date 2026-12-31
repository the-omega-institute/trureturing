/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode109/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code109 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode109/Rows000To002.holo_rows_code109
   digest: Exact holo_rows_code109 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code109Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code109_index000 :
    HoloNaturalRow directData (109 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 109 0 604 (sortPair 9 46) 1
  · change directData.holoMaps[109]!.pairNumbers[0]! = 604
    rw [holo_numbers_code109]
    decide
  · exact row_decode_of_list_query directData 604 (sortPair 9 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 46) 12 4 1 2 109
      masks009 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[109]!.signs[0]! = 1
    rw [holo_signs_code109]
    decide
  · exact Or.inl rfl

theorem holo_row_code109_index001 :
    HoloNaturalRow directData (109 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 109 1 1623 (sortPair 31 42) 1
  · change directData.holoMaps[109]!.pairNumbers[1]! = 1623
    rw [holo_numbers_code109]
    decide
  · exact row_decode_of_list_query directData 1623 (sortPair 31 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 42) 8 2 5 4 109
      masks031 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[109]!.signs[1]! = 1
    rw [holo_signs_code109]
    decide
  · exact Or.inl rfl

theorem holo_row_code109_index002 :
    HoloNaturalRow directData (109 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 109 2 1753 (sortPair 35 38) 1
  · change directData.holoMaps[109]!.pairNumbers[2]! = 1753
    rw [holo_numbers_code109]
    decide
  · exact row_decode_of_list_query directData 1753 (sortPair 35 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 38) 4 6 9 0 109
      masks035 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[109]!.signs[2]! = 1
    rw [holo_signs_code109]
    decide
  · exact Or.inl rfl

theorem holo_rows_code109 :
    ∀ i : Fin ((holoCoordinates directData).gram 109).dimension,
      HoloRowSound directData (109 : Fin 256) i := by
  apply holo_rows_of_natural directData 109 3 holo_dimension_code109
  intro j
  fin_cases j
  · exact holo_row_code109_index000
  · exact holo_row_code109_index001
  · exact holo_row_code109_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
