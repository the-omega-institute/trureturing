/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode079/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code079 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode079/Rows000To002.holo_rows_code079
   digest: Exact holo_rows_code079 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code079Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code079_index000 :
    HoloNaturalRow directData (79 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 79 0 602 (sortPair 9 44) 1
  · change directData.holoMaps[79]!.pairNumbers[0]! = 602
    rw [holo_numbers_code079]
    decide
  · exact row_decode_of_list_query directData 602 (sortPair 9 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 44) 12 4 3 0 79
      masks009 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[79]!.signs[0]! = 1
    rw [holo_signs_code079]
    decide
  · exact Or.inl rfl

theorem holo_row_code079_index001 :
    HoloNaturalRow directData (79 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 79 1 1028 (sortPair 17 42) 1
  · change directData.holoMaps[79]!.pairNumbers[1]! = 1028
    rw [holo_numbers_code079]
    decide
  · exact row_decode_of_list_query directData 1028 (sortPair 17 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 42) 10 0 5 4 79
      masks017 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[79]!.signs[1]! = 1
    rw [holo_signs_code079]
    decide
  · exact Or.inl rfl

theorem holo_row_code079_index002 :
    HoloNaturalRow directData (79 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 79 2 1214 (sortPair 21 38) 1
  · change directData.holoMaps[79]!.pairNumbers[2]! = 1214
    rw [holo_numbers_code079]
    decide
  · exact row_decode_of_list_query directData 1214 (sortPair 21 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 38) 6 4 9 0 79
      masks021 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[79]!.signs[2]! = 1
    rw [holo_signs_code079]
    decide
  · exact Or.inl rfl

theorem holo_rows_code079 :
    ∀ i : Fin ((holoCoordinates directData).gram 79).dimension,
      HoloRowSound directData (79 : Fin 256) i := by
  apply holo_rows_of_natural directData 79 3 holo_dimension_code079
  intro j
  fin_cases j
  · exact holo_row_code079_index000
  · exact holo_row_code079_index001
  · exact holo_row_code079_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
