/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode247/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code247 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode247/Rows000To002.holo_rows_code247
   digest: Exact holo_rows_code247 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code247Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code247_index000 :
    HoloNaturalRow directData (247 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 247 0 726 (sortPair 11 55) 1
  · change directData.holoMaps[247]!.pairNumbers[0]! = 726
    rw [holo_numbers_code247]
    decide
  · exact row_decode_of_list_query directData 726 (sortPair 11 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 55) 4 12 3 3 247
      masks011 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[247]!.signs[0]! = 1
    rw [holo_signs_code247]
    decide
  · exact Or.inl rfl

theorem holo_row_code247_index001 :
    HoloNaturalRow directData (247 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 247 1 1443 (sortPair 26 52) 1
  · change directData.holoMaps[247]!.pairNumbers[1]! = 1443
    rw [holo_numbers_code247]
    decide
  · exact row_decode_of_list_query directData 1443 (sortPair 26 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 52) 2 10 5 5 247
      masks026 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[247]!.signs[1]! = 1
    rw [holo_signs_code247]
    decide
  · exact Or.inl rfl

theorem holo_row_code247_index002 :
    HoloNaturalRow directData (247 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 247 2 1520 (sortPair 28 50) 1
  · change directData.holoMaps[247]!.pairNumbers[2]! = 1520
    rw [holo_numbers_code247]
    decide
  · exact row_decode_of_list_query directData 1520 (sortPair 28 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 50) 6 6 1 9 247
      masks028 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[247]!.signs[2]! = 1
    rw [holo_signs_code247]
    decide
  · exact Or.inl rfl

theorem holo_rows_code247 :
    ∀ i : Fin ((holoCoordinates directData).gram 247).dimension,
      HoloRowSound directData (247 : Fin 256) i := by
  apply holo_rows_of_natural directData 247 3 holo_dimension_code247
  intro j
  fin_cases j
  · exact holo_row_code247_index000
  · exact holo_row_code247_index001
  · exact holo_row_code247_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
