/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode225/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code225 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode225/Rows000To002.holo_rows_code225
   digest: Exact holo_rows_code225 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code225Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code225_index000 :
    HoloNaturalRow directData (225 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 225 0 931 (sortPair 15 46) 1
  · change directData.holoMaps[225]!.pairNumbers[0]! = 931
    rw [holo_numbers_code225]
    decide
  · exact row_decode_of_list_query directData 931 (sortPair 15 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 46) 0 12 1 2 225
      masks015 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[225]!.signs[0]! = 1
    rw [holo_signs_code225]
    decide
  · exact Or.inl rfl

theorem holo_row_code225_index001 :
    HoloNaturalRow directData (225 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 225 1 1693 (sortPair 33 43) 1
  · change directData.holoMaps[225]!.pairNumbers[1]! = 1693
    rw [holo_numbers_code225]
    decide
  · exact row_decode_of_list_query directData 1693 (sortPair 33 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 43) 0 10 1 4 225
      masks033 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[225]!.signs[1]! = 1
    rw [holo_signs_code225]
    decide
  · exact Or.inl rfl

theorem holo_row_code225_index002 :
    HoloNaturalRow directData (225 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 225 2 1786 (sortPair 36 40) 1
  · change directData.holoMaps[225]!.pairNumbers[2]! = 1786
    rw [holo_numbers_code225]
    decide
  · exact row_decode_of_list_query directData 1786 (sortPair 36 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 40) 0 6 1 8 225
      masks036 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[225]!.signs[2]! = 1
    rw [holo_signs_code225]
    decide
  · exact Or.inl rfl

theorem holo_rows_code225 :
    ∀ i : Fin ((holoCoordinates directData).gram 225).dimension,
      HoloRowSound directData (225 : Fin 256) i := by
  apply holo_rows_of_natural directData 225 3 holo_dimension_code225
  intro j
  fin_cases j
  · exact holo_row_code225_index000
  · exact holo_row_code225_index001
  · exact holo_row_code225_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
