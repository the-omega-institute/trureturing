/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode229/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code229 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode229/Rows000To002.holo_rows_code229
   digest: Exact holo_rows_code229 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code229Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code229_index000 :
    HoloNaturalRow directData (229 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 229 0 717 (sortPair 11 46) 1
  · change directData.holoMaps[229]!.pairNumbers[0]! = 717
    rw [holo_numbers_code229]
    decide
  · exact row_decode_of_list_query directData 717 (sortPair 11 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 46) 4 12 1 2 229
      masks011 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[229]!.signs[0]! = 1
    rw [holo_signs_code229]
    decide
  · exact Or.inl rfl

theorem holo_row_code229_index001 :
    HoloNaturalRow directData (229 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 229 1 1692 (sortPair 33 42) 1
  · change directData.holoMaps[229]!.pairNumbers[1]! = 1692
    rw [holo_numbers_code229]
    decide
  · exact row_decode_of_list_query directData 1692 (sortPair 33 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 42) 0 10 5 4 229
      masks033 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[229]!.signs[1]! = 1
    rw [holo_signs_code229]
    decide
  · exact Or.inl rfl

theorem holo_row_code229_index002 :
    HoloNaturalRow directData (229 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 229 2 1755 (sortPair 35 40) 1
  · change directData.holoMaps[229]!.pairNumbers[2]! = 1755
    rw [holo_numbers_code229]
    decide
  · exact row_decode_of_list_query directData 1755 (sortPair 35 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 40) 4 6 1 8 229
      masks035 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[229]!.signs[2]! = 1
    rw [holo_signs_code229]
    decide
  · exact Or.inl rfl

theorem holo_rows_code229 :
    ∀ i : Fin ((holoCoordinates directData).gram 229).dimension,
      HoloRowSound directData (229 : Fin 256) i := by
  apply holo_rows_of_natural directData 229 3 holo_dimension_code229
  intro j
  fin_cases j
  · exact holo_row_code229_index000
  · exact holo_row_code229_index001
  · exact holo_row_code229_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
