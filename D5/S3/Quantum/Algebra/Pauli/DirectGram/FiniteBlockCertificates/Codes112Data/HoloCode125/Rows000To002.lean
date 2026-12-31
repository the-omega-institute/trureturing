/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode125/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code125 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode125/Rows000To002.holo_rows_code125
   digest: Exact holo_rows_code125 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code125Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code125_index000 :
    HoloNaturalRow directData (125 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 125 0 614 (sortPair 9 56) 1
  · change directData.holoMaps[125]!.pairNumbers[0]! = 614
    rw [holo_numbers_code125]
    decide
  · exact row_decode_of_list_query directData 614 (sortPair 9 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 56) 12 4 1 3 125
      masks009 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[125]!.signs[0]! = 1
    rw [holo_signs_code125]
    decide
  · exact Or.inl rfl

theorem holo_row_code125_index001 :
    HoloNaturalRow directData (125 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 125 1 1633 (sortPair 31 52) 1
  · change directData.holoMaps[125]!.pairNumbers[1]! = 1633
    rw [holo_numbers_code125]
    decide
  · exact row_decode_of_list_query directData 1633 (sortPair 31 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 52) 8 2 5 5 125
      masks031 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[125]!.signs[1]! = 1
    rw [holo_signs_code125]
    decide
  · exact Or.inl rfl

theorem holo_row_code125_index002 :
    HoloNaturalRow directData (125 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 125 2 1763 (sortPair 35 48) 1
  · change directData.holoMaps[125]!.pairNumbers[2]! = 1763
    rw [holo_numbers_code125]
    decide
  · exact row_decode_of_list_query directData 1763 (sortPair 35 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 48) 4 6 9 1 125
      masks035 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[125]!.signs[2]! = 1
    rw [holo_signs_code125]
    decide
  · exact Or.inl rfl

theorem holo_rows_code125 :
    ∀ i : Fin ((holoCoordinates directData).gram 125).dimension,
      HoloRowSound directData (125 : Fin 256) i := by
  apply holo_rows_of_natural directData 125 3 holo_dimension_code125
  intro j
  fin_cases j
  · exact holo_row_code125_index000
  · exact holo_row_code125_index001
  · exact holo_row_code125_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
