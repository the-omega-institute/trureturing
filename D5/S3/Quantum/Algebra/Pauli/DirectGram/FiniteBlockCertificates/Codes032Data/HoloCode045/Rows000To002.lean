/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode045/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code045 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode045/Rows000To002.holo_rows_code045
   digest: Exact holo_rows_code045 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code045Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code045_index000 :
    HoloNaturalRow directData (45 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 45 0 366 (sortPair 5 46) 1
  · change directData.holoMaps[45]!.pairNumbers[0]! = 366
    rw [holo_numbers_code045]
    decide
  · exact row_decode_of_list_query directData 366 (sortPair 5 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 46) 12 0 1 2 45
      masks005 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[45]!.signs[0]! = 1
    rw [holo_signs_code045]
    decide
  · exact Or.inl rfl

theorem holo_row_code045_index001 :
    HoloNaturalRow directData (45 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 45 1 1622 (sortPair 31 41) 1
  · change directData.holoMaps[45]!.pairNumbers[1]! = 1622
    rw [holo_numbers_code045]
    decide
  · exact row_decode_of_list_query directData 1622 (sortPair 31 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 41) 8 2 5 0 45
      masks031 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[45]!.signs[1]! = 1
    rw [holo_signs_code045]
    decide
  · exact Or.inl rfl

theorem holo_row_code045_index002 :
    HoloNaturalRow directData (45 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 45 2 1721 (sortPair 34 38) 1
  · change directData.holoMaps[45]!.pairNumbers[2]! = 1721
    rw [holo_numbers_code045]
    decide
  · exact row_decode_of_list_query directData 1721 (sortPair 34 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 38) 4 2 9 0 45
      masks034 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[45]!.signs[2]! = 1
    rw [holo_signs_code045]
    decide
  · exact Or.inl rfl

theorem holo_rows_code045 :
    ∀ i : Fin ((holoCoordinates directData).gram 45).dimension,
      HoloRowSound directData (45 : Fin 256) i := by
  apply holo_rows_of_natural directData 45 3 holo_dimension_code045
  intro j
  fin_cases j
  · exact holo_row_code045_index000
  · exact holo_row_code045_index001
  · exact holo_row_code045_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
