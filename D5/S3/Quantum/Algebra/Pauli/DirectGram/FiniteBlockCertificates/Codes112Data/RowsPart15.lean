/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart15.holo_row_code127_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code127_index000 :
    HoloNaturalRow directData (127 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 127 0 613 (sortPair 9 55) 1
  · change directData.holoMaps[127]!.pairNumbers[0]! = 613
    rw [holo_numbers_code127]
    decide
  · exact row_decode_of_list_query directData 613 (sortPair 9 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 55) 12 4 3 3 127
      masks009 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[127]!.signs[0]! = 1
    rw [holo_signs_code127]
    decide
  · exact Or.inl rfl

theorem holo_row_code127_index001 :
    HoloNaturalRow directData (127 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 127 1 1360 (sortPair 24 52) 1
  · change directData.holoMaps[127]!.pairNumbers[1]! = 1360
    rw [holo_numbers_code127]
    decide
  · exact row_decode_of_list_query directData 1360 (sortPair 24 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 52) 10 2 5 5 127
      masks024 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[127]!.signs[1]! = 1
    rw [holo_signs_code127]
    decide
  · exact Or.inl rfl

theorem holo_row_code127_index002 :
    HoloNaturalRow directData (127 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 127 2 1518 (sortPair 28 48) 1
  · change directData.holoMaps[127]!.pairNumbers[2]! = 1518
    rw [holo_numbers_code127]
    decide
  · exact row_decode_of_list_query directData 1518 (sortPair 28 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 48) 6 6 9 1 127
      masks028 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[127]!.signs[2]! = 1
    rw [holo_signs_code127]
    decide
  · exact Or.inl rfl

theorem holo_rows_code127 :
    ∀ i : Fin ((holoCoordinates directData).gram 127).dimension,
      HoloRowSound directData (127 : Fin 256) i := by
  apply holo_rows_of_natural directData 127 3 holo_dimension_code127
  intro j
  fin_cases j
  · exact holo_row_code127_index000
  · exact holo_row_code127_index001
  · exact holo_row_code127_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code127_index000 :
    MixedNaturalRow directData (127 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 127 0 658 (9,55) 1
  · change directData.mixedMaps[127]!.pairNumbers[0]! = 658
    rw [mixed_numbers_code127]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,55) 12 4 3 3 127
      masks009 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[127]!.signs[0]! = 1
    rw [mixed_signs_code127]
    decide
  · exact Or.inl rfl

theorem mixed_row_code127_index001 :
    MixedNaturalRow directData (127 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 127 1 1660 (24,52) 1
  · change directData.mixedMaps[127]!.pairNumbers[1]! = 1660
    rw [mixed_numbers_code127]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,52) 10 2 5 5 127
      masks024 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[127]!.signs[1]! = 1
    rw [mixed_signs_code127]
    decide
  · exact Or.inl rfl

theorem mixed_row_code127_index002 :
    MixedNaturalRow directData (127 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 127 2 1924 (28,48) 1
  · change directData.mixedMaps[127]!.pairNumbers[2]! = 1924
    rw [mixed_numbers_code127]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,48) 6 6 9 1 127
      masks028 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[127]!.signs[2]! = 1
    rw [mixed_signs_code127]
    decide
  · exact Or.inl rfl

theorem mixed_row_code127_index003 :
    MixedNaturalRow directData (127 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 127 3 3244 (48,28) 1
  · change directData.mixedMaps[127]!.pairNumbers[3]! = 3244
    rw [mixed_numbers_code127]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,28) 9 1 6 6 127
      masks048 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[127]!.signs[3]! = 1
    rw [mixed_signs_code127]
    decide
  · exact Or.inl rfl

theorem mixed_row_code127_index004 :
    MixedNaturalRow directData (127 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 127 4 3508 (52,24) 1
  · change directData.mixedMaps[127]!.pairNumbers[4]! = 3508
    rw [mixed_numbers_code127]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,24) 5 5 10 2 127
      masks052 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[127]!.signs[4]! = 1
    rw [mixed_signs_code127]
    decide
  · exact Or.inl rfl

theorem mixed_row_code127_index005 :
    MixedNaturalRow directData (127 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 127 5 3694 (55,9) 1
  · change directData.mixedMaps[127]!.pairNumbers[5]! = 3694
    rw [mixed_numbers_code127]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,9) 3 3 12 4 127
      masks055 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[127]!.signs[5]! = 1
    rw [mixed_signs_code127]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code127 :
    ∀ i : Fin ((mixedCoordinates directData).gram 127).dimension,
      MixedRowSound directData (127 : Fin 256) i := by
  apply mixed_rows_of_natural directData 127 6 mixed_dimension_code127
  intro j
  fin_cases j
  · exact mixed_row_code127_index000
  · exact mixed_row_code127_index001
  · exact mixed_row_code127_index002
  · exact mixed_row_code127_index003
  · exact mixed_row_code127_index004
  · exact mixed_row_code127_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
