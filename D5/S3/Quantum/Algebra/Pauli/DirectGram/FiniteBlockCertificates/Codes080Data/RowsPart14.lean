/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart14.holo_row_code094_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code094_index000 :
    HoloNaturalRow directData (94 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 94 0 622 (sortPair 9 64) 1
  · change directData.holoMaps[94]!.pairNumbers[0]! = 622
    rw [holo_numbers_code094]
    decide
  · exact row_decode_of_list_query directData 622 (sortPair 9 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 64) 12 4 2 1 94
      masks009 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[94]!.signs[0]! = 1
    rw [holo_signs_code094]
    decide
  · exact Or.inl rfl

theorem holo_row_code094_index001 :
    HoloNaturalRow directData (94 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 94 1 1048 (sortPair 17 62) 1
  · change directData.holoMaps[94]!.pairNumbers[1]! = 1048
    rw [holo_numbers_code094]
    decide
  · exact row_decode_of_list_query directData 1048 (sortPair 17 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 62) 10 0 4 5 94
      masks017 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[94]!.signs[1]! = 1
    rw [holo_signs_code094]
    decide
  · exact Or.inl rfl

theorem holo_row_code094_index002 :
    HoloNaturalRow directData (94 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 94 2 1234 (sortPair 21 58) 1
  · change directData.holoMaps[94]!.pairNumbers[2]! = 1234
    rw [holo_numbers_code094]
    decide
  · exact row_decode_of_list_query directData 1234 (sortPair 21 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 58) 6 4 8 1 94
      masks021 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[94]!.signs[2]! = 1
    rw [holo_signs_code094]
    decide
  · exact Or.inl rfl

theorem holo_rows_code094 :
    ∀ i : Fin ((holoCoordinates directData).gram 94).dimension,
      HoloRowSound directData (94 : Fin 256) i := by
  apply holo_rows_of_natural directData 94 3 holo_dimension_code094
  intro j
  fin_cases j
  · exact holo_row_code094_index000
  · exact holo_row_code094_index001
  · exact holo_row_code094_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code094_index000 :
    MixedNaturalRow directData (94 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 94 0 667 (9,64) 1
  · change directData.mixedMaps[94]!.pairNumbers[0]! = 667
    rw [mixed_numbers_code094]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,64) 12 4 2 1 94
      masks009 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[94]!.signs[0]! = 1
    rw [mixed_signs_code094]
    decide
  · exact Or.inl rfl

theorem mixed_row_code094_index001 :
    MixedNaturalRow directData (94 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 94 1 1201 (17,62) 1
  · change directData.mixedMaps[94]!.pairNumbers[1]! = 1201
    rw [mixed_numbers_code094]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,62) 10 0 4 5 94
      masks017 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[94]!.signs[1]! = 1
    rw [mixed_signs_code094]
    decide
  · exact Or.inl rfl

theorem mixed_row_code094_index002 :
    MixedNaturalRow directData (94 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 94 2 1465 (21,58) 1
  · change directData.mixedMaps[94]!.pairNumbers[2]! = 1465
    rw [mixed_numbers_code094]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,58) 6 4 8 1 94
      masks021 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[94]!.signs[2]! = 1
    rw [mixed_signs_code094]
    decide
  · exact Or.inl rfl

theorem mixed_row_code094_index003 :
    MixedNaturalRow directData (94 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 94 3 3907 (58,21) 1
  · change directData.mixedMaps[94]!.pairNumbers[3]! = 3907
    rw [mixed_numbers_code094]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,21) 8 1 6 4 94
      masks058 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[94]!.signs[3]! = 1
    rw [mixed_signs_code094]
    decide
  · exact Or.inl rfl

theorem mixed_row_code094_index004 :
    MixedNaturalRow directData (94 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 94 4 4171 (62,17) 1
  · change directData.mixedMaps[94]!.pairNumbers[4]! = 4171
    rw [mixed_numbers_code094]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,17) 4 5 10 0 94
      masks062 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[94]!.signs[4]! = 1
    rw [mixed_signs_code094]
    decide
  · exact Or.inl rfl

theorem mixed_row_code094_index005 :
    MixedNaturalRow directData (94 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 94 5 4297 (64,9) 1
  · change directData.mixedMaps[94]!.pairNumbers[5]! = 4297
    rw [mixed_numbers_code094]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,9) 2 1 12 4 94
      masks064 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[94]!.signs[5]! = 1
    rw [mixed_signs_code094]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code094 :
    ∀ i : Fin ((mixedCoordinates directData).gram 94).dimension,
      MixedRowSound directData (94 : Fin 256) i := by
  apply mixed_rows_of_natural directData 94 6 mixed_dimension_code094
  intro j
  fin_cases j
  · exact mixed_row_code094_index000
  · exact mixed_row_code094_index001
  · exact mixed_row_code094_index002
  · exact mixed_row_code094_index003
  · exact mixed_row_code094_index004
  · exact mixed_row_code094_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
