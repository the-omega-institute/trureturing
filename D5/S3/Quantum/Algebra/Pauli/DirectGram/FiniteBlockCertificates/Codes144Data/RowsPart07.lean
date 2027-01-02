/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart07.holo_row_code151_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code151_index000 :
    HoloNaturalRow directData (151 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 151 0 495 (sortPair 7 54) 1
  · change directData.holoMaps[151]!.pairNumbers[0]! = 495
    rw [holo_numbers_code151]
    decide
  · exact row_decode_of_list_query directData 495 (sortPair 7 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 54) 4 8 3 1 151
      masks007 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[151]!.signs[0]! = 1
    rw [holo_signs_code151]
    decide
  · exact Or.inl rfl

theorem holo_row_code151_index001 :
    HoloNaturalRow directData (151 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 151 1 1134 (sortPair 19 51) 1
  · change directData.holoMaps[151]!.pairNumbers[1]! = 1134
    rw [holo_numbers_code151]
    decide
  · exact row_decode_of_list_query directData 1134 (sortPair 19 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 51) 2 8 5 1 151
      masks019 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[151]!.signs[1]! = 1
    rw [holo_signs_code151]
    decide
  · exact Or.inl rfl

theorem holo_row_code151_index002 :
    HoloNaturalRow directData (151 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 151 2 1180 (sortPair 20 50) 1
  · change directData.holoMaps[151]!.pairNumbers[2]! = 1180
    rw [holo_numbers_code151]
    decide
  · exact row_decode_of_list_query directData 1180 (sortPair 20 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 50) 6 0 1 9 151
      masks020 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[151]!.signs[2]! = 1
    rw [holo_signs_code151]
    decide
  · exact Or.inl rfl

theorem holo_rows_code151 :
    ∀ i : Fin ((holoCoordinates directData).gram 151).dimension,
      HoloRowSound directData (151 : Fin 256) i := by
  apply holo_rows_of_natural directData 151 3 holo_dimension_code151
  intro j
  fin_cases j
  · exact holo_row_code151_index000
  · exact holo_row_code151_index001
  · exact holo_row_code151_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code151_index000 :
    MixedNaturalRow directData (151 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 151 0 523 (7,54) 1
  · change directData.mixedMaps[151]!.pairNumbers[0]! = 523
    rw [mixed_numbers_code151]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,54) 4 8 3 1 151
      masks007 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[151]!.signs[0]! = 1
    rw [mixed_signs_code151]
    decide
  · exact Or.inl rfl

theorem mixed_row_code151_index001 :
    MixedNaturalRow directData (151 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 151 1 1324 (19,51) 1
  · change directData.mixedMaps[151]!.pairNumbers[1]! = 1324
    rw [mixed_numbers_code151]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,51) 2 8 5 1 151
      masks019 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[151]!.signs[1]! = 1
    rw [mixed_signs_code151]
    decide
  · exact Or.inl rfl

theorem mixed_row_code151_index002 :
    MixedNaturalRow directData (151 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 151 2 1390 (20,50) 1
  · change directData.mixedMaps[151]!.pairNumbers[2]! = 1390
    rw [mixed_numbers_code151]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,50) 6 0 1 9 151
      masks020 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[151]!.signs[2]! = 1
    rw [mixed_signs_code151]
    decide
  · exact Or.inl rfl

theorem mixed_row_code151_index003 :
    MixedNaturalRow directData (151 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 151 3 3370 (50,20) 1
  · change directData.mixedMaps[151]!.pairNumbers[3]! = 3370
    rw [mixed_numbers_code151]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,20) 1 9 6 0 151
      masks050 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[151]!.signs[3]! = 1
    rw [mixed_signs_code151]
    decide
  · exact Or.inl rfl

theorem mixed_row_code151_index004 :
    MixedNaturalRow directData (151 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 151 4 3436 (51,19) 1
  · change directData.mixedMaps[151]!.pairNumbers[4]! = 3436
    rw [mixed_numbers_code151]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,19) 5 1 2 8 151
      masks051 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[151]!.signs[4]! = 1
    rw [mixed_signs_code151]
    decide
  · exact Or.inl rfl

theorem mixed_row_code151_index005 :
    MixedNaturalRow directData (151 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 151 5 3625 (54,7) 1
  · change directData.mixedMaps[151]!.pairNumbers[5]! = 3625
    rw [mixed_numbers_code151]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,7) 3 1 4 8 151
      masks054 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[151]!.signs[5]! = 1
    rw [mixed_signs_code151]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code151 :
    ∀ i : Fin ((mixedCoordinates directData).gram 151).dimension,
      MixedRowSound directData (151 : Fin 256) i := by
  apply mixed_rows_of_natural directData 151 6 mixed_dimension_code151
  intro j
  fin_cases j
  · exact mixed_row_code151_index000
  · exact mixed_row_code151_index001
  · exact mixed_row_code151_index002
  · exact mixed_row_code151_index003
  · exact mixed_row_code151_index004
  · exact mixed_row_code151_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
