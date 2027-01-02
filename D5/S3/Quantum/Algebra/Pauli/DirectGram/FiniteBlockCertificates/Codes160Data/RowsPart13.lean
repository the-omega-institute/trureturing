/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart13.holo_row_code173_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code173_index000 :
    HoloNaturalRow directData (173 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 173 0 427 (sortPair 6 46) 1
  · change directData.holoMaps[173]!.pairNumbers[0]! = 427
    rw [holo_numbers_code173]
    decide
  · exact row_decode_of_list_query directData 427 (sortPair 6 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 46) 12 8 1 2 173
      masks006 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[173]!.signs[0]! = 1
    rw [holo_signs_code173]
    decide
  · exact Or.inl rfl

theorem holo_row_code173_index001 :
    HoloNaturalRow directData (173 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 173 1 1657 (sortPair 32 41) 1
  · change directData.holoMaps[173]!.pairNumbers[1]! = 1657
    rw [holo_numbers_code173]
    decide
  · exact row_decode_of_list_query directData 1657 (sortPair 32 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 41) 8 10 5 0 173
      masks032 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[173]!.signs[1]! = 1
    rw [holo_signs_code173]
    decide
  · exact Or.inl rfl

theorem holo_row_code173_index002 :
    HoloNaturalRow directData (173 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 173 2 1722 (sortPair 34 39) 1
  · change directData.holoMaps[173]!.pairNumbers[2]! = 1722
    rw [holo_numbers_code173]
    decide
  · exact row_decode_of_list_query directData 1722 (sortPair 34 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 39) 4 2 9 8 173
      masks034 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[173]!.signs[2]! = 1
    rw [holo_signs_code173]
    decide
  · exact Or.inl rfl

theorem holo_rows_code173 :
    ∀ i : Fin ((holoCoordinates directData).gram 173).dimension,
      HoloRowSound directData (173 : Fin 256) i := by
  apply holo_rows_of_natural directData 173 3 holo_dimension_code173
  intro j
  fin_cases j
  · exact holo_row_code173_index000
  · exact holo_row_code173_index001
  · exact holo_row_code173_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code173_index000 :
    MixedNaturalRow directData (173 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 173 0 448 (6,46) 1
  · change directData.mixedMaps[173]!.pairNumbers[0]! = 448
    rw [mixed_numbers_code173]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,46) 12 8 1 2 173
      masks006 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[173]!.signs[0]! = 1
    rw [mixed_signs_code173]
    decide
  · exact Or.inl rfl

theorem mixed_row_code173_index001 :
    MixedNaturalRow directData (173 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 173 1 2185 (32,41) 1
  · change directData.mixedMaps[173]!.pairNumbers[1]! = 2185
    rw [mixed_numbers_code173]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,41) 8 10 5 0 173
      masks032 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[173]!.signs[1]! = 1
    rw [mixed_signs_code173]
    decide
  · exact Or.inl rfl

theorem mixed_row_code173_index002 :
    MixedNaturalRow directData (173 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 173 2 2317 (34,39) 1
  · change directData.mixedMaps[173]!.pairNumbers[2]! = 2317
    rw [mixed_numbers_code173]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,39) 4 2 9 8 173
      masks034 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[173]!.signs[2]! = 1
    rw [mixed_signs_code173]
    decide
  · exact Or.inl rfl

theorem mixed_row_code173_index003 :
    MixedNaturalRow directData (173 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 173 3 2647 (39,34) 1
  · change directData.mixedMaps[173]!.pairNumbers[3]! = 2647
    rw [mixed_numbers_code173]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,34) 9 8 4 2 173
      masks039 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[173]!.signs[3]! = 1
    rw [mixed_signs_code173]
    decide
  · exact Or.inl rfl

theorem mixed_row_code173_index004 :
    MixedNaturalRow directData (173 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 173 4 2779 (41,32) 1
  · change directData.mixedMaps[173]!.pairNumbers[4]! = 2779
    rw [mixed_numbers_code173]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,32) 5 0 8 10 173
      masks041 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[173]!.signs[4]! = 1
    rw [mixed_signs_code173]
    decide
  · exact Or.inl rfl

theorem mixed_row_code173_index005 :
    MixedNaturalRow directData (173 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 173 5 3088 (46,6) 1
  · change directData.mixedMaps[173]!.pairNumbers[5]! = 3088
    rw [mixed_numbers_code173]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,6) 1 2 12 8 173
      masks046 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[173]!.signs[5]! = 1
    rw [mixed_signs_code173]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code173 :
    ∀ i : Fin ((mixedCoordinates directData).gram 173).dimension,
      MixedRowSound directData (173 : Fin 256) i := by
  apply mixed_rows_of_natural directData 173 6 mixed_dimension_code173
  intro j
  fin_cases j
  · exact mixed_row_code173_index000
  · exact mixed_row_code173_index001
  · exact mixed_row_code173_index002
  · exact mixed_row_code173_index003
  · exact mixed_row_code173_index004
  · exact mixed_row_code173_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
