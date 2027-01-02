/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart15.holo_row_code175_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code175_index000 :
    HoloNaturalRow directData (175 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 175 0 426 (sortPair 6 45) 1
  · change directData.holoMaps[175]!.pairNumbers[0]! = 426
    rw [holo_numbers_code175]
    decide
  · exact row_decode_of_list_query directData 426 (sortPair 6 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 45) 12 8 3 2 175
      masks006 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[175]!.signs[0]! = 1
    rw [holo_signs_code175]
    decide
  · exact Or.inl rfl

theorem holo_row_code175_index001 :
    HoloNaturalRow directData (175 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 175 1 1391 (sortPair 25 41) 1
  · change directData.holoMaps[175]!.pairNumbers[1]! = 1391
    rw [holo_numbers_code175]
    decide
  · exact row_decode_of_list_query directData 1391 (sortPair 25 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 41) 10 10 5 0 175
      masks025 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[175]!.signs[1]! = 1
    rw [holo_signs_code175]
    decide
  · exact Or.inl rfl

theorem holo_row_code175_index002 :
    HoloNaturalRow directData (175 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 175 2 1470 (sortPair 27 39) 1
  · change directData.holoMaps[175]!.pairNumbers[2]! = 1470
    rw [holo_numbers_code175]
    decide
  · exact row_decode_of_list_query directData 1470 (sortPair 27 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 39) 6 2 9 8 175
      masks027 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[175]!.signs[2]! = 1
    rw [holo_signs_code175]
    decide
  · exact Or.inl rfl

theorem holo_rows_code175 :
    ∀ i : Fin ((holoCoordinates directData).gram 175).dimension,
      HoloRowSound directData (175 : Fin 256) i := by
  apply holo_rows_of_natural directData 175 3 holo_dimension_code175
  intro j
  fin_cases j
  · exact holo_row_code175_index000
  · exact holo_row_code175_index001
  · exact holo_row_code175_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code175_index000 :
    MixedNaturalRow directData (175 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 175 0 447 (6,45) 1
  · change directData.mixedMaps[175]!.pairNumbers[0]! = 447
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,45) 12 8 3 2 175
      masks006 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[0]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index001 :
    MixedNaturalRow directData (175 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 175 1 1716 (25,41) 1
  · change directData.mixedMaps[175]!.pairNumbers[1]! = 1716
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,41) 10 10 5 0 175
      masks025 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[1]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index002 :
    MixedNaturalRow directData (175 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 175 2 1848 (27,39) 1
  · change directData.mixedMaps[175]!.pairNumbers[2]! = 1848
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,39) 6 2 9 8 175
      masks027 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[2]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index003 :
    MixedNaturalRow directData (175 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 175 3 2640 (39,27) 1
  · change directData.mixedMaps[175]!.pairNumbers[3]! = 2640
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,27) 9 8 6 2 175
      masks039 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[3]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index004 :
    MixedNaturalRow directData (175 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 175 4 2772 (41,25) 1
  · change directData.mixedMaps[175]!.pairNumbers[4]! = 2772
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,25) 5 0 10 10 175
      masks041 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[4]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index005 :
    MixedNaturalRow directData (175 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 175 5 3021 (45,6) 1
  · change directData.mixedMaps[175]!.pairNumbers[5]! = 3021
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,6) 3 2 12 8 175
      masks045 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[5]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code175 :
    ∀ i : Fin ((mixedCoordinates directData).gram 175).dimension,
      MixedRowSound directData (175 : Fin 256) i := by
  apply mixed_rows_of_natural directData 175 6 mixed_dimension_code175
  intro j
  fin_cases j
  · exact mixed_row_code175_index000
  · exact mixed_row_code175_index001
  · exact mixed_row_code175_index002
  · exact mixed_row_code175_index003
  · exact mixed_row_code175_index004
  · exact mixed_row_code175_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
