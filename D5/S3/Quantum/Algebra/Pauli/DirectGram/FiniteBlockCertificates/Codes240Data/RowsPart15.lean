/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart15.holo_row_code255_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code255_index000 :
    HoloNaturalRow directData (255 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 255 0 670 (sortPair 10 55) 1
  · change directData.holoMaps[255]!.pairNumbers[0]! = 670
    rw [holo_numbers_code255]
    decide
  · exact row_decode_of_list_query directData 670 (sortPair 10 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 55) 12 12 3 3 255
      masks010 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[255]!.signs[0]! = 1
    rw [holo_signs_code255]
    decide
  · exact Or.inl rfl

theorem holo_row_code255_index001 :
    HoloNaturalRow directData (255 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 255 1 1402 (sortPair 25 52) 1
  · change directData.holoMaps[255]!.pairNumbers[1]! = 1402
    rw [holo_numbers_code255]
    decide
  · exact row_decode_of_list_query directData 1402 (sortPair 25 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 52) 10 10 5 5 255
      masks025 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[255]!.signs[1]! = 1
    rw [holo_signs_code255]
    decide
  · exact Or.inl rfl

theorem holo_row_code255_index002 :
    HoloNaturalRow directData (255 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 255 2 1519 (sortPair 28 49) 1
  · change directData.holoMaps[255]!.pairNumbers[2]! = 1519
    rw [holo_numbers_code255]
    decide
  · exact row_decode_of_list_query directData 1519 (sortPair 28 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 49) 6 6 9 9 255
      masks028 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[255]!.signs[2]! = 1
    rw [holo_signs_code255]
    decide
  · exact Or.inl rfl

theorem holo_rows_code255 :
    ∀ i : Fin ((holoCoordinates directData).gram 255).dimension,
      HoloRowSound directData (255 : Fin 256) i := by
  apply holo_rows_of_natural directData 255 3 holo_dimension_code255
  intro j
  fin_cases j
  · exact holo_row_code255_index000
  · exact holo_row_code255_index001
  · exact holo_row_code255_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code255_index000 :
    MixedNaturalRow directData (255 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 255 0 725 (10,55) 1
  · change directData.mixedMaps[255]!.pairNumbers[0]! = 725
    rw [mixed_numbers_code255]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,55) 12 12 3 3 255
      masks010 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[255]!.signs[0]! = 1
    rw [mixed_signs_code255]
    decide
  · exact Or.inl rfl

theorem mixed_row_code255_index001 :
    MixedNaturalRow directData (255 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 255 1 1727 (25,52) 1
  · change directData.mixedMaps[255]!.pairNumbers[1]! = 1727
    rw [mixed_numbers_code255]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,52) 10 10 5 5 255
      masks025 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[255]!.signs[1]! = 1
    rw [mixed_signs_code255]
    decide
  · exact Or.inl rfl

theorem mixed_row_code255_index002 :
    MixedNaturalRow directData (255 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 255 2 1925 (28,49) 1
  · change directData.mixedMaps[255]!.pairNumbers[2]! = 1925
    rw [mixed_numbers_code255]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,49) 6 6 9 9 255
      masks028 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[255]!.signs[2]! = 1
    rw [mixed_signs_code255]
    decide
  · exact Or.inl rfl

theorem mixed_row_code255_index003 :
    MixedNaturalRow directData (255 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 255 3 3311 (49,28) 1
  · change directData.mixedMaps[255]!.pairNumbers[3]! = 3311
    rw [mixed_numbers_code255]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,28) 9 9 6 6 255
      masks049 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[255]!.signs[3]! = 1
    rw [mixed_signs_code255]
    decide
  · exact Or.inl rfl

theorem mixed_row_code255_index004 :
    MixedNaturalRow directData (255 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 255 4 3509 (52,25) 1
  · change directData.mixedMaps[255]!.pairNumbers[4]! = 3509
    rw [mixed_numbers_code255]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,25) 5 5 10 10 255
      masks052 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[255]!.signs[4]! = 1
    rw [mixed_signs_code255]
    decide
  · exact Or.inl rfl

theorem mixed_row_code255_index005 :
    MixedNaturalRow directData (255 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 255 5 3695 (55,10) 1
  · change directData.mixedMaps[255]!.pairNumbers[5]! = 3695
    rw [mixed_numbers_code255]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,10) 3 3 12 12 255
      masks055 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[255]!.signs[5]! = 1
    rw [mixed_signs_code255]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code255 :
    ∀ i : Fin ((mixedCoordinates directData).gram 255).dimension,
      MixedRowSound directData (255 : Fin 256) i := by
  apply mixed_rows_of_natural directData 255 6 mixed_dimension_code255
  intro j
  fin_cases j
  · exact mixed_row_code255_index000
  · exact mixed_row_code255_index001
  · exact mixed_row_code255_index002
  · exact mixed_row_code255_index003
  · exact mixed_row_code255_index004
  · exact mixed_row_code255_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
