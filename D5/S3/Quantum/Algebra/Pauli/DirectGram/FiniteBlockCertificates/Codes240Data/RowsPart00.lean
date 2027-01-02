/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart00.holo_row_code240_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code240_index000 :
    HoloNaturalRow directData (240 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 240 0 951 (sortPair 15 66) 1
  · change directData.holoMaps[240]!.pairNumbers[0]! = 951
    rw [holo_numbers_code240]
    decide
  · exact row_decode_of_list_query directData 951 (sortPair 15 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 66) 0 12 0 3 240
      masks015 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[240]!.signs[0]! = 1
    rw [holo_signs_code240]
    decide
  · exact Or.inl rfl

theorem holo_row_code240_index001 :
    HoloNaturalRow directData (240 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 240 1 1713 (sortPair 33 63) 1
  · change directData.holoMaps[240]!.pairNumbers[1]! = 1713
    rw [holo_numbers_code240]
    decide
  · exact row_decode_of_list_query directData 1713 (sortPair 33 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 63) 0 10 0 5 240
      masks033 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[240]!.signs[1]! = 1
    rw [holo_signs_code240]
    decide
  · exact Or.inl rfl

theorem holo_row_code240_index002 :
    HoloNaturalRow directData (240 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 240 2 1806 (sortPair 36 60) 1
  · change directData.holoMaps[240]!.pairNumbers[2]! = 1806
    rw [holo_numbers_code240]
    decide
  · exact row_decode_of_list_query directData 1806 (sortPair 36 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 60) 0 6 0 9 240
      masks036 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[240]!.signs[2]! = 1
    rw [holo_signs_code240]
    decide
  · exact Or.inl rfl

theorem holo_rows_code240 :
    ∀ i : Fin ((holoCoordinates directData).gram 240).dimension,
      HoloRowSound directData (240 : Fin 256) i := by
  apply holo_rows_of_natural directData 240 3 holo_dimension_code240
  intro j
  fin_cases j
  · exact holo_row_code240_index000
  · exact holo_row_code240_index001
  · exact holo_row_code240_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code240_index000 :
    MixedNaturalRow directData (240 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 240 0 1071 (15,66) 1
  · change directData.mixedMaps[240]!.pairNumbers[0]! = 1071
    rw [mixed_numbers_code240]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,66) 0 12 0 3 240
      masks015 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[240]!.signs[0]! = 1
    rw [mixed_signs_code240]
    decide
  · exact Or.inl rfl

theorem mixed_row_code240_index001 :
    MixedNaturalRow directData (240 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 240 1 2274 (33,63) 1
  · change directData.mixedMaps[240]!.pairNumbers[1]! = 2274
    rw [mixed_numbers_code240]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,63) 0 10 0 5 240
      masks033 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[240]!.signs[1]! = 1
    rw [mixed_signs_code240]
    decide
  · exact Or.inl rfl

theorem mixed_row_code240_index002 :
    MixedNaturalRow directData (240 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 240 2 2472 (36,60) 1
  · change directData.mixedMaps[240]!.pairNumbers[2]! = 2472
    rw [mixed_numbers_code240]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,60) 0 6 0 9 240
      masks036 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[240]!.signs[2]! = 1
    rw [mixed_signs_code240]
    decide
  · exact Or.inl rfl

theorem mixed_row_code240_index003 :
    MixedNaturalRow directData (240 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 240 3 4056 (60,36) 1
  · change directData.mixedMaps[240]!.pairNumbers[3]! = 4056
    rw [mixed_numbers_code240]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,36) 0 9 0 6 240
      masks060 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[240]!.signs[3]! = 1
    rw [mixed_signs_code240]
    decide
  · exact Or.inl rfl

theorem mixed_row_code240_index004 :
    MixedNaturalRow directData (240 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 240 4 4254 (63,33) 1
  · change directData.mixedMaps[240]!.pairNumbers[4]! = 4254
    rw [mixed_numbers_code240]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,33) 0 5 0 10 240
      masks063 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[240]!.signs[4]! = 1
    rw [mixed_signs_code240]
    decide
  · exact Or.inl rfl

theorem mixed_row_code240_index005 :
    MixedNaturalRow directData (240 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 240 5 4437 (66,15) 1
  · change directData.mixedMaps[240]!.pairNumbers[5]! = 4437
    rw [mixed_numbers_code240]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,15) 0 3 0 12 240
      masks066 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[240]!.signs[5]! = 1
    rw [mixed_signs_code240]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code240 :
    ∀ i : Fin ((mixedCoordinates directData).gram 240).dimension,
      MixedRowSound directData (240 : Fin 256) i := by
  apply mixed_rows_of_natural directData 240 6 mixed_dimension_code240
  intro j
  fin_cases j
  · exact mixed_row_code240_index000
  · exact mixed_row_code240_index001
  · exact mixed_row_code240_index002
  · exact mixed_row_code240_index003
  · exact mixed_row_code240_index004
  · exact mixed_row_code240_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
