/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart06.holo_row_code214_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code214_index000 :
    HoloNaturalRow directData (214 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 214 0 735 (sortPair 11 64) 1
  · change directData.holoMaps[214]!.pairNumbers[0]! = 735
    rw [holo_numbers_code214]
    decide
  · exact row_decode_of_list_query directData 735 (sortPair 11 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 64) 4 12 2 1 214
      masks011 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[214]!.signs[0]! = 1
    rw [holo_signs_code214]
    decide
  · exact Or.inl rfl

theorem holo_row_code214_index001 :
    HoloNaturalRow directData (214 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 214 1 1145 (sortPair 19 62) 1
  · change directData.holoMaps[214]!.pairNumbers[1]! = 1145
    rw [holo_numbers_code214]
    decide
  · exact row_decode_of_list_query directData 1145 (sortPair 19 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 62) 2 8 4 5 214
      masks019 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[214]!.signs[1]! = 1
    rw [holo_signs_code214]
    decide
  · exact Or.inl rfl

theorem holo_row_code214_index002 :
    HoloNaturalRow directData (214 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 214 2 1236 (sortPair 21 60) 1
  · change directData.holoMaps[214]!.pairNumbers[2]! = 1236
    rw [holo_numbers_code214]
    decide
  · exact row_decode_of_list_query directData 1236 (sortPair 21 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 60) 6 4 0 9 214
      masks021 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[214]!.signs[2]! = 1
    rw [holo_signs_code214]
    decide
  · exact Or.inl rfl

theorem holo_rows_code214 :
    ∀ i : Fin ((holoCoordinates directData).gram 214).dimension,
      HoloRowSound directData (214 : Fin 256) i := by
  apply holo_rows_of_natural directData 214 3 holo_dimension_code214
  intro j
  fin_cases j
  · exact holo_row_code214_index000
  · exact holo_row_code214_index001
  · exact holo_row_code214_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code214_index000 :
    MixedNaturalRow directData (214 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 214 0 801 (11,64) 1
  · change directData.mixedMaps[214]!.pairNumbers[0]! = 801
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,64) 4 12 2 1 214
      masks011 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[0]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index001 :
    MixedNaturalRow directData (214 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 214 1 1335 (19,62) 1
  · change directData.mixedMaps[214]!.pairNumbers[1]! = 1335
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,62) 2 8 4 5 214
      masks019 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[1]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index002 :
    MixedNaturalRow directData (214 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 214 2 1467 (21,60) 1
  · change directData.mixedMaps[214]!.pairNumbers[2]! = 1467
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,60) 6 4 0 9 214
      masks021 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[2]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index003 :
    MixedNaturalRow directData (214 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 214 3 4041 (60,21) 1
  · change directData.mixedMaps[214]!.pairNumbers[3]! = 4041
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,21) 0 9 6 4 214
      masks060 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[3]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index004 :
    MixedNaturalRow directData (214 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 214 4 4173 (62,19) 1
  · change directData.mixedMaps[214]!.pairNumbers[4]! = 4173
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,19) 4 5 2 8 214
      masks062 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[4]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index005 :
    MixedNaturalRow directData (214 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 214 5 4299 (64,11) 1
  · change directData.mixedMaps[214]!.pairNumbers[5]! = 4299
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,11) 2 1 4 12 214
      masks064 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[5]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code214 :
    ∀ i : Fin ((mixedCoordinates directData).gram 214).dimension,
      MixedRowSound directData (214 : Fin 256) i := by
  apply mixed_rows_of_natural directData 214 6 mixed_dimension_code214
  intro j
  fin_cases j
  · exact mixed_row_code214_index000
  · exact mixed_row_code214_index001
  · exact mixed_row_code214_index002
  · exact mixed_row_code214_index003
  · exact mixed_row_code214_index004
  · exact mixed_row_code214_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
