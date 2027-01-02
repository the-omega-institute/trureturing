/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart15.holo_row_code159_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code159_index000 :
    HoloNaturalRow directData (159 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 159 0 435 (sortPair 6 54) 1
  · change directData.holoMaps[159]!.pairNumbers[0]! = 435
    rw [holo_numbers_code159]
    decide
  · exact row_decode_of_list_query directData 435 (sortPair 6 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 54) 12 8 3 1 159
      masks006 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[159]!.signs[0]! = 1
    rw [holo_signs_code159]
    decide
  · exact Or.inl rfl

theorem holo_row_code159_index001 :
    HoloNaturalRow directData (159 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 159 1 1086 (sortPair 18 51) 1
  · change directData.holoMaps[159]!.pairNumbers[1]! = 1086
    rw [holo_numbers_code159]
    decide
  · exact row_decode_of_list_query directData 1086 (sortPair 18 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 51) 10 8 5 1 159
      masks018 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[159]!.signs[1]! = 1
    rw [holo_signs_code159]
    decide
  · exact Or.inl rfl

theorem holo_row_code159_index002 :
    HoloNaturalRow directData (159 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 159 2 1179 (sortPair 20 49) 1
  · change directData.holoMaps[159]!.pairNumbers[2]! = 1179
    rw [holo_numbers_code159]
    decide
  · exact row_decode_of_list_query directData 1179 (sortPair 20 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 49) 6 0 9 9 159
      masks020 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[159]!.signs[2]! = 1
    rw [holo_signs_code159]
    decide
  · exact Or.inl rfl

theorem holo_rows_code159 :
    ∀ i : Fin ((holoCoordinates directData).gram 159).dimension,
      HoloRowSound directData (159 : Fin 256) i := by
  apply holo_rows_of_natural directData 159 3 holo_dimension_code159
  intro j
  fin_cases j
  · exact holo_row_code159_index000
  · exact holo_row_code159_index001
  · exact holo_row_code159_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code159_index000 :
    MixedNaturalRow directData (159 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 159 0 456 (6,54) 1
  · change directData.mixedMaps[159]!.pairNumbers[0]! = 456
    rw [mixed_numbers_code159]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,54) 12 8 3 1 159
      masks006 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[159]!.signs[0]! = 1
    rw [mixed_signs_code159]
    decide
  · exact Or.inl rfl

theorem mixed_row_code159_index001 :
    MixedNaturalRow directData (159 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 159 1 1257 (18,51) 1
  · change directData.mixedMaps[159]!.pairNumbers[1]! = 1257
    rw [mixed_numbers_code159]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,51) 10 8 5 1 159
      masks018 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[159]!.signs[1]! = 1
    rw [mixed_signs_code159]
    decide
  · exact Or.inl rfl

theorem mixed_row_code159_index002 :
    MixedNaturalRow directData (159 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 159 2 1389 (20,49) 1
  · change directData.mixedMaps[159]!.pairNumbers[2]! = 1389
    rw [mixed_numbers_code159]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,49) 6 0 9 9 159
      masks020 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[159]!.signs[2]! = 1
    rw [mixed_signs_code159]
    decide
  · exact Or.inl rfl

theorem mixed_row_code159_index003 :
    MixedNaturalRow directData (159 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 159 3 3303 (49,20) 1
  · change directData.mixedMaps[159]!.pairNumbers[3]! = 3303
    rw [mixed_numbers_code159]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,20) 9 9 6 0 159
      masks049 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[159]!.signs[3]! = 1
    rw [mixed_signs_code159]
    decide
  · exact Or.inl rfl

theorem mixed_row_code159_index004 :
    MixedNaturalRow directData (159 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 159 4 3435 (51,18) 1
  · change directData.mixedMaps[159]!.pairNumbers[4]! = 3435
    rw [mixed_numbers_code159]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,18) 5 1 10 8 159
      masks051 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[159]!.signs[4]! = 1
    rw [mixed_signs_code159]
    decide
  · exact Or.inl rfl

theorem mixed_row_code159_index005 :
    MixedNaturalRow directData (159 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 159 5 3624 (54,6) 1
  · change directData.mixedMaps[159]!.pairNumbers[5]! = 3624
    rw [mixed_numbers_code159]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,6) 3 1 12 8 159
      masks054 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[159]!.signs[5]! = 1
    rw [mixed_signs_code159]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code159 :
    ∀ i : Fin ((mixedCoordinates directData).gram 159).dimension,
      MixedRowSound directData (159 : Fin 256) i := by
  apply mixed_rows_of_natural directData 159 6 mixed_dimension_code159
  intro j
  fin_cases j
  · exact mixed_row_code159_index000
  · exact mixed_row_code159_index001
  · exact mixed_row_code159_index002
  · exact mixed_row_code159_index003
  · exact mixed_row_code159_index004
  · exact mixed_row_code159_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
