/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart14.holo_row_code158_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code158_index000 :
    HoloNaturalRow directData (158 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 158 0 445 (sortPair 6 64) 1
  · change directData.holoMaps[158]!.pairNumbers[0]! = 445
    rw [holo_numbers_code158]
    decide
  · exact row_decode_of_list_query directData 445 (sortPair 6 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 64) 12 8 2 1 158
      masks006 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[158]!.signs[0]! = 1
    rw [holo_signs_code158]
    decide
  · exact Or.inl rfl

theorem holo_row_code158_index001 :
    HoloNaturalRow directData (158 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 158 1 1096 (sortPair 18 61) 1
  · change directData.holoMaps[158]!.pairNumbers[1]! = 1096
    rw [holo_numbers_code158]
    decide
  · exact row_decode_of_list_query directData 1096 (sortPair 18 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 61) 10 8 4 1 158
      masks018 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[158]!.signs[1]! = 1
    rw [holo_signs_code158]
    decide
  · exact Or.inl rfl

theorem holo_row_code158_index002 :
    HoloNaturalRow directData (158 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 158 2 1189 (sortPair 20 59) 1
  · change directData.holoMaps[158]!.pairNumbers[2]! = 1189
    rw [holo_numbers_code158]
    decide
  · exact row_decode_of_list_query directData 1189 (sortPair 20 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 59) 6 0 8 9 158
      masks020 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[158]!.signs[2]! = 1
    rw [holo_signs_code158]
    decide
  · exact Or.inl rfl

theorem holo_rows_code158 :
    ∀ i : Fin ((holoCoordinates directData).gram 158).dimension,
      HoloRowSound directData (158 : Fin 256) i := by
  apply holo_rows_of_natural directData 158 3 holo_dimension_code158
  intro j
  fin_cases j
  · exact holo_row_code158_index000
  · exact holo_row_code158_index001
  · exact holo_row_code158_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code158_index000 :
    MixedNaturalRow directData (158 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 158 0 466 (6,64) 1
  · change directData.mixedMaps[158]!.pairNumbers[0]! = 466
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,64) 12 8 2 1 158
      masks006 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[0]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index001 :
    MixedNaturalRow directData (158 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 158 1 1267 (18,61) 1
  · change directData.mixedMaps[158]!.pairNumbers[1]! = 1267
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,61) 10 8 4 1 158
      masks018 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[1]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index002 :
    MixedNaturalRow directData (158 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 158 2 1399 (20,59) 1
  · change directData.mixedMaps[158]!.pairNumbers[2]! = 1399
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,59) 6 0 8 9 158
      masks020 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[2]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index003 :
    MixedNaturalRow directData (158 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 158 3 3973 (59,20) 1
  · change directData.mixedMaps[158]!.pairNumbers[3]! = 3973
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,20) 8 9 6 0 158
      masks059 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[3]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index004 :
    MixedNaturalRow directData (158 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 158 4 4105 (61,18) 1
  · change directData.mixedMaps[158]!.pairNumbers[4]! = 4105
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,18) 4 1 10 8 158
      masks061 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[4]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index005 :
    MixedNaturalRow directData (158 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 158 5 4294 (64,6) 1
  · change directData.mixedMaps[158]!.pairNumbers[5]! = 4294
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,6) 2 1 12 8 158
      masks064 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[5]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code158 :
    ∀ i : Fin ((mixedCoordinates directData).gram 158).dimension,
      MixedRowSound directData (158 : Fin 256) i := by
  apply mixed_rows_of_natural directData 158 6 mixed_dimension_code158
  intro j
  fin_cases j
  · exact mixed_row_code158_index000
  · exact mixed_row_code158_index001
  · exact mixed_row_code158_index002
  · exact mixed_row_code158_index003
  · exact mixed_row_code158_index004
  · exact mixed_row_code158_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
