/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart12.holo_row_code030_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code030_index000 :
    HoloNaturalRow directData (30 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 30 0 384 (sortPair 5 64) 1
  · change directData.holoMaps[30]!.pairNumbers[0]! = 384
    rw [holo_numbers_code030]
    decide
  · exact row_decode_of_list_query directData 384 (sortPair 5 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 64) 12 0 2 1 30
      masks005 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[30]!.signs[0]! = 1
    rw [holo_signs_code030]
    decide
  · exact Or.inl rfl

theorem holo_row_code030_index001 :
    HoloNaturalRow directData (30 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 30 1 1047 (sortPair 17 61) 1
  · change directData.holoMaps[30]!.pairNumbers[1]! = 1047
    rw [holo_numbers_code030]
    decide
  · exact row_decode_of_list_query directData 1047 (sortPair 17 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 61) 10 0 4 1 30
      masks017 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[30]!.signs[1]! = 1
    rw [holo_signs_code030]
    decide
  · exact Or.inl rfl

theorem holo_row_code030_index002 :
    HoloNaturalRow directData (30 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 30 2 1188 (sortPair 20 58) 1
  · change directData.holoMaps[30]!.pairNumbers[2]! = 1188
    rw [holo_numbers_code030]
    decide
  · exact row_decode_of_list_query directData 1188 (sortPair 20 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 58) 6 0 8 1 30
      masks020 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[30]!.signs[2]! = 1
    rw [holo_signs_code030]
    decide
  · exact Or.inl rfl

theorem holo_rows_code030 :
    ∀ i : Fin ((holoCoordinates directData).gram 30).dimension,
      HoloRowSound directData (30 : Fin 256) i := by
  apply holo_rows_of_natural directData 30 3 holo_dimension_code030
  intro j
  fin_cases j
  · exact holo_row_code030_index000
  · exact holo_row_code030_index001
  · exact holo_row_code030_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code030_index000 :
    MixedNaturalRow directData (30 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 30 0 399 (5,64) 1
  · change directData.mixedMaps[30]!.pairNumbers[0]! = 399
    rw [mixed_numbers_code030]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,64) 12 0 2 1 30
      masks005 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[30]!.signs[0]! = 1
    rw [mixed_signs_code030]
    decide
  · exact Or.inl rfl

theorem mixed_row_code030_index001 :
    MixedNaturalRow directData (30 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 30 1 1200 (17,61) 1
  · change directData.mixedMaps[30]!.pairNumbers[1]! = 1200
    rw [mixed_numbers_code030]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,61) 10 0 4 1 30
      masks017 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[30]!.signs[1]! = 1
    rw [mixed_signs_code030]
    decide
  · exact Or.inl rfl

theorem mixed_row_code030_index002 :
    MixedNaturalRow directData (30 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 30 2 1398 (20,58) 1
  · change directData.mixedMaps[30]!.pairNumbers[2]! = 1398
    rw [mixed_numbers_code030]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,58) 6 0 8 1 30
      masks020 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[30]!.signs[2]! = 1
    rw [mixed_signs_code030]
    decide
  · exact Or.inl rfl

theorem mixed_row_code030_index003 :
    MixedNaturalRow directData (30 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 30 3 3906 (58,20) 1
  · change directData.mixedMaps[30]!.pairNumbers[3]! = 3906
    rw [mixed_numbers_code030]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,20) 8 1 6 0 30
      masks058 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[30]!.signs[3]! = 1
    rw [mixed_signs_code030]
    decide
  · exact Or.inl rfl

theorem mixed_row_code030_index004 :
    MixedNaturalRow directData (30 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 30 4 4104 (61,17) 1
  · change directData.mixedMaps[30]!.pairNumbers[4]! = 4104
    rw [mixed_numbers_code030]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,17) 4 1 10 0 30
      masks061 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[30]!.signs[4]! = 1
    rw [mixed_signs_code030]
    decide
  · exact Or.inl rfl

theorem mixed_row_code030_index005 :
    MixedNaturalRow directData (30 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 30 5 4293 (64,5) 1
  · change directData.mixedMaps[30]!.pairNumbers[5]! = 4293
    rw [mixed_numbers_code030]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,5) 2 1 12 0 30
      masks064 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[30]!.signs[5]! = 1
    rw [mixed_signs_code030]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code030 :
    ∀ i : Fin ((mixedCoordinates directData).gram 30).dimension,
      MixedRowSound directData (30 : Fin 256) i := by
  apply mixed_rows_of_natural directData 30 6 mixed_dimension_code030
  intro j
  fin_cases j
  · exact mixed_row_code030_index000
  · exact mixed_row_code030_index001
  · exact mixed_row_code030_index002
  · exact mixed_row_code030_index003
  · exact mixed_row_code030_index004
  · exact mixed_row_code030_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
