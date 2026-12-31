/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart03.holo_row_code211_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code211_index000 :
    HoloNaturalRow directData (211 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 211 0 939 (sortPair 15 54) 1
  · change directData.holoMaps[211]!.pairNumbers[0]! = 939
    rw [holo_numbers_code211]
    decide
  · exact row_decode_of_list_query directData 939 (sortPair 15 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 54) 0 12 3 1 211
      masks015 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[211]!.signs[0]! = 1
    rw [holo_signs_code211]
    decide
  · exact Or.inl rfl

theorem holo_row_code211_index001 :
    HoloNaturalRow directData (211 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 211 1 1136 (sortPair 19 53) 1
  · change directData.holoMaps[211]!.pairNumbers[1]! = 1136
    rw [holo_numbers_code211]
    decide
  · exact row_decode_of_list_query directData 1136 (sortPair 19 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 53) 2 8 1 5 211
      masks019 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[211]!.signs[1]! = 1
    rw [holo_signs_code211]
    decide
  · exact Or.inl rfl

theorem holo_row_code211_index002 :
    HoloNaturalRow directData (211 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 211 2 1271 (sortPair 22 50) 1
  · change directData.holoMaps[211]!.pairNumbers[2]! = 1271
    rw [holo_numbers_code211]
    decide
  · exact row_decode_of_list_query directData 1271 (sortPair 22 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 50) 2 4 1 9 211
      masks022 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[211]!.signs[2]! = 1
    rw [holo_signs_code211]
    decide
  · exact Or.inl rfl

theorem holo_rows_code211 :
    ∀ i : Fin ((holoCoordinates directData).gram 211).dimension,
      HoloRowSound directData (211 : Fin 256) i := by
  apply holo_rows_of_natural directData 211 3 holo_dimension_code211
  intro j
  fin_cases j
  · exact holo_row_code211_index000
  · exact holo_row_code211_index001
  · exact holo_row_code211_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code211_index000 :
    MixedNaturalRow directData (211 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 211 0 1059 (15,54) 1
  · change directData.mixedMaps[211]!.pairNumbers[0]! = 1059
    rw [mixed_numbers_code211]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,54) 0 12 3 1 211
      masks015 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[211]!.signs[0]! = 1
    rw [mixed_signs_code211]
    decide
  · exact Or.inl rfl

theorem mixed_row_code211_index001 :
    MixedNaturalRow directData (211 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 211 1 1326 (19,53) 1
  · change directData.mixedMaps[211]!.pairNumbers[1]! = 1326
    rw [mixed_numbers_code211]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,53) 2 8 1 5 211
      masks019 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[211]!.signs[1]! = 1
    rw [mixed_signs_code211]
    decide
  · exact Or.inl rfl

theorem mixed_row_code211_index002 :
    MixedNaturalRow directData (211 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 211 2 1524 (22,50) 1
  · change directData.mixedMaps[211]!.pairNumbers[2]! = 1524
    rw [mixed_numbers_code211]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,50) 2 4 1 9 211
      masks022 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[211]!.signs[2]! = 1
    rw [mixed_signs_code211]
    decide
  · exact Or.inl rfl

theorem mixed_row_code211_index003 :
    MixedNaturalRow directData (211 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 211 3 3372 (50,22) 1
  · change directData.mixedMaps[211]!.pairNumbers[3]! = 3372
    rw [mixed_numbers_code211]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,22) 1 9 2 4 211
      masks050 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[211]!.signs[3]! = 1
    rw [mixed_signs_code211]
    decide
  · exact Or.inl rfl

theorem mixed_row_code211_index004 :
    MixedNaturalRow directData (211 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 211 4 3570 (53,19) 1
  · change directData.mixedMaps[211]!.pairNumbers[4]! = 3570
    rw [mixed_numbers_code211]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,19) 1 5 2 8 211
      masks053 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[211]!.signs[4]! = 1
    rw [mixed_signs_code211]
    decide
  · exact Or.inl rfl

theorem mixed_row_code211_index005 :
    MixedNaturalRow directData (211 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 211 5 3633 (54,15) 1
  · change directData.mixedMaps[211]!.pairNumbers[5]! = 3633
    rw [mixed_numbers_code211]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,15) 3 1 0 12 211
      masks054 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[211]!.signs[5]! = 1
    rw [mixed_signs_code211]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code211 :
    ∀ i : Fin ((mixedCoordinates directData).gram 211).dimension,
      MixedRowSound directData (211 : Fin 256) i := by
  apply mixed_rows_of_natural directData 211 6 mixed_dimension_code211
  intro j
  fin_cases j
  · exact mixed_row_code211_index000
  · exact mixed_row_code211_index001
  · exact mixed_row_code211_index002
  · exact mixed_row_code211_index003
  · exact mixed_row_code211_index004
  · exact mixed_row_code211_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
