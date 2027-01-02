/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart11.holo_row_code091_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code091_index000 :
    HoloNaturalRow directData (91 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 91 0 834 (sortPair 13 54) 1
  · change directData.holoMaps[91]!.pairNumbers[0]! = 834
    rw [holo_numbers_code091]
    decide
  · exact row_decode_of_list_query directData 834 (sortPair 13 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 54) 8 4 3 1 91
      masks013 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[91]!.signs[0]! = 1
    rw [holo_signs_code091]
    decide
  · exact Or.inl rfl

theorem holo_row_code091_index001 :
    HoloNaturalRow directData (91 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 91 1 1039 (sortPair 17 53) 1
  · change directData.holoMaps[91]!.pairNumbers[1]! = 1039
    rw [holo_numbers_code091]
    decide
  · exact row_decode_of_list_query directData 1039 (sortPair 17 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 53) 10 0 1 5 91
      masks017 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[91]!.signs[1]! = 1
    rw [holo_signs_code091]
    decide
  · exact Or.inl rfl

theorem holo_row_code091_index002 :
    HoloNaturalRow directData (91 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 91 2 1269 (sortPair 22 48) 1
  · change directData.holoMaps[91]!.pairNumbers[2]! = 1269
    rw [holo_numbers_code091]
    decide
  · exact row_decode_of_list_query directData 1269 (sortPair 22 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 48) 2 4 9 1 91
      masks022 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[91]!.signs[2]! = 1
    rw [holo_signs_code091]
    decide
  · exact Or.inl rfl

theorem holo_rows_code091 :
    ∀ i : Fin ((holoCoordinates directData).gram 91).dimension,
      HoloRowSound directData (91 : Fin 256) i := by
  apply holo_rows_of_natural directData 91 3 holo_dimension_code091
  intro j
  fin_cases j
  · exact holo_row_code091_index000
  · exact holo_row_code091_index001
  · exact holo_row_code091_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code091_index000 :
    MixedNaturalRow directData (91 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 91 0 925 (13,54) 1
  · change directData.mixedMaps[91]!.pairNumbers[0]! = 925
    rw [mixed_numbers_code091]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,54) 8 4 3 1 91
      masks013 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[91]!.signs[0]! = 1
    rw [mixed_signs_code091]
    decide
  · exact Or.inl rfl

theorem mixed_row_code091_index001 :
    MixedNaturalRow directData (91 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 91 1 1192 (17,53) 1
  · change directData.mixedMaps[91]!.pairNumbers[1]! = 1192
    rw [mixed_numbers_code091]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,53) 10 0 1 5 91
      masks017 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[91]!.signs[1]! = 1
    rw [mixed_signs_code091]
    decide
  · exact Or.inl rfl

theorem mixed_row_code091_index002 :
    MixedNaturalRow directData (91 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 91 2 1522 (22,48) 1
  · change directData.mixedMaps[91]!.pairNumbers[2]! = 1522
    rw [mixed_numbers_code091]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,48) 2 4 9 1 91
      masks022 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[91]!.signs[2]! = 1
    rw [mixed_signs_code091]
    decide
  · exact Or.inl rfl

theorem mixed_row_code091_index003 :
    MixedNaturalRow directData (91 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 91 3 3238 (48,22) 1
  · change directData.mixedMaps[91]!.pairNumbers[3]! = 3238
    rw [mixed_numbers_code091]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,22) 9 1 2 4 91
      masks048 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[91]!.signs[3]! = 1
    rw [mixed_signs_code091]
    decide
  · exact Or.inl rfl

theorem mixed_row_code091_index004 :
    MixedNaturalRow directData (91 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 91 4 3568 (53,17) 1
  · change directData.mixedMaps[91]!.pairNumbers[4]! = 3568
    rw [mixed_numbers_code091]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,17) 1 5 10 0 91
      masks053 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[91]!.signs[4]! = 1
    rw [mixed_signs_code091]
    decide
  · exact Or.inl rfl

theorem mixed_row_code091_index005 :
    MixedNaturalRow directData (91 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 91 5 3631 (54,13) 1
  · change directData.mixedMaps[91]!.pairNumbers[5]! = 3631
    rw [mixed_numbers_code091]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,13) 3 1 8 4 91
      masks054 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[91]!.signs[5]! = 1
    rw [mixed_signs_code091]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code091 :
    ∀ i : Fin ((mixedCoordinates directData).gram 91).dimension,
      MixedRowSound directData (91 : Fin 256) i := by
  apply mixed_rows_of_natural directData 91 6 mixed_dimension_code091
  intro j
  fin_cases j
  · exact mixed_row_code091_index000
  · exact mixed_row_code091_index001
  · exact mixed_row_code091_index002
  · exact mixed_row_code091_index003
  · exact mixed_row_code091_index004
  · exact mixed_row_code091_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
