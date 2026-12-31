/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart12.holo_row_code060_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code060_index000 :
    HoloNaturalRow directData (60 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 60 0 386 (sortPair 5 66) 1
  · change directData.holoMaps[60]!.pairNumbers[0]! = 386
    rw [holo_numbers_code060]
    decide
  · exact row_decode_of_list_query directData 386 (sortPair 5 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 66) 12 0 0 3 60
      masks005 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[60]!.signs[0]! = 1
    rw [holo_signs_code060]
    decide
  · exact Or.inl rfl

theorem holo_row_code060_index001 :
    HoloNaturalRow directData (60 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 60 1 1642 (sortPair 31 61) 1
  · change directData.holoMaps[60]!.pairNumbers[1]! = 1642
    rw [holo_numbers_code060]
    decide
  · exact row_decode_of_list_query directData 1642 (sortPair 31 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 61) 8 2 4 1 60
      masks031 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[60]!.signs[1]! = 1
    rw [holo_signs_code060]
    decide
  · exact Or.inl rfl

theorem holo_row_code060_index002 :
    HoloNaturalRow directData (60 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 60 2 1741 (sortPair 34 58) 1
  · change directData.holoMaps[60]!.pairNumbers[2]! = 1741
    rw [holo_numbers_code060]
    decide
  · exact row_decode_of_list_query directData 1741 (sortPair 34 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 58) 4 2 8 1 60
      masks034 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[60]!.signs[2]! = 1
    rw [holo_signs_code060]
    decide
  · exact Or.inl rfl

theorem holo_rows_code060 :
    ∀ i : Fin ((holoCoordinates directData).gram 60).dimension,
      HoloRowSound directData (60 : Fin 256) i := by
  apply holo_rows_of_natural directData 60 3 holo_dimension_code060
  intro j
  fin_cases j
  · exact holo_row_code060_index000
  · exact holo_row_code060_index001
  · exact holo_row_code060_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code060_index000 :
    MixedNaturalRow directData (60 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 60 0 401 (5,66) 1
  · change directData.mixedMaps[60]!.pairNumbers[0]! = 401
    rw [mixed_numbers_code060]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,66) 12 0 0 3 60
      masks005 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[60]!.signs[0]! = 1
    rw [mixed_signs_code060]
    decide
  · exact Or.inl rfl

theorem mixed_row_code060_index001 :
    MixedNaturalRow directData (60 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 60 1 2138 (31,61) 1
  · change directData.mixedMaps[60]!.pairNumbers[1]! = 2138
    rw [mixed_numbers_code060]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,61) 8 2 4 1 60
      masks031 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[60]!.signs[1]! = 1
    rw [mixed_signs_code060]
    decide
  · exact Or.inl rfl

theorem mixed_row_code060_index002 :
    MixedNaturalRow directData (60 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 60 2 2336 (34,58) 1
  · change directData.mixedMaps[60]!.pairNumbers[2]! = 2336
    rw [mixed_numbers_code060]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,58) 4 2 8 1 60
      masks034 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[60]!.signs[2]! = 1
    rw [mixed_signs_code060]
    decide
  · exact Or.inl rfl

theorem mixed_row_code060_index003 :
    MixedNaturalRow directData (60 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 60 3 3920 (58,34) 1
  · change directData.mixedMaps[60]!.pairNumbers[3]! = 3920
    rw [mixed_numbers_code060]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,34) 8 1 4 2 60
      masks058 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[60]!.signs[3]! = 1
    rw [mixed_signs_code060]
    decide
  · exact Or.inl rfl

theorem mixed_row_code060_index004 :
    MixedNaturalRow directData (60 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 60 4 4118 (61,31) 1
  · change directData.mixedMaps[60]!.pairNumbers[4]! = 4118
    rw [mixed_numbers_code060]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,31) 4 1 8 2 60
      masks061 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[60]!.signs[4]! = 1
    rw [mixed_signs_code060]
    decide
  · exact Or.inl rfl

theorem mixed_row_code060_index005 :
    MixedNaturalRow directData (60 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 60 5 4427 (66,5) 1
  · change directData.mixedMaps[60]!.pairNumbers[5]! = 4427
    rw [mixed_numbers_code060]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,5) 0 3 12 0 60
      masks066 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[60]!.signs[5]! = 1
    rw [mixed_signs_code060]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code060 :
    ∀ i : Fin ((mixedCoordinates directData).gram 60).dimension,
      MixedRowSound directData (60 : Fin 256) i := by
  apply mixed_rows_of_natural directData 60 6 mixed_dimension_code060
  intro j
  fin_cases j
  · exact mixed_row_code060_index000
  · exact mixed_row_code060_index001
  · exact mixed_row_code060_index002
  · exact mixed_row_code060_index003
  · exact mixed_row_code060_index004
  · exact mixed_row_code060_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
