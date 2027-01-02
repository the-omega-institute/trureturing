/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart12.holo_row_code252_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code252_index000 :
    HoloNaturalRow directData (252 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 252 0 681 (sortPair 10 66) 1
  · change directData.holoMaps[252]!.pairNumbers[0]! = 681
    rw [holo_numbers_code252]
    decide
  · exact row_decode_of_list_query directData 681 (sortPair 10 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 66) 12 12 0 3 252
      masks010 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[252]!.signs[0]! = 1
    rw [holo_signs_code252]
    decide
  · exact Or.inl rfl

theorem holo_row_code252_index001 :
    HoloNaturalRow directData (252 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 252 1 1678 (sortPair 32 62) 1
  · change directData.holoMaps[252]!.pairNumbers[1]! = 1678
    rw [holo_numbers_code252]
    decide
  · exact row_decode_of_list_query directData 1678 (sortPair 32 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 62) 8 10 4 5 252
      masks032 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[252]!.signs[1]! = 1
    rw [holo_signs_code252]
    decide
  · exact Or.inl rfl

theorem holo_row_code252_index002 :
    HoloNaturalRow directData (252 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 252 2 1774 (sortPair 35 59) 1
  · change directData.holoMaps[252]!.pairNumbers[2]! = 1774
    rw [holo_numbers_code252]
    decide
  · exact row_decode_of_list_query directData 1774 (sortPair 35 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 59) 4 6 8 9 252
      masks035 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[252]!.signs[2]! = 1
    rw [holo_signs_code252]
    decide
  · exact Or.inl rfl

theorem holo_rows_code252 :
    ∀ i : Fin ((holoCoordinates directData).gram 252).dimension,
      HoloRowSound directData (252 : Fin 256) i := by
  apply holo_rows_of_natural directData 252 3 holo_dimension_code252
  intro j
  fin_cases j
  · exact holo_row_code252_index000
  · exact holo_row_code252_index001
  · exact holo_row_code252_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code252_index000 :
    MixedNaturalRow directData (252 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 252 0 736 (10,66) 1
  · change directData.mixedMaps[252]!.pairNumbers[0]! = 736
    rw [mixed_numbers_code252]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,66) 12 12 0 3 252
      masks010 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[252]!.signs[0]! = 1
    rw [mixed_signs_code252]
    decide
  · exact Or.inl rfl

theorem mixed_row_code252_index001 :
    MixedNaturalRow directData (252 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 252 1 2206 (32,62) 1
  · change directData.mixedMaps[252]!.pairNumbers[1]! = 2206
    rw [mixed_numbers_code252]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,62) 8 10 4 5 252
      masks032 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[252]!.signs[1]! = 1
    rw [mixed_signs_code252]
    decide
  · exact Or.inl rfl

theorem mixed_row_code252_index002 :
    MixedNaturalRow directData (252 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 252 2 2404 (35,59) 1
  · change directData.mixedMaps[252]!.pairNumbers[2]! = 2404
    rw [mixed_numbers_code252]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,59) 4 6 8 9 252
      masks035 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[252]!.signs[2]! = 1
    rw [mixed_signs_code252]
    decide
  · exact Or.inl rfl

theorem mixed_row_code252_index003 :
    MixedNaturalRow directData (252 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 252 3 3988 (59,35) 1
  · change directData.mixedMaps[252]!.pairNumbers[3]! = 3988
    rw [mixed_numbers_code252]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,35) 8 9 4 6 252
      masks059 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[252]!.signs[3]! = 1
    rw [mixed_signs_code252]
    decide
  · exact Or.inl rfl

theorem mixed_row_code252_index004 :
    MixedNaturalRow directData (252 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 252 4 4186 (62,32) 1
  · change directData.mixedMaps[252]!.pairNumbers[4]! = 4186
    rw [mixed_numbers_code252]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,32) 4 5 8 10 252
      masks062 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[252]!.signs[4]! = 1
    rw [mixed_signs_code252]
    decide
  · exact Or.inl rfl

theorem mixed_row_code252_index005 :
    MixedNaturalRow directData (252 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 252 5 4432 (66,10) 1
  · change directData.mixedMaps[252]!.pairNumbers[5]! = 4432
    rw [mixed_numbers_code252]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,10) 0 3 12 12 252
      masks066 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[252]!.signs[5]! = 1
    rw [mixed_signs_code252]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code252 :
    ∀ i : Fin ((mixedCoordinates directData).gram 252).dimension,
      MixedRowSound directData (252 : Fin 256) i := by
  apply mixed_rows_of_natural directData 252 6 mixed_dimension_code252
  intro j
  fin_cases j
  · exact mixed_row_code252_index000
  · exact mixed_row_code252_index001
  · exact mixed_row_code252_index002
  · exact mixed_row_code252_index003
  · exact mixed_row_code252_index004
  · exact mixed_row_code252_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
