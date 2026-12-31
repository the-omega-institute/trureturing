/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart14.holo_row_code222_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code222_index000 :
    HoloNaturalRow directData (222 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 222 0 679 (sortPair 10 64) 1
  · change directData.holoMaps[222]!.pairNumbers[0]! = 679
    rw [holo_numbers_code222]
    decide
  · exact row_decode_of_list_query directData 679 (sortPair 10 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 64) 12 12 2 1 222
      masks010 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[222]!.signs[0]! = 1
    rw [holo_signs_code222]
    decide
  · exact Or.inl rfl

theorem holo_row_code222_index001 :
    HoloNaturalRow directData (222 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 222 1 1097 (sortPair 18 62) 1
  · change directData.holoMaps[222]!.pairNumbers[1]! = 1097
    rw [holo_numbers_code222]
    decide
  · exact row_decode_of_list_query directData 1097 (sortPair 18 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 62) 10 8 4 5 222
      masks018 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[222]!.signs[1]! = 1
    rw [holo_signs_code222]
    decide
  · exact Or.inl rfl

theorem holo_row_code222_index002 :
    HoloNaturalRow directData (222 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 222 2 1235 (sortPair 21 59) 1
  · change directData.holoMaps[222]!.pairNumbers[2]! = 1235
    rw [holo_numbers_code222]
    decide
  · exact row_decode_of_list_query directData 1235 (sortPair 21 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 59) 6 4 8 9 222
      masks021 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[222]!.signs[2]! = 1
    rw [holo_signs_code222]
    decide
  · exact Or.inl rfl

theorem holo_rows_code222 :
    ∀ i : Fin ((holoCoordinates directData).gram 222).dimension,
      HoloRowSound directData (222 : Fin 256) i := by
  apply holo_rows_of_natural directData 222 3 holo_dimension_code222
  intro j
  fin_cases j
  · exact holo_row_code222_index000
  · exact holo_row_code222_index001
  · exact holo_row_code222_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code222_index000 :
    MixedNaturalRow directData (222 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 222 0 734 (10,64) 1
  · change directData.mixedMaps[222]!.pairNumbers[0]! = 734
    rw [mixed_numbers_code222]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,64) 12 12 2 1 222
      masks010 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[222]!.signs[0]! = 1
    rw [mixed_signs_code222]
    decide
  · exact Or.inl rfl

theorem mixed_row_code222_index001 :
    MixedNaturalRow directData (222 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 222 1 1268 (18,62) 1
  · change directData.mixedMaps[222]!.pairNumbers[1]! = 1268
    rw [mixed_numbers_code222]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,62) 10 8 4 5 222
      masks018 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[222]!.signs[1]! = 1
    rw [mixed_signs_code222]
    decide
  · exact Or.inl rfl

theorem mixed_row_code222_index002 :
    MixedNaturalRow directData (222 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 222 2 1466 (21,59) 1
  · change directData.mixedMaps[222]!.pairNumbers[2]! = 1466
    rw [mixed_numbers_code222]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,59) 6 4 8 9 222
      masks021 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[222]!.signs[2]! = 1
    rw [mixed_signs_code222]
    decide
  · exact Or.inl rfl

theorem mixed_row_code222_index003 :
    MixedNaturalRow directData (222 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 222 3 3974 (59,21) 1
  · change directData.mixedMaps[222]!.pairNumbers[3]! = 3974
    rw [mixed_numbers_code222]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,21) 8 9 6 4 222
      masks059 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[222]!.signs[3]! = 1
    rw [mixed_signs_code222]
    decide
  · exact Or.inl rfl

theorem mixed_row_code222_index004 :
    MixedNaturalRow directData (222 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 222 4 4172 (62,18) 1
  · change directData.mixedMaps[222]!.pairNumbers[4]! = 4172
    rw [mixed_numbers_code222]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,18) 4 5 10 8 222
      masks062 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[222]!.signs[4]! = 1
    rw [mixed_signs_code222]
    decide
  · exact Or.inl rfl

theorem mixed_row_code222_index005 :
    MixedNaturalRow directData (222 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 222 5 4298 (64,10) 1
  · change directData.mixedMaps[222]!.pairNumbers[5]! = 4298
    rw [mixed_numbers_code222]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,10) 2 1 12 12 222
      masks064 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[222]!.signs[5]! = 1
    rw [mixed_signs_code222]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code222 :
    ∀ i : Fin ((mixedCoordinates directData).gram 222).dimension,
      MixedRowSound directData (222 : Fin 256) i := by
  apply mixed_rows_of_natural directData 222 6 mixed_dimension_code222
  intro j
  fin_cases j
  · exact mixed_row_code222_index000
  · exact mixed_row_code222_index001
  · exact mixed_row_code222_index002
  · exact mixed_row_code222_index003
  · exact mixed_row_code222_index004
  · exact mixed_row_code222_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
