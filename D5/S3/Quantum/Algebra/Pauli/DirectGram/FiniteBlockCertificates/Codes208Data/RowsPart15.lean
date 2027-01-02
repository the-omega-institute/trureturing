/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart15.holo_row_code223_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code223_index000 :
    HoloNaturalRow directData (223 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 223 0 669 (sortPair 10 54) 1
  · change directData.holoMaps[223]!.pairNumbers[0]! = 669
    rw [holo_numbers_code223]
    decide
  · exact row_decode_of_list_query directData 669 (sortPair 10 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 54) 12 12 3 1 223
      masks010 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[223]!.signs[0]! = 1
    rw [holo_signs_code223]
    decide
  · exact Or.inl rfl

theorem holo_row_code223_index001 :
    HoloNaturalRow directData (223 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 223 1 1087 (sortPair 18 52) 1
  · change directData.holoMaps[223]!.pairNumbers[1]! = 1087
    rw [holo_numbers_code223]
    decide
  · exact row_decode_of_list_query directData 1087 (sortPair 18 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 52) 10 8 5 5 223
      masks018 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[223]!.signs[1]! = 1
    rw [holo_signs_code223]
    decide
  · exact Or.inl rfl

theorem holo_row_code223_index002 :
    HoloNaturalRow directData (223 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 223 2 1225 (sortPair 21 49) 1
  · change directData.holoMaps[223]!.pairNumbers[2]! = 1225
    rw [holo_numbers_code223]
    decide
  · exact row_decode_of_list_query directData 1225 (sortPair 21 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 49) 6 4 9 9 223
      masks021 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[223]!.signs[2]! = 1
    rw [holo_signs_code223]
    decide
  · exact Or.inl rfl

theorem holo_rows_code223 :
    ∀ i : Fin ((holoCoordinates directData).gram 223).dimension,
      HoloRowSound directData (223 : Fin 256) i := by
  apply holo_rows_of_natural directData 223 3 holo_dimension_code223
  intro j
  fin_cases j
  · exact holo_row_code223_index000
  · exact holo_row_code223_index001
  · exact holo_row_code223_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code223_index000 :
    MixedNaturalRow directData (223 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 223 0 724 (10,54) 1
  · change directData.mixedMaps[223]!.pairNumbers[0]! = 724
    rw [mixed_numbers_code223]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,54) 12 12 3 1 223
      masks010 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[223]!.signs[0]! = 1
    rw [mixed_signs_code223]
    decide
  · exact Or.inl rfl

theorem mixed_row_code223_index001 :
    MixedNaturalRow directData (223 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 223 1 1258 (18,52) 1
  · change directData.mixedMaps[223]!.pairNumbers[1]! = 1258
    rw [mixed_numbers_code223]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,52) 10 8 5 5 223
      masks018 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[223]!.signs[1]! = 1
    rw [mixed_signs_code223]
    decide
  · exact Or.inl rfl

theorem mixed_row_code223_index002 :
    MixedNaturalRow directData (223 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 223 2 1456 (21,49) 1
  · change directData.mixedMaps[223]!.pairNumbers[2]! = 1456
    rw [mixed_numbers_code223]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,49) 6 4 9 9 223
      masks021 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[223]!.signs[2]! = 1
    rw [mixed_signs_code223]
    decide
  · exact Or.inl rfl

theorem mixed_row_code223_index003 :
    MixedNaturalRow directData (223 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 223 3 3304 (49,21) 1
  · change directData.mixedMaps[223]!.pairNumbers[3]! = 3304
    rw [mixed_numbers_code223]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,21) 9 9 6 4 223
      masks049 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[223]!.signs[3]! = 1
    rw [mixed_signs_code223]
    decide
  · exact Or.inl rfl

theorem mixed_row_code223_index004 :
    MixedNaturalRow directData (223 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 223 4 3502 (52,18) 1
  · change directData.mixedMaps[223]!.pairNumbers[4]! = 3502
    rw [mixed_numbers_code223]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,18) 5 5 10 8 223
      masks052 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[223]!.signs[4]! = 1
    rw [mixed_signs_code223]
    decide
  · exact Or.inl rfl

theorem mixed_row_code223_index005 :
    MixedNaturalRow directData (223 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 223 5 3628 (54,10) 1
  · change directData.mixedMaps[223]!.pairNumbers[5]! = 3628
    rw [mixed_numbers_code223]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,10) 3 1 12 12 223
      masks054 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[223]!.signs[5]! = 1
    rw [mixed_signs_code223]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code223 :
    ∀ i : Fin ((mixedCoordinates directData).gram 223).dimension,
      MixedRowSound directData (223 : Fin 256) i := by
  apply mixed_rows_of_natural directData 223 6 mixed_dimension_code223
  intro j
  fin_cases j
  · exact mixed_row_code223_index000
  · exact mixed_row_code223_index001
  · exact mixed_row_code223_index002
  · exact mixed_row_code223_index003
  · exact mixed_row_code223_index004
  · exact mixed_row_code223_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
