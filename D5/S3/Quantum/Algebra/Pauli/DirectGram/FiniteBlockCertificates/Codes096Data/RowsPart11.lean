/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart11.holo_row_code107_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code107_index000 :
    HoloNaturalRow directData (107 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 107 0 825 (sortPair 13 45) 1
  · change directData.holoMaps[107]!.pairNumbers[0]! = 825
    rw [holo_numbers_code107]
    decide
  · exact row_decode_of_list_query directData 825 (sortPair 13 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 45) 8 4 3 2 107
      masks013 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[107]!.signs[0]! = 1
    rw [holo_signs_code107]
    decide
  · exact Or.inl rfl

theorem holo_row_code107_index001 :
    HoloNaturalRow directData (107 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 107 1 1351 (sortPair 24 43) 1
  · change directData.holoMaps[107]!.pairNumbers[1]! = 1351
    rw [holo_numbers_code107]
    decide
  · exact row_decode_of_list_query directData 1351 (sortPair 24 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 43) 10 2 1 4 107
      masks024 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[107]!.signs[1]! = 1
    rw [holo_signs_code107]
    decide
  · exact Or.inl rfl

theorem holo_row_code107_index002 :
    HoloNaturalRow directData (107 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 107 2 1546 (sortPair 29 38) 1
  · change directData.holoMaps[107]!.pairNumbers[2]! = 1546
    rw [holo_numbers_code107]
    decide
  · exact row_decode_of_list_query directData 1546 (sortPair 29 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 38) 2 6 9 0 107
      masks029 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[107]!.signs[2]! = 1
    rw [holo_signs_code107]
    decide
  · exact Or.inl rfl

theorem holo_rows_code107 :
    ∀ i : Fin ((holoCoordinates directData).gram 107).dimension,
      HoloRowSound directData (107 : Fin 256) i := by
  apply holo_rows_of_natural directData 107 3 holo_dimension_code107
  intro j
  fin_cases j
  · exact holo_row_code107_index000
  · exact holo_row_code107_index001
  · exact holo_row_code107_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code107_index000 :
    MixedNaturalRow directData (107 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 107 0 916 (13,45) 1
  · change directData.mixedMaps[107]!.pairNumbers[0]! = 916
    rw [mixed_numbers_code107]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,45) 8 4 3 2 107
      masks013 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[107]!.signs[0]! = 1
    rw [mixed_signs_code107]
    decide
  · exact Or.inl rfl

theorem mixed_row_code107_index001 :
    MixedNaturalRow directData (107 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 107 1 1651 (24,43) 1
  · change directData.mixedMaps[107]!.pairNumbers[1]! = 1651
    rw [mixed_numbers_code107]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,43) 10 2 1 4 107
      masks024 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[107]!.signs[1]! = 1
    rw [mixed_signs_code107]
    decide
  · exact Or.inl rfl

theorem mixed_row_code107_index002 :
    MixedNaturalRow directData (107 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 107 2 1981 (29,38) 1
  · change directData.mixedMaps[107]!.pairNumbers[2]! = 1981
    rw [mixed_numbers_code107]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,38) 2 6 9 0 107
      masks029 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[107]!.signs[2]! = 1
    rw [mixed_signs_code107]
    decide
  · exact Or.inl rfl

theorem mixed_row_code107_index003 :
    MixedNaturalRow directData (107 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 107 3 2575 (38,29) 1
  · change directData.mixedMaps[107]!.pairNumbers[3]! = 2575
    rw [mixed_numbers_code107]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,29) 9 0 2 6 107
      masks038 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[107]!.signs[3]! = 1
    rw [mixed_signs_code107]
    decide
  · exact Or.inl rfl

theorem mixed_row_code107_index004 :
    MixedNaturalRow directData (107 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 107 4 2905 (43,24) 1
  · change directData.mixedMaps[107]!.pairNumbers[4]! = 2905
    rw [mixed_numbers_code107]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,24) 1 4 10 2 107
      masks043 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[107]!.signs[4]! = 1
    rw [mixed_signs_code107]
    decide
  · exact Or.inl rfl

theorem mixed_row_code107_index005 :
    MixedNaturalRow directData (107 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 107 5 3028 (45,13) 1
  · change directData.mixedMaps[107]!.pairNumbers[5]! = 3028
    rw [mixed_numbers_code107]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,13) 3 2 8 4 107
      masks045 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[107]!.signs[5]! = 1
    rw [mixed_signs_code107]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code107 :
    ∀ i : Fin ((mixedCoordinates directData).gram 107).dimension,
      MixedRowSound directData (107 : Fin 256) i := by
  apply mixed_rows_of_natural directData 107 6 mixed_dimension_code107
  intro j
  fin_cases j
  · exact mixed_row_code107_index000
  · exact mixed_row_code107_index001
  · exact mixed_row_code107_index002
  · exact mixed_row_code107_index003
  · exact mixed_row_code107_index004
  · exact mixed_row_code107_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
