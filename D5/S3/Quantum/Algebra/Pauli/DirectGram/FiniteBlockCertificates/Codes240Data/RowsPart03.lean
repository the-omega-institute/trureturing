/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart03.holo_row_code243_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code243_index000 :
    HoloNaturalRow directData (243 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 243 0 940 (sortPair 15 55) 1
  · change directData.holoMaps[243]!.pairNumbers[0]! = 940
    rw [holo_numbers_code243]
    decide
  · exact row_decode_of_list_query directData 940 (sortPair 15 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 55) 0 12 3 3 243
      masks015 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[243]!.signs[0]! = 1
    rw [holo_signs_code243]
    decide
  · exact Or.inl rfl

theorem holo_row_code243_index001 :
    HoloNaturalRow directData (243 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 243 1 1444 (sortPair 26 53) 1
  · change directData.holoMaps[243]!.pairNumbers[1]! = 1444
    rw [holo_numbers_code243]
    decide
  · exact row_decode_of_list_query directData 1444 (sortPair 26 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 53) 2 10 1 5 243
      masks026 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[243]!.signs[1]! = 1
    rw [holo_signs_code243]
    decide
  · exact Or.inl rfl

theorem holo_row_code243_index002 :
    HoloNaturalRow directData (243 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 243 2 1558 (sortPair 29 50) 1
  · change directData.holoMaps[243]!.pairNumbers[2]! = 1558
    rw [holo_numbers_code243]
    decide
  · exact row_decode_of_list_query directData 1558 (sortPair 29 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 50) 2 6 1 9 243
      masks029 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[243]!.signs[2]! = 1
    rw [holo_signs_code243]
    decide
  · exact Or.inl rfl

theorem holo_rows_code243 :
    ∀ i : Fin ((holoCoordinates directData).gram 243).dimension,
      HoloRowSound directData (243 : Fin 256) i := by
  apply holo_rows_of_natural directData 243 3 holo_dimension_code243
  intro j
  fin_cases j
  · exact holo_row_code243_index000
  · exact holo_row_code243_index001
  · exact holo_row_code243_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code243_index000 :
    MixedNaturalRow directData (243 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 243 0 1060 (15,55) 1
  · change directData.mixedMaps[243]!.pairNumbers[0]! = 1060
    rw [mixed_numbers_code243]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,55) 0 12 3 3 243
      masks015 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[243]!.signs[0]! = 1
    rw [mixed_signs_code243]
    decide
  · exact Or.inl rfl

theorem mixed_row_code243_index001 :
    MixedNaturalRow directData (243 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 243 1 1795 (26,53) 1
  · change directData.mixedMaps[243]!.pairNumbers[1]! = 1795
    rw [mixed_numbers_code243]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,53) 2 10 1 5 243
      masks026 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[243]!.signs[1]! = 1
    rw [mixed_signs_code243]
    decide
  · exact Or.inl rfl

theorem mixed_row_code243_index002 :
    MixedNaturalRow directData (243 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 243 2 1993 (29,50) 1
  · change directData.mixedMaps[243]!.pairNumbers[2]! = 1993
    rw [mixed_numbers_code243]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,50) 2 6 1 9 243
      masks029 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[243]!.signs[2]! = 1
    rw [mixed_signs_code243]
    decide
  · exact Or.inl rfl

theorem mixed_row_code243_index003 :
    MixedNaturalRow directData (243 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 243 3 3379 (50,29) 1
  · change directData.mixedMaps[243]!.pairNumbers[3]! = 3379
    rw [mixed_numbers_code243]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,29) 1 9 2 6 243
      masks050 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[243]!.signs[3]! = 1
    rw [mixed_signs_code243]
    decide
  · exact Or.inl rfl

theorem mixed_row_code243_index004 :
    MixedNaturalRow directData (243 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 243 4 3577 (53,26) 1
  · change directData.mixedMaps[243]!.pairNumbers[4]! = 3577
    rw [mixed_numbers_code243]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,26) 1 5 2 10 243
      masks053 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[243]!.signs[4]! = 1
    rw [mixed_signs_code243]
    decide
  · exact Or.inl rfl

theorem mixed_row_code243_index005 :
    MixedNaturalRow directData (243 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 243 5 3700 (55,15) 1
  · change directData.mixedMaps[243]!.pairNumbers[5]! = 3700
    rw [mixed_numbers_code243]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,15) 3 3 0 12 243
      masks055 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[243]!.signs[5]! = 1
    rw [mixed_signs_code243]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code243 :
    ∀ i : Fin ((mixedCoordinates directData).gram 243).dimension,
      MixedRowSound directData (243 : Fin 256) i := by
  apply mixed_rows_of_natural directData 243 6 mixed_dimension_code243
  intro j
  fin_cases j
  · exact mixed_row_code243_index000
  · exact mixed_row_code243_index001
  · exact mixed_row_code243_index002
  · exact mixed_row_code243_index003
  · exact mixed_row_code243_index004
  · exact mixed_row_code243_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
