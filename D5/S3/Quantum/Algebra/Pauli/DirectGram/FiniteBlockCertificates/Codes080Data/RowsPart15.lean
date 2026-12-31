/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart15.holo_row_code095_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code095_index000 :
    HoloNaturalRow directData (95 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 95 0 612 (sortPair 9 54) 1
  · change directData.holoMaps[95]!.pairNumbers[0]! = 612
    rw [holo_numbers_code095]
    decide
  · exact row_decode_of_list_query directData 612 (sortPair 9 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 54) 12 4 3 1 95
      masks009 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[95]!.signs[0]! = 1
    rw [holo_signs_code095]
    decide
  · exact Or.inl rfl

theorem holo_row_code095_index001 :
    HoloNaturalRow directData (95 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 95 1 1038 (sortPair 17 52) 1
  · change directData.holoMaps[95]!.pairNumbers[1]! = 1038
    rw [holo_numbers_code095]
    decide
  · exact row_decode_of_list_query directData 1038 (sortPair 17 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 52) 10 0 5 5 95
      masks017 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[95]!.signs[1]! = 1
    rw [holo_signs_code095]
    decide
  · exact Or.inl rfl

theorem holo_row_code095_index002 :
    HoloNaturalRow directData (95 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 95 2 1224 (sortPair 21 48) 1
  · change directData.holoMaps[95]!.pairNumbers[2]! = 1224
    rw [holo_numbers_code095]
    decide
  · exact row_decode_of_list_query directData 1224 (sortPair 21 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 48) 6 4 9 1 95
      masks021 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[95]!.signs[2]! = 1
    rw [holo_signs_code095]
    decide
  · exact Or.inl rfl

theorem holo_rows_code095 :
    ∀ i : Fin ((holoCoordinates directData).gram 95).dimension,
      HoloRowSound directData (95 : Fin 256) i := by
  apply holo_rows_of_natural directData 95 3 holo_dimension_code095
  intro j
  fin_cases j
  · exact holo_row_code095_index000
  · exact holo_row_code095_index001
  · exact holo_row_code095_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code095_index000 :
    MixedNaturalRow directData (95 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 95 0 657 (9,54) 1
  · change directData.mixedMaps[95]!.pairNumbers[0]! = 657
    rw [mixed_numbers_code095]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,54) 12 4 3 1 95
      masks009 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[95]!.signs[0]! = 1
    rw [mixed_signs_code095]
    decide
  · exact Or.inl rfl

theorem mixed_row_code095_index001 :
    MixedNaturalRow directData (95 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 95 1 1191 (17,52) 1
  · change directData.mixedMaps[95]!.pairNumbers[1]! = 1191
    rw [mixed_numbers_code095]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,52) 10 0 5 5 95
      masks017 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[95]!.signs[1]! = 1
    rw [mixed_signs_code095]
    decide
  · exact Or.inl rfl

theorem mixed_row_code095_index002 :
    MixedNaturalRow directData (95 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 95 2 1455 (21,48) 1
  · change directData.mixedMaps[95]!.pairNumbers[2]! = 1455
    rw [mixed_numbers_code095]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,48) 6 4 9 1 95
      masks021 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[95]!.signs[2]! = 1
    rw [mixed_signs_code095]
    decide
  · exact Or.inl rfl

theorem mixed_row_code095_index003 :
    MixedNaturalRow directData (95 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 95 3 3237 (48,21) 1
  · change directData.mixedMaps[95]!.pairNumbers[3]! = 3237
    rw [mixed_numbers_code095]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,21) 9 1 6 4 95
      masks048 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[95]!.signs[3]! = 1
    rw [mixed_signs_code095]
    decide
  · exact Or.inl rfl

theorem mixed_row_code095_index004 :
    MixedNaturalRow directData (95 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 95 4 3501 (52,17) 1
  · change directData.mixedMaps[95]!.pairNumbers[4]! = 3501
    rw [mixed_numbers_code095]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,17) 5 5 10 0 95
      masks052 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[95]!.signs[4]! = 1
    rw [mixed_signs_code095]
    decide
  · exact Or.inl rfl

theorem mixed_row_code095_index005 :
    MixedNaturalRow directData (95 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 95 5 3627 (54,9) 1
  · change directData.mixedMaps[95]!.pairNumbers[5]! = 3627
    rw [mixed_numbers_code095]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,9) 3 1 12 4 95
      masks054 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[95]!.signs[5]! = 1
    rw [mixed_signs_code095]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code095 :
    ∀ i : Fin ((mixedCoordinates directData).gram 95).dimension,
      MixedRowSound directData (95 : Fin 256) i := by
  apply mixed_rows_of_natural directData 95 6 mixed_dimension_code095
  intro j
  fin_cases j
  · exact mixed_row_code095_index000
  · exact mixed_row_code095_index001
  · exact mixed_row_code095_index002
  · exact mixed_row_code095_index003
  · exact mixed_row_code095_index004
  · exact mixed_row_code095_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
