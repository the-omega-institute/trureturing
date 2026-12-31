/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart09.holo_row_code105_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code105_index000 :
    HoloNaturalRow directData (105 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 105 0 826 (sortPair 13 46) 1
  · change directData.holoMaps[105]!.pairNumbers[0]! = 826
    rw [holo_numbers_code105]
    decide
  · exact row_decode_of_list_query directData 826 (sortPair 13 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 46) 8 4 1 2 105
      masks013 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[105]!.signs[0]! = 1
    rw [holo_signs_code105]
    decide
  · exact Or.inl rfl

theorem holo_row_code105_index001 :
    HoloNaturalRow directData (105 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 105 1 1624 (sortPair 31 43) 1
  · change directData.holoMaps[105]!.pairNumbers[1]! = 1624
    rw [holo_numbers_code105]
    decide
  · exact row_decode_of_list_query directData 1624 (sortPair 31 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 43) 8 2 1 4 105
      masks031 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[105]!.signs[1]! = 1
    rw [holo_signs_code105]
    decide
  · exact Or.inl rfl

theorem holo_row_code105_index002 :
    HoloNaturalRow directData (105 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 105 2 1784 (sortPair 36 38) 1
  · change directData.holoMaps[105]!.pairNumbers[2]! = 1784
    rw [holo_numbers_code105]
    decide
  · exact row_decode_of_list_query directData 1784 (sortPair 36 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 38) 0 6 9 0 105
      masks036 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[105]!.signs[2]! = 1
    rw [holo_signs_code105]
    decide
  · exact Or.inl rfl

theorem holo_rows_code105 :
    ∀ i : Fin ((holoCoordinates directData).gram 105).dimension,
      HoloRowSound directData (105 : Fin 256) i := by
  apply holo_rows_of_natural directData 105 3 holo_dimension_code105
  intro j
  fin_cases j
  · exact holo_row_code105_index000
  · exact holo_row_code105_index001
  · exact holo_row_code105_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code105_index000 :
    MixedNaturalRow directData (105 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 105 0 917 (13,46) 1
  · change directData.mixedMaps[105]!.pairNumbers[0]! = 917
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,46) 8 4 1 2 105
      masks013 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[0]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index001 :
    MixedNaturalRow directData (105 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 105 1 2120 (31,43) 1
  · change directData.mixedMaps[105]!.pairNumbers[1]! = 2120
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,43) 8 2 1 4 105
      masks031 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[1]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index002 :
    MixedNaturalRow directData (105 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 105 2 2450 (36,38) 1
  · change directData.mixedMaps[105]!.pairNumbers[2]! = 2450
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,38) 0 6 9 0 105
      masks036 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[2]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index003 :
    MixedNaturalRow directData (105 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 105 3 2582 (38,36) 1
  · change directData.mixedMaps[105]!.pairNumbers[3]! = 2582
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,36) 9 0 0 6 105
      masks038 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[3]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index004 :
    MixedNaturalRow directData (105 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 105 4 2912 (43,31) 1
  · change directData.mixedMaps[105]!.pairNumbers[4]! = 2912
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,31) 1 4 8 2 105
      masks043 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[4]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index005 :
    MixedNaturalRow directData (105 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 105 5 3095 (46,13) 1
  · change directData.mixedMaps[105]!.pairNumbers[5]! = 3095
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,13) 1 2 8 4 105
      masks046 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[5]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code105 :
    ∀ i : Fin ((mixedCoordinates directData).gram 105).dimension,
      MixedRowSound directData (105 : Fin 256) i := by
  apply mixed_rows_of_natural directData 105 6 mixed_dimension_code105
  intro j
  fin_cases j
  · exact mixed_row_code105_index000
  · exact mixed_row_code105_index001
  · exact mixed_row_code105_index002
  · exact mixed_row_code105_index003
  · exact mixed_row_code105_index004
  · exact mixed_row_code105_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
