/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart13.holo_row_code109_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code109_index000 :
    HoloNaturalRow directData (109 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 109 0 604 (sortPair 9 46) 1
  · change directData.holoMaps[109]!.pairNumbers[0]! = 604
    rw [holo_numbers_code109]
    decide
  · exact row_decode_of_list_query directData 604 (sortPair 9 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 46) 12 4 1 2 109
      masks009 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[109]!.signs[0]! = 1
    rw [holo_signs_code109]
    decide
  · exact Or.inl rfl

theorem holo_row_code109_index001 :
    HoloNaturalRow directData (109 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 109 1 1623 (sortPair 31 42) 1
  · change directData.holoMaps[109]!.pairNumbers[1]! = 1623
    rw [holo_numbers_code109]
    decide
  · exact row_decode_of_list_query directData 1623 (sortPair 31 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 42) 8 2 5 4 109
      masks031 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[109]!.signs[1]! = 1
    rw [holo_signs_code109]
    decide
  · exact Or.inl rfl

theorem holo_row_code109_index002 :
    HoloNaturalRow directData (109 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 109 2 1753 (sortPair 35 38) 1
  · change directData.holoMaps[109]!.pairNumbers[2]! = 1753
    rw [holo_numbers_code109]
    decide
  · exact row_decode_of_list_query directData 1753 (sortPair 35 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 38) 4 6 9 0 109
      masks035 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[109]!.signs[2]! = 1
    rw [holo_signs_code109]
    decide
  · exact Or.inl rfl

theorem holo_rows_code109 :
    ∀ i : Fin ((holoCoordinates directData).gram 109).dimension,
      HoloRowSound directData (109 : Fin 256) i := by
  apply holo_rows_of_natural directData 109 3 holo_dimension_code109
  intro j
  fin_cases j
  · exact holo_row_code109_index000
  · exact holo_row_code109_index001
  · exact holo_row_code109_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code109_index000 :
    MixedNaturalRow directData (109 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 109 0 649 (9,46) 1
  · change directData.mixedMaps[109]!.pairNumbers[0]! = 649
    rw [mixed_numbers_code109]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,46) 12 4 1 2 109
      masks009 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[109]!.signs[0]! = 1
    rw [mixed_signs_code109]
    decide
  · exact Or.inl rfl

theorem mixed_row_code109_index001 :
    MixedNaturalRow directData (109 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 109 1 2119 (31,42) 1
  · change directData.mixedMaps[109]!.pairNumbers[1]! = 2119
    rw [mixed_numbers_code109]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,42) 8 2 5 4 109
      masks031 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[109]!.signs[1]! = 1
    rw [mixed_signs_code109]
    decide
  · exact Or.inl rfl

theorem mixed_row_code109_index002 :
    MixedNaturalRow directData (109 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 109 2 2383 (35,38) 1
  · change directData.mixedMaps[109]!.pairNumbers[2]! = 2383
    rw [mixed_numbers_code109]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,38) 4 6 9 0 109
      masks035 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[109]!.signs[2]! = 1
    rw [mixed_signs_code109]
    decide
  · exact Or.inl rfl

theorem mixed_row_code109_index003 :
    MixedNaturalRow directData (109 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 109 3 2581 (38,35) 1
  · change directData.mixedMaps[109]!.pairNumbers[3]! = 2581
    rw [mixed_numbers_code109]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,35) 9 0 4 6 109
      masks038 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[109]!.signs[3]! = 1
    rw [mixed_signs_code109]
    decide
  · exact Or.inl rfl

theorem mixed_row_code109_index004 :
    MixedNaturalRow directData (109 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 109 4 2845 (42,31) 1
  · change directData.mixedMaps[109]!.pairNumbers[4]! = 2845
    rw [mixed_numbers_code109]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,31) 5 4 8 2 109
      masks042 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[109]!.signs[4]! = 1
    rw [mixed_signs_code109]
    decide
  · exact Or.inl rfl

theorem mixed_row_code109_index005 :
    MixedNaturalRow directData (109 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 109 5 3091 (46,9) 1
  · change directData.mixedMaps[109]!.pairNumbers[5]! = 3091
    rw [mixed_numbers_code109]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,9) 1 2 12 4 109
      masks046 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[109]!.signs[5]! = 1
    rw [mixed_signs_code109]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code109 :
    ∀ i : Fin ((mixedCoordinates directData).gram 109).dimension,
      MixedRowSound directData (109 : Fin 256) i := by
  apply mixed_rows_of_natural directData 109 6 mixed_dimension_code109
  intro j
  fin_cases j
  · exact mixed_row_code109_index000
  · exact mixed_row_code109_index001
  · exact mixed_row_code109_index002
  · exact mixed_row_code109_index003
  · exact mixed_row_code109_index004
  · exact mixed_row_code109_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
