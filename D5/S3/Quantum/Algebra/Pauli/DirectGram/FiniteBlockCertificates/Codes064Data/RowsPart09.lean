/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart09.holo_row_code075_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code075_index000 :
    HoloNaturalRow directData (75 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 75 0 824 (sortPair 13 44) 1
  · change directData.holoMaps[75]!.pairNumbers[0]! = 824
    rw [holo_numbers_code075]
    decide
  · exact row_decode_of_list_query directData 824 (sortPair 13 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 44) 8 4 3 0 75
      masks013 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[75]!.signs[0]! = 1
    rw [holo_signs_code075]
    decide
  · exact Or.inl rfl

theorem holo_row_code075_index001 :
    HoloNaturalRow directData (75 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 75 1 1029 (sortPair 17 43) 1
  · change directData.holoMaps[75]!.pairNumbers[1]! = 1029
    rw [holo_numbers_code075]
    decide
  · exact row_decode_of_list_query directData 1029 (sortPair 17 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 43) 10 0 1 4 75
      masks017 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[75]!.signs[1]! = 1
    rw [holo_signs_code075]
    decide
  · exact Or.inl rfl

theorem holo_row_code075_index002 :
    HoloNaturalRow directData (75 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 75 2 1259 (sortPair 22 38) 1
  · change directData.holoMaps[75]!.pairNumbers[2]! = 1259
    rw [holo_numbers_code075]
    decide
  · exact row_decode_of_list_query directData 1259 (sortPair 22 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 38) 2 4 9 0 75
      masks022 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[75]!.signs[2]! = 1
    rw [holo_signs_code075]
    decide
  · exact Or.inl rfl

theorem holo_rows_code075 :
    ∀ i : Fin ((holoCoordinates directData).gram 75).dimension,
      HoloRowSound directData (75 : Fin 256) i := by
  apply holo_rows_of_natural directData 75 3 holo_dimension_code075
  intro j
  fin_cases j
  · exact holo_row_code075_index000
  · exact holo_row_code075_index001
  · exact holo_row_code075_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code075_index000 :
    MixedNaturalRow directData (75 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 75 0 915 (13,44) 1
  · change directData.mixedMaps[75]!.pairNumbers[0]! = 915
    rw [mixed_numbers_code075]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,44) 8 4 3 0 75
      masks013 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[75]!.signs[0]! = 1
    rw [mixed_signs_code075]
    decide
  · exact Or.inl rfl

theorem mixed_row_code075_index001 :
    MixedNaturalRow directData (75 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 75 1 1182 (17,43) 1
  · change directData.mixedMaps[75]!.pairNumbers[1]! = 1182
    rw [mixed_numbers_code075]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,43) 10 0 1 4 75
      masks017 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[75]!.signs[1]! = 1
    rw [mixed_signs_code075]
    decide
  · exact Or.inl rfl

theorem mixed_row_code075_index002 :
    MixedNaturalRow directData (75 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 75 2 1512 (22,38) 1
  · change directData.mixedMaps[75]!.pairNumbers[2]! = 1512
    rw [mixed_numbers_code075]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,38) 2 4 9 0 75
      masks022 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[75]!.signs[2]! = 1
    rw [mixed_signs_code075]
    decide
  · exact Or.inl rfl

theorem mixed_row_code075_index003 :
    MixedNaturalRow directData (75 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 75 3 2568 (38,22) 1
  · change directData.mixedMaps[75]!.pairNumbers[3]! = 2568
    rw [mixed_numbers_code075]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,22) 9 0 2 4 75
      masks038 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[75]!.signs[3]! = 1
    rw [mixed_signs_code075]
    decide
  · exact Or.inl rfl

theorem mixed_row_code075_index004 :
    MixedNaturalRow directData (75 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 75 4 2898 (43,17) 1
  · change directData.mixedMaps[75]!.pairNumbers[4]! = 2898
    rw [mixed_numbers_code075]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,17) 1 4 10 0 75
      masks043 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[75]!.signs[4]! = 1
    rw [mixed_signs_code075]
    decide
  · exact Or.inl rfl

theorem mixed_row_code075_index005 :
    MixedNaturalRow directData (75 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 75 5 2961 (44,13) 1
  · change directData.mixedMaps[75]!.pairNumbers[5]! = 2961
    rw [mixed_numbers_code075]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,13) 3 0 8 4 75
      masks044 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[75]!.signs[5]! = 1
    rw [mixed_signs_code075]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code075 :
    ∀ i : Fin ((mixedCoordinates directData).gram 75).dimension,
      MixedRowSound directData (75 : Fin 256) i := by
  apply mixed_rows_of_natural directData 75 6 mixed_dimension_code075
  intro j
  fin_cases j
  · exact mixed_row_code075_index000
  · exact mixed_row_code075_index001
  · exact mixed_row_code075_index002
  · exact mixed_row_code075_index003
  · exact mixed_row_code075_index004
  · exact mixed_row_code075_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
