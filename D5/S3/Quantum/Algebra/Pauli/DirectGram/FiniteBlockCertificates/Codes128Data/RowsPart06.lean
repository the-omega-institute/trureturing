/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart06.holo_row_code135_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code135_index000 :
    HoloNaturalRow directData (135 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 135 0 485 (sortPair 7 44) 1
  · change directData.holoMaps[135]!.pairNumbers[0]! = 485
    rw [holo_numbers_code135]
    decide
  · exact row_decode_of_list_query directData 485 (sortPair 7 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 44) 4 8 3 0 135
      masks007 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[135]!.signs[0]! = 1
    rw [holo_signs_code135]
    decide
  · exact Or.inl rfl

theorem holo_row_code135_index001 :
    HoloNaturalRow directData (135 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 135 1 1124 (sortPair 19 41) 1
  · change directData.holoMaps[135]!.pairNumbers[1]! = 1124
    rw [holo_numbers_code135]
    decide
  · exact row_decode_of_list_query directData 1124 (sortPair 19 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 41) 2 8 5 0 135
      masks019 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[135]!.signs[1]! = 1
    rw [holo_signs_code135]
    decide
  · exact Or.inl rfl

theorem holo_row_code135_index002 :
    HoloNaturalRow directData (135 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 135 2 1170 (sortPair 20 40) 1
  · change directData.holoMaps[135]!.pairNumbers[2]! = 1170
    rw [holo_numbers_code135]
    decide
  · exact row_decode_of_list_query directData 1170 (sortPair 20 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 40) 6 0 1 8 135
      masks020 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[135]!.signs[2]! = 1
    rw [holo_signs_code135]
    decide
  · exact Or.inl rfl

theorem holo_rows_code135 :
    ∀ i : Fin ((holoCoordinates directData).gram 135).dimension,
      HoloRowSound directData (135 : Fin 256) i := by
  apply holo_rows_of_natural directData 135 3 holo_dimension_code135
  intro j
  fin_cases j
  · exact holo_row_code135_index000
  · exact holo_row_code135_index001
  · exact holo_row_code135_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code135_index000 :
    MixedNaturalRow directData (135 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 135 0 513 (7,44) 1
  · change directData.mixedMaps[135]!.pairNumbers[0]! = 513
    rw [mixed_numbers_code135]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,44) 4 8 3 0 135
      masks007 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[135]!.signs[0]! = 1
    rw [mixed_signs_code135]
    decide
  · exact Or.inl rfl

theorem mixed_row_code135_index001 :
    MixedNaturalRow directData (135 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 135 1 1314 (19,41) 1
  · change directData.mixedMaps[135]!.pairNumbers[1]! = 1314
    rw [mixed_numbers_code135]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,41) 2 8 5 0 135
      masks019 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[135]!.signs[1]! = 1
    rw [mixed_signs_code135]
    decide
  · exact Or.inl rfl

theorem mixed_row_code135_index002 :
    MixedNaturalRow directData (135 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 135 2 1380 (20,40) 1
  · change directData.mixedMaps[135]!.pairNumbers[2]! = 1380
    rw [mixed_numbers_code135]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,40) 6 0 1 8 135
      masks020 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[135]!.signs[2]! = 1
    rw [mixed_signs_code135]
    decide
  · exact Or.inl rfl

theorem mixed_row_code135_index003 :
    MixedNaturalRow directData (135 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 135 3 2700 (40,20) 1
  · change directData.mixedMaps[135]!.pairNumbers[3]! = 2700
    rw [mixed_numbers_code135]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,20) 1 8 6 0 135
      masks040 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[135]!.signs[3]! = 1
    rw [mixed_signs_code135]
    decide
  · exact Or.inl rfl

theorem mixed_row_code135_index004 :
    MixedNaturalRow directData (135 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 135 4 2766 (41,19) 1
  · change directData.mixedMaps[135]!.pairNumbers[4]! = 2766
    rw [mixed_numbers_code135]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,19) 5 0 2 8 135
      masks041 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[135]!.signs[4]! = 1
    rw [mixed_signs_code135]
    decide
  · exact Or.inl rfl

theorem mixed_row_code135_index005 :
    MixedNaturalRow directData (135 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 135 5 2955 (44,7) 1
  · change directData.mixedMaps[135]!.pairNumbers[5]! = 2955
    rw [mixed_numbers_code135]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,7) 3 0 4 8 135
      masks044 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[135]!.signs[5]! = 1
    rw [mixed_signs_code135]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code135 :
    ∀ i : Fin ((mixedCoordinates directData).gram 135).dimension,
      MixedRowSound directData (135 : Fin 256) i := by
  apply mixed_rows_of_natural directData 135 6 mixed_dimension_code135
  intro j
  fin_cases j
  · exact mixed_row_code135_index000
  · exact mixed_row_code135_index001
  · exact mixed_row_code135_index002
  · exact mixed_row_code135_index003
  · exact mixed_row_code135_index004
  · exact mixed_row_code135_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
