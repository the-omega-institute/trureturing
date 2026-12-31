/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart04.holo_row_code180_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code180_index000 :
    HoloNaturalRow directData (180 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 180 0 507 (sortPair 7 66) 1
  · change directData.holoMaps[180]!.pairNumbers[0]! = 507
    rw [holo_numbers_code180]
    decide
  · exact row_decode_of_list_query directData 507 (sortPair 7 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 66) 4 8 0 3 180
      masks007 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[180]!.signs[0]! = 1
    rw [holo_signs_code180]
    decide
  · exact Or.inl rfl

theorem holo_row_code180_index001 :
    HoloNaturalRow directData (180 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 180 1 1711 (sortPair 33 61) 1
  · change directData.holoMaps[180]!.pairNumbers[1]! = 1711
    rw [holo_numbers_code180]
    decide
  · exact row_decode_of_list_query directData 1711 (sortPair 33 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 61) 0 10 4 1 180
      masks033 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[180]!.signs[1]! = 1
    rw [holo_signs_code180]
    decide
  · exact Or.inl rfl

theorem holo_row_code180_index002 :
    HoloNaturalRow directData (180 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 180 2 1743 (sortPair 34 60) 1
  · change directData.holoMaps[180]!.pairNumbers[2]! = 1743
    rw [holo_numbers_code180]
    decide
  · exact row_decode_of_list_query directData 1743 (sortPair 34 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 60) 4 2 0 9 180
      masks034 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[180]!.signs[2]! = 1
    rw [holo_signs_code180]
    decide
  · exact Or.inl rfl

theorem holo_rows_code180 :
    ∀ i : Fin ((holoCoordinates directData).gram 180).dimension,
      HoloRowSound directData (180 : Fin 256) i := by
  apply holo_rows_of_natural directData 180 3 holo_dimension_code180
  intro j
  fin_cases j
  · exact holo_row_code180_index000
  · exact holo_row_code180_index001
  · exact holo_row_code180_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code180_index000 :
    MixedNaturalRow directData (180 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 180 0 535 (7,66) 1
  · change directData.mixedMaps[180]!.pairNumbers[0]! = 535
    rw [mixed_numbers_code180]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,66) 4 8 0 3 180
      masks007 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[180]!.signs[0]! = 1
    rw [mixed_signs_code180]
    decide
  · exact Or.inl rfl

theorem mixed_row_code180_index001 :
    MixedNaturalRow directData (180 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 180 1 2272 (33,61) 1
  · change directData.mixedMaps[180]!.pairNumbers[1]! = 2272
    rw [mixed_numbers_code180]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,61) 0 10 4 1 180
      masks033 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[180]!.signs[1]! = 1
    rw [mixed_signs_code180]
    decide
  · exact Or.inl rfl

theorem mixed_row_code180_index002 :
    MixedNaturalRow directData (180 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 180 2 2338 (34,60) 1
  · change directData.mixedMaps[180]!.pairNumbers[2]! = 2338
    rw [mixed_numbers_code180]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,60) 4 2 0 9 180
      masks034 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[180]!.signs[2]! = 1
    rw [mixed_signs_code180]
    decide
  · exact Or.inl rfl

theorem mixed_row_code180_index003 :
    MixedNaturalRow directData (180 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 180 3 4054 (60,34) 1
  · change directData.mixedMaps[180]!.pairNumbers[3]! = 4054
    rw [mixed_numbers_code180]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,34) 0 9 4 2 180
      masks060 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[180]!.signs[3]! = 1
    rw [mixed_signs_code180]
    decide
  · exact Or.inl rfl

theorem mixed_row_code180_index004 :
    MixedNaturalRow directData (180 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 180 4 4120 (61,33) 1
  · change directData.mixedMaps[180]!.pairNumbers[4]! = 4120
    rw [mixed_numbers_code180]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,33) 4 1 0 10 180
      masks061 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[180]!.signs[4]! = 1
    rw [mixed_signs_code180]
    decide
  · exact Or.inl rfl

theorem mixed_row_code180_index005 :
    MixedNaturalRow directData (180 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 180 5 4429 (66,7) 1
  · change directData.mixedMaps[180]!.pairNumbers[5]! = 4429
    rw [mixed_numbers_code180]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,7) 0 3 4 8 180
      masks066 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[180]!.signs[5]! = 1
    rw [mixed_signs_code180]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code180 :
    ∀ i : Fin ((mixedCoordinates directData).gram 180).dimension,
      MixedRowSound directData (180 : Fin 256) i := by
  apply mixed_rows_of_natural directData 180 6 mixed_dimension_code180
  intro j
  fin_cases j
  · exact mixed_row_code180_index000
  · exact mixed_row_code180_index001
  · exact mixed_row_code180_index002
  · exact mixed_row_code180_index003
  · exact mixed_row_code180_index004
  · exact mixed_row_code180_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
