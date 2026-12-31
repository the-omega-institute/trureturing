/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart07.holo_row_code215_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code215_index000 :
    HoloNaturalRow directData (215 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 215 0 725 (sortPair 11 54) 1
  · change directData.holoMaps[215]!.pairNumbers[0]! = 725
    rw [holo_numbers_code215]
    decide
  · exact row_decode_of_list_query directData 725 (sortPair 11 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 54) 4 12 3 1 215
      masks011 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[215]!.signs[0]! = 1
    rw [holo_signs_code215]
    decide
  · exact Or.inl rfl

theorem holo_row_code215_index001 :
    HoloNaturalRow directData (215 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 215 1 1135 (sortPair 19 52) 1
  · change directData.holoMaps[215]!.pairNumbers[1]! = 1135
    rw [holo_numbers_code215]
    decide
  · exact row_decode_of_list_query directData 1135 (sortPair 19 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 52) 2 8 5 5 215
      masks019 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[215]!.signs[1]! = 1
    rw [holo_signs_code215]
    decide
  · exact Or.inl rfl

theorem holo_row_code215_index002 :
    HoloNaturalRow directData (215 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 215 2 1226 (sortPair 21 50) 1
  · change directData.holoMaps[215]!.pairNumbers[2]! = 1226
    rw [holo_numbers_code215]
    decide
  · exact row_decode_of_list_query directData 1226 (sortPair 21 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 50) 6 4 1 9 215
      masks021 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[215]!.signs[2]! = 1
    rw [holo_signs_code215]
    decide
  · exact Or.inl rfl

theorem holo_rows_code215 :
    ∀ i : Fin ((holoCoordinates directData).gram 215).dimension,
      HoloRowSound directData (215 : Fin 256) i := by
  apply holo_rows_of_natural directData 215 3 holo_dimension_code215
  intro j
  fin_cases j
  · exact holo_row_code215_index000
  · exact holo_row_code215_index001
  · exact holo_row_code215_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code215_index000 :
    MixedNaturalRow directData (215 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 215 0 791 (11,54) 1
  · change directData.mixedMaps[215]!.pairNumbers[0]! = 791
    rw [mixed_numbers_code215]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,54) 4 12 3 1 215
      masks011 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[215]!.signs[0]! = 1
    rw [mixed_signs_code215]
    decide
  · exact Or.inl rfl

theorem mixed_row_code215_index001 :
    MixedNaturalRow directData (215 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 215 1 1325 (19,52) 1
  · change directData.mixedMaps[215]!.pairNumbers[1]! = 1325
    rw [mixed_numbers_code215]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,52) 2 8 5 5 215
      masks019 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[215]!.signs[1]! = 1
    rw [mixed_signs_code215]
    decide
  · exact Or.inl rfl

theorem mixed_row_code215_index002 :
    MixedNaturalRow directData (215 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 215 2 1457 (21,50) 1
  · change directData.mixedMaps[215]!.pairNumbers[2]! = 1457
    rw [mixed_numbers_code215]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,50) 6 4 1 9 215
      masks021 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[215]!.signs[2]! = 1
    rw [mixed_signs_code215]
    decide
  · exact Or.inl rfl

theorem mixed_row_code215_index003 :
    MixedNaturalRow directData (215 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 215 3 3371 (50,21) 1
  · change directData.mixedMaps[215]!.pairNumbers[3]! = 3371
    rw [mixed_numbers_code215]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,21) 1 9 6 4 215
      masks050 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[215]!.signs[3]! = 1
    rw [mixed_signs_code215]
    decide
  · exact Or.inl rfl

theorem mixed_row_code215_index004 :
    MixedNaturalRow directData (215 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 215 4 3503 (52,19) 1
  · change directData.mixedMaps[215]!.pairNumbers[4]! = 3503
    rw [mixed_numbers_code215]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,19) 5 5 2 8 215
      masks052 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[215]!.signs[4]! = 1
    rw [mixed_signs_code215]
    decide
  · exact Or.inl rfl

theorem mixed_row_code215_index005 :
    MixedNaturalRow directData (215 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 215 5 3629 (54,11) 1
  · change directData.mixedMaps[215]!.pairNumbers[5]! = 3629
    rw [mixed_numbers_code215]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,11) 3 1 4 12 215
      masks054 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[215]!.signs[5]! = 1
    rw [mixed_signs_code215]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code215 :
    ∀ i : Fin ((mixedCoordinates directData).gram 215).dimension,
      MixedRowSound directData (215 : Fin 256) i := by
  apply mixed_rows_of_natural directData 215 6 mixed_dimension_code215
  intro j
  fin_cases j
  · exact mixed_row_code215_index000
  · exact mixed_row_code215_index001
  · exact mixed_row_code215_index002
  · exact mixed_row_code215_index003
  · exact mixed_row_code215_index004
  · exact mixed_row_code215_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
