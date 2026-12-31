/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart07.holo_row_code231_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code231_index000 :
    HoloNaturalRow directData (231 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 231 0 716 (sortPair 11 45) 1
  · change directData.holoMaps[231]!.pairNumbers[0]! = 716
    rw [holo_numbers_code231]
    decide
  · exact row_decode_of_list_query directData 716 (sortPair 11 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 45) 4 12 3 2 231
      masks011 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[231]!.signs[0]! = 1
    rw [holo_signs_code231]
    decide
  · exact Or.inl rfl

theorem holo_row_code231_index001 :
    HoloNaturalRow directData (231 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 231 1 1433 (sortPair 26 42) 1
  · change directData.holoMaps[231]!.pairNumbers[1]! = 1433
    rw [holo_numbers_code231]
    decide
  · exact row_decode_of_list_query directData 1433 (sortPair 26 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 42) 2 10 5 4 231
      masks026 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[231]!.signs[1]! = 1
    rw [holo_signs_code231]
    decide
  · exact Or.inl rfl

theorem holo_row_code231_index002 :
    HoloNaturalRow directData (231 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 231 2 1510 (sortPair 28 40) 1
  · change directData.holoMaps[231]!.pairNumbers[2]! = 1510
    rw [holo_numbers_code231]
    decide
  · exact row_decode_of_list_query directData 1510 (sortPair 28 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 40) 6 6 1 8 231
      masks028 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[231]!.signs[2]! = 1
    rw [holo_signs_code231]
    decide
  · exact Or.inl rfl

theorem holo_rows_code231 :
    ∀ i : Fin ((holoCoordinates directData).gram 231).dimension,
      HoloRowSound directData (231 : Fin 256) i := by
  apply holo_rows_of_natural directData 231 3 holo_dimension_code231
  intro j
  fin_cases j
  · exact holo_row_code231_index000
  · exact holo_row_code231_index001
  · exact holo_row_code231_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code231_index000 :
    MixedNaturalRow directData (231 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 231 0 782 (11,45) 1
  · change directData.mixedMaps[231]!.pairNumbers[0]! = 782
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,45) 4 12 3 2 231
      masks011 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[0]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index001 :
    MixedNaturalRow directData (231 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 231 1 1784 (26,42) 1
  · change directData.mixedMaps[231]!.pairNumbers[1]! = 1784
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,42) 2 10 5 4 231
      masks026 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[1]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index002 :
    MixedNaturalRow directData (231 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 231 2 1916 (28,40) 1
  · change directData.mixedMaps[231]!.pairNumbers[2]! = 1916
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,40) 6 6 1 8 231
      masks028 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[2]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index003 :
    MixedNaturalRow directData (231 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 231 3 2708 (40,28) 1
  · change directData.mixedMaps[231]!.pairNumbers[3]! = 2708
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,28) 1 8 6 6 231
      masks040 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[3]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index004 :
    MixedNaturalRow directData (231 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 231 4 2840 (42,26) 1
  · change directData.mixedMaps[231]!.pairNumbers[4]! = 2840
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,26) 5 4 2 10 231
      masks042 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[4]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index005 :
    MixedNaturalRow directData (231 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 231 5 3026 (45,11) 1
  · change directData.mixedMaps[231]!.pairNumbers[5]! = 3026
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,11) 3 2 4 12 231
      masks045 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[5]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code231 :
    ∀ i : Fin ((mixedCoordinates directData).gram 231).dimension,
      MixedRowSound directData (231 : Fin 256) i := by
  apply mixed_rows_of_natural directData 231 6 mixed_dimension_code231
  intro j
  fin_cases j
  · exact mixed_row_code231_index000
  · exact mixed_row_code231_index001
  · exact mixed_row_code231_index002
  · exact mixed_row_code231_index003
  · exact mixed_row_code231_index004
  · exact mixed_row_code231_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
