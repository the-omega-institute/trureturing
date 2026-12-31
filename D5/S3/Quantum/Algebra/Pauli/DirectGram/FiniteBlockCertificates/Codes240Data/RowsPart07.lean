/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart07.holo_row_code247_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code247_index000 :
    HoloNaturalRow directData (247 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 247 0 726 (sortPair 11 55) 1
  · change directData.holoMaps[247]!.pairNumbers[0]! = 726
    rw [holo_numbers_code247]
    decide
  · exact row_decode_of_list_query directData 726 (sortPair 11 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 55) 4 12 3 3 247
      masks011 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[247]!.signs[0]! = 1
    rw [holo_signs_code247]
    decide
  · exact Or.inl rfl

theorem holo_row_code247_index001 :
    HoloNaturalRow directData (247 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 247 1 1443 (sortPair 26 52) 1
  · change directData.holoMaps[247]!.pairNumbers[1]! = 1443
    rw [holo_numbers_code247]
    decide
  · exact row_decode_of_list_query directData 1443 (sortPair 26 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 52) 2 10 5 5 247
      masks026 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[247]!.signs[1]! = 1
    rw [holo_signs_code247]
    decide
  · exact Or.inl rfl

theorem holo_row_code247_index002 :
    HoloNaturalRow directData (247 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 247 2 1520 (sortPair 28 50) 1
  · change directData.holoMaps[247]!.pairNumbers[2]! = 1520
    rw [holo_numbers_code247]
    decide
  · exact row_decode_of_list_query directData 1520 (sortPair 28 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 50) 6 6 1 9 247
      masks028 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[247]!.signs[2]! = 1
    rw [holo_signs_code247]
    decide
  · exact Or.inl rfl

theorem holo_rows_code247 :
    ∀ i : Fin ((holoCoordinates directData).gram 247).dimension,
      HoloRowSound directData (247 : Fin 256) i := by
  apply holo_rows_of_natural directData 247 3 holo_dimension_code247
  intro j
  fin_cases j
  · exact holo_row_code247_index000
  · exact holo_row_code247_index001
  · exact holo_row_code247_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code247_index000 :
    MixedNaturalRow directData (247 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 247 0 792 (11,55) 1
  · change directData.mixedMaps[247]!.pairNumbers[0]! = 792
    rw [mixed_numbers_code247]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,55) 4 12 3 3 247
      masks011 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[247]!.signs[0]! = 1
    rw [mixed_signs_code247]
    decide
  · exact Or.inl rfl

theorem mixed_row_code247_index001 :
    MixedNaturalRow directData (247 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 247 1 1794 (26,52) 1
  · change directData.mixedMaps[247]!.pairNumbers[1]! = 1794
    rw [mixed_numbers_code247]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,52) 2 10 5 5 247
      masks026 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[247]!.signs[1]! = 1
    rw [mixed_signs_code247]
    decide
  · exact Or.inl rfl

theorem mixed_row_code247_index002 :
    MixedNaturalRow directData (247 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 247 2 1926 (28,50) 1
  · change directData.mixedMaps[247]!.pairNumbers[2]! = 1926
    rw [mixed_numbers_code247]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,50) 6 6 1 9 247
      masks028 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[247]!.signs[2]! = 1
    rw [mixed_signs_code247]
    decide
  · exact Or.inl rfl

theorem mixed_row_code247_index003 :
    MixedNaturalRow directData (247 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 247 3 3378 (50,28) 1
  · change directData.mixedMaps[247]!.pairNumbers[3]! = 3378
    rw [mixed_numbers_code247]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,28) 1 9 6 6 247
      masks050 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[247]!.signs[3]! = 1
    rw [mixed_signs_code247]
    decide
  · exact Or.inl rfl

theorem mixed_row_code247_index004 :
    MixedNaturalRow directData (247 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 247 4 3510 (52,26) 1
  · change directData.mixedMaps[247]!.pairNumbers[4]! = 3510
    rw [mixed_numbers_code247]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,26) 5 5 2 10 247
      masks052 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[247]!.signs[4]! = 1
    rw [mixed_signs_code247]
    decide
  · exact Or.inl rfl

theorem mixed_row_code247_index005 :
    MixedNaturalRow directData (247 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 247 5 3696 (55,11) 1
  · change directData.mixedMaps[247]!.pairNumbers[5]! = 3696
    rw [mixed_numbers_code247]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,11) 3 3 4 12 247
      masks055 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[247]!.signs[5]! = 1
    rw [mixed_signs_code247]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code247 :
    ∀ i : Fin ((mixedCoordinates directData).gram 247).dimension,
      MixedRowSound directData (247 : Fin 256) i := by
  apply mixed_rows_of_natural directData 247 6 mixed_dimension_code247
  intro j
  fin_cases j
  · exact mixed_row_code247_index000
  · exact mixed_row_code247_index001
  · exact mixed_row_code247_index002
  · exact mixed_row_code247_index003
  · exact mixed_row_code247_index004
  · exact mixed_row_code247_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
