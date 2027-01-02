/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart09.holo_row_code121_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code121_index000 :
    HoloNaturalRow directData (121 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 121 0 836 (sortPair 13 56) 1
  · change directData.holoMaps[121]!.pairNumbers[0]! = 836
    rw [holo_numbers_code121]
    decide
  · exact row_decode_of_list_query directData 836 (sortPair 13 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 56) 8 4 1 3 121
      masks013 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[121]!.signs[0]! = 1
    rw [holo_signs_code121]
    decide
  · exact Or.inl rfl

theorem holo_row_code121_index001 :
    HoloNaturalRow directData (121 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 121 1 1634 (sortPair 31 53) 1
  · change directData.holoMaps[121]!.pairNumbers[1]! = 1634
    rw [holo_numbers_code121]
    decide
  · exact row_decode_of_list_query directData 1634 (sortPair 31 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 53) 8 2 1 5 121
      masks031 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[121]!.signs[1]! = 1
    rw [holo_signs_code121]
    decide
  · exact Or.inl rfl

theorem holo_row_code121_index002 :
    HoloNaturalRow directData (121 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 121 2 1794 (sortPair 36 48) 1
  · change directData.holoMaps[121]!.pairNumbers[2]! = 1794
    rw [holo_numbers_code121]
    decide
  · exact row_decode_of_list_query directData 1794 (sortPair 36 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 48) 0 6 9 1 121
      masks036 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[121]!.signs[2]! = 1
    rw [holo_signs_code121]
    decide
  · exact Or.inl rfl

theorem holo_rows_code121 :
    ∀ i : Fin ((holoCoordinates directData).gram 121).dimension,
      HoloRowSound directData (121 : Fin 256) i := by
  apply holo_rows_of_natural directData 121 3 holo_dimension_code121
  intro j
  fin_cases j
  · exact holo_row_code121_index000
  · exact holo_row_code121_index001
  · exact holo_row_code121_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code121_index000 :
    MixedNaturalRow directData (121 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 121 0 927 (13,56) 1
  · change directData.mixedMaps[121]!.pairNumbers[0]! = 927
    rw [mixed_numbers_code121]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,56) 8 4 1 3 121
      masks013 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[121]!.signs[0]! = 1
    rw [mixed_signs_code121]
    decide
  · exact Or.inl rfl

theorem mixed_row_code121_index001 :
    MixedNaturalRow directData (121 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 121 1 2130 (31,53) 1
  · change directData.mixedMaps[121]!.pairNumbers[1]! = 2130
    rw [mixed_numbers_code121]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,53) 8 2 1 5 121
      masks031 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[121]!.signs[1]! = 1
    rw [mixed_signs_code121]
    decide
  · exact Or.inl rfl

theorem mixed_row_code121_index002 :
    MixedNaturalRow directData (121 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 121 2 2460 (36,48) 1
  · change directData.mixedMaps[121]!.pairNumbers[2]! = 2460
    rw [mixed_numbers_code121]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,48) 0 6 9 1 121
      masks036 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[121]!.signs[2]! = 1
    rw [mixed_signs_code121]
    decide
  · exact Or.inl rfl

theorem mixed_row_code121_index003 :
    MixedNaturalRow directData (121 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 121 3 3252 (48,36) 1
  · change directData.mixedMaps[121]!.pairNumbers[3]! = 3252
    rw [mixed_numbers_code121]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,36) 9 1 0 6 121
      masks048 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[121]!.signs[3]! = 1
    rw [mixed_signs_code121]
    decide
  · exact Or.inl rfl

theorem mixed_row_code121_index004 :
    MixedNaturalRow directData (121 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 121 4 3582 (53,31) 1
  · change directData.mixedMaps[121]!.pairNumbers[4]! = 3582
    rw [mixed_numbers_code121]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,31) 1 5 8 2 121
      masks053 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[121]!.signs[4]! = 1
    rw [mixed_signs_code121]
    decide
  · exact Or.inl rfl

theorem mixed_row_code121_index005 :
    MixedNaturalRow directData (121 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 121 5 3765 (56,13) 1
  · change directData.mixedMaps[121]!.pairNumbers[5]! = 3765
    rw [mixed_numbers_code121]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,13) 1 3 8 4 121
      masks056 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[121]!.signs[5]! = 1
    rw [mixed_signs_code121]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code121 :
    ∀ i : Fin ((mixedCoordinates directData).gram 121).dimension,
      MixedRowSound directData (121 : Fin 256) i := by
  apply mixed_rows_of_natural directData 121 6 mixed_dimension_code121
  intro j
  fin_cases j
  · exact mixed_row_code121_index000
  · exact mixed_row_code121_index001
  · exact mixed_row_code121_index002
  · exact mixed_row_code121_index003
  · exact mixed_row_code121_index004
  · exact mixed_row_code121_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
