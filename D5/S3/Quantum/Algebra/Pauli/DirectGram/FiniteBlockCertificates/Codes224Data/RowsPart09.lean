/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart09.holo_row_code233_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code233_index000 :
    HoloNaturalRow directData (233 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 233 0 879 (sortPair 14 46) 1
  · change directData.holoMaps[233]!.pairNumbers[0]! = 879
    rw [holo_numbers_code233]
    decide
  · exact row_decode_of_list_query directData 879 (sortPair 14 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 46) 8 12 1 2 233
      masks014 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[233]!.signs[0]! = 1
    rw [holo_signs_code233]
    decide
  · exact Or.inl rfl

theorem holo_row_code233_index001 :
    HoloNaturalRow directData (233 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 233 1 1659 (sortPair 32 43) 1
  · change directData.holoMaps[233]!.pairNumbers[1]! = 1659
    rw [holo_numbers_code233]
    decide
  · exact row_decode_of_list_query directData 1659 (sortPair 32 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 43) 8 10 1 4 233
      masks032 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[233]!.signs[1]! = 1
    rw [holo_signs_code233]
    decide
  · exact Or.inl rfl

theorem holo_row_code233_index002 :
    HoloNaturalRow directData (233 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 233 2 1785 (sortPair 36 39) 1
  · change directData.holoMaps[233]!.pairNumbers[2]! = 1785
    rw [holo_numbers_code233]
    decide
  · exact row_decode_of_list_query directData 1785 (sortPair 36 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 39) 0 6 9 8 233
      masks036 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[233]!.signs[2]! = 1
    rw [holo_signs_code233]
    decide
  · exact Or.inl rfl

theorem holo_rows_code233 :
    ∀ i : Fin ((holoCoordinates directData).gram 233).dimension,
      HoloRowSound directData (233 : Fin 256) i := by
  apply holo_rows_of_natural directData 233 3 holo_dimension_code233
  intro j
  fin_cases j
  · exact holo_row_code233_index000
  · exact holo_row_code233_index001
  · exact holo_row_code233_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code233_index000 :
    MixedNaturalRow directData (233 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 233 0 984 (14,46) 1
  · change directData.mixedMaps[233]!.pairNumbers[0]! = 984
    rw [mixed_numbers_code233]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,46) 8 12 1 2 233
      masks014 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[233]!.signs[0]! = 1
    rw [mixed_signs_code233]
    decide
  · exact Or.inl rfl

theorem mixed_row_code233_index001 :
    MixedNaturalRow directData (233 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 233 1 2187 (32,43) 1
  · change directData.mixedMaps[233]!.pairNumbers[1]! = 2187
    rw [mixed_numbers_code233]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,43) 8 10 1 4 233
      masks032 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[233]!.signs[1]! = 1
    rw [mixed_signs_code233]
    decide
  · exact Or.inl rfl

theorem mixed_row_code233_index002 :
    MixedNaturalRow directData (233 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 233 2 2451 (36,39) 1
  · change directData.mixedMaps[233]!.pairNumbers[2]! = 2451
    rw [mixed_numbers_code233]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,39) 0 6 9 8 233
      masks036 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[233]!.signs[2]! = 1
    rw [mixed_signs_code233]
    decide
  · exact Or.inl rfl

theorem mixed_row_code233_index003 :
    MixedNaturalRow directData (233 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 233 3 2649 (39,36) 1
  · change directData.mixedMaps[233]!.pairNumbers[3]! = 2649
    rw [mixed_numbers_code233]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,36) 9 8 0 6 233
      masks039 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[233]!.signs[3]! = 1
    rw [mixed_signs_code233]
    decide
  · exact Or.inl rfl

theorem mixed_row_code233_index004 :
    MixedNaturalRow directData (233 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 233 4 2913 (43,32) 1
  · change directData.mixedMaps[233]!.pairNumbers[4]! = 2913
    rw [mixed_numbers_code233]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,32) 1 4 8 10 233
      masks043 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[233]!.signs[4]! = 1
    rw [mixed_signs_code233]
    decide
  · exact Or.inl rfl

theorem mixed_row_code233_index005 :
    MixedNaturalRow directData (233 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 233 5 3096 (46,14) 1
  · change directData.mixedMaps[233]!.pairNumbers[5]! = 3096
    rw [mixed_numbers_code233]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,14) 1 2 8 12 233
      masks046 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[233]!.signs[5]! = 1
    rw [mixed_signs_code233]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code233 :
    ∀ i : Fin ((mixedCoordinates directData).gram 233).dimension,
      MixedRowSound directData (233 : Fin 256) i := by
  apply mixed_rows_of_natural directData 233 6 mixed_dimension_code233
  intro j
  fin_cases j
  · exact mixed_row_code233_index000
  · exact mixed_row_code233_index001
  · exact mixed_row_code233_index002
  · exact mixed_row_code233_index003
  · exact mixed_row_code233_index004
  · exact mixed_row_code233_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
