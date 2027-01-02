/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart15.holo_row_code111_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code111_index000 :
    HoloNaturalRow directData (111 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 111 0 603 (sortPair 9 45) 1
  · change directData.holoMaps[111]!.pairNumbers[0]! = 603
    rw [holo_numbers_code111]
    decide
  · exact row_decode_of_list_query directData 603 (sortPair 9 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 45) 12 4 3 2 111
      masks009 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[111]!.signs[0]! = 1
    rw [holo_signs_code111]
    decide
  · exact Or.inl rfl

theorem holo_row_code111_index001 :
    HoloNaturalRow directData (111 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 111 1 1350 (sortPair 24 42) 1
  · change directData.holoMaps[111]!.pairNumbers[1]! = 1350
    rw [holo_numbers_code111]
    decide
  · exact row_decode_of_list_query directData 1350 (sortPair 24 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 42) 10 2 5 4 111
      masks024 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[111]!.signs[1]! = 1
    rw [holo_signs_code111]
    decide
  · exact Or.inl rfl

theorem holo_row_code111_index002 :
    HoloNaturalRow directData (111 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 111 2 1508 (sortPair 28 38) 1
  · change directData.holoMaps[111]!.pairNumbers[2]! = 1508
    rw [holo_numbers_code111]
    decide
  · exact row_decode_of_list_query directData 1508 (sortPair 28 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 38) 6 6 9 0 111
      masks028 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[111]!.signs[2]! = 1
    rw [holo_signs_code111]
    decide
  · exact Or.inl rfl

theorem holo_rows_code111 :
    ∀ i : Fin ((holoCoordinates directData).gram 111).dimension,
      HoloRowSound directData (111 : Fin 256) i := by
  apply holo_rows_of_natural directData 111 3 holo_dimension_code111
  intro j
  fin_cases j
  · exact holo_row_code111_index000
  · exact holo_row_code111_index001
  · exact holo_row_code111_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code111_index000 :
    MixedNaturalRow directData (111 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 111 0 648 (9,45) 1
  · change directData.mixedMaps[111]!.pairNumbers[0]! = 648
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,45) 12 4 3 2 111
      masks009 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[0]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index001 :
    MixedNaturalRow directData (111 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 111 1 1650 (24,42) 1
  · change directData.mixedMaps[111]!.pairNumbers[1]! = 1650
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,42) 10 2 5 4 111
      masks024 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[1]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index002 :
    MixedNaturalRow directData (111 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 111 2 1914 (28,38) 1
  · change directData.mixedMaps[111]!.pairNumbers[2]! = 1914
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,38) 6 6 9 0 111
      masks028 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[2]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index003 :
    MixedNaturalRow directData (111 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 111 3 2574 (38,28) 1
  · change directData.mixedMaps[111]!.pairNumbers[3]! = 2574
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,28) 9 0 6 6 111
      masks038 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[3]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index004 :
    MixedNaturalRow directData (111 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 111 4 2838 (42,24) 1
  · change directData.mixedMaps[111]!.pairNumbers[4]! = 2838
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,24) 5 4 10 2 111
      masks042 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[4]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index005 :
    MixedNaturalRow directData (111 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 111 5 3024 (45,9) 1
  · change directData.mixedMaps[111]!.pairNumbers[5]! = 3024
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,9) 3 2 12 4 111
      masks045 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[5]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code111 :
    ∀ i : Fin ((mixedCoordinates directData).gram 111).dimension,
      MixedRowSound directData (111 : Fin 256) i := by
  apply mixed_rows_of_natural directData 111 6 mixed_dimension_code111
  intro j
  fin_cases j
  · exact mixed_row_code111_index000
  · exact mixed_row_code111_index001
  · exact mixed_row_code111_index002
  · exact mixed_row_code111_index003
  · exact mixed_row_code111_index004
  · exact mixed_row_code111_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
