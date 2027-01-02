/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart15.holo_row_code239_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code239_index000 :
    HoloNaturalRow directData (239 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 239 0 660 (sortPair 10 45) 1
  · change directData.holoMaps[239]!.pairNumbers[0]! = 660
    rw [holo_numbers_code239]
    decide
  · exact row_decode_of_list_query directData 660 (sortPair 10 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 45) 12 12 3 2 239
      masks010 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[239]!.signs[0]! = 1
    rw [holo_signs_code239]
    decide
  · exact Or.inl rfl

theorem holo_row_code239_index001 :
    HoloNaturalRow directData (239 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 239 1 1392 (sortPair 25 42) 1
  · change directData.holoMaps[239]!.pairNumbers[1]! = 1392
    rw [holo_numbers_code239]
    decide
  · exact row_decode_of_list_query directData 1392 (sortPair 25 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 42) 10 10 5 4 239
      masks025 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[239]!.signs[1]! = 1
    rw [holo_signs_code239]
    decide
  · exact Or.inl rfl

theorem holo_row_code239_index002 :
    HoloNaturalRow directData (239 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 239 2 1509 (sortPair 28 39) 1
  · change directData.holoMaps[239]!.pairNumbers[2]! = 1509
    rw [holo_numbers_code239]
    decide
  · exact row_decode_of_list_query directData 1509 (sortPair 28 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 39) 6 6 9 8 239
      masks028 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[239]!.signs[2]! = 1
    rw [holo_signs_code239]
    decide
  · exact Or.inl rfl

theorem holo_rows_code239 :
    ∀ i : Fin ((holoCoordinates directData).gram 239).dimension,
      HoloRowSound directData (239 : Fin 256) i := by
  apply holo_rows_of_natural directData 239 3 holo_dimension_code239
  intro j
  fin_cases j
  · exact holo_row_code239_index000
  · exact holo_row_code239_index001
  · exact holo_row_code239_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code239_index000 :
    MixedNaturalRow directData (239 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 239 0 715 (10,45) 1
  · change directData.mixedMaps[239]!.pairNumbers[0]! = 715
    rw [mixed_numbers_code239]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,45) 12 12 3 2 239
      masks010 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[239]!.signs[0]! = 1
    rw [mixed_signs_code239]
    decide
  · exact Or.inl rfl

theorem mixed_row_code239_index001 :
    MixedNaturalRow directData (239 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 239 1 1717 (25,42) 1
  · change directData.mixedMaps[239]!.pairNumbers[1]! = 1717
    rw [mixed_numbers_code239]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,42) 10 10 5 4 239
      masks025 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[239]!.signs[1]! = 1
    rw [mixed_signs_code239]
    decide
  · exact Or.inl rfl

theorem mixed_row_code239_index002 :
    MixedNaturalRow directData (239 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 239 2 1915 (28,39) 1
  · change directData.mixedMaps[239]!.pairNumbers[2]! = 1915
    rw [mixed_numbers_code239]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,39) 6 6 9 8 239
      masks028 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[239]!.signs[2]! = 1
    rw [mixed_signs_code239]
    decide
  · exact Or.inl rfl

theorem mixed_row_code239_index003 :
    MixedNaturalRow directData (239 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 239 3 2641 (39,28) 1
  · change directData.mixedMaps[239]!.pairNumbers[3]! = 2641
    rw [mixed_numbers_code239]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,28) 9 8 6 6 239
      masks039 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[239]!.signs[3]! = 1
    rw [mixed_signs_code239]
    decide
  · exact Or.inl rfl

theorem mixed_row_code239_index004 :
    MixedNaturalRow directData (239 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 239 4 2839 (42,25) 1
  · change directData.mixedMaps[239]!.pairNumbers[4]! = 2839
    rw [mixed_numbers_code239]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,25) 5 4 10 10 239
      masks042 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[239]!.signs[4]! = 1
    rw [mixed_signs_code239]
    decide
  · exact Or.inl rfl

theorem mixed_row_code239_index005 :
    MixedNaturalRow directData (239 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 239 5 3025 (45,10) 1
  · change directData.mixedMaps[239]!.pairNumbers[5]! = 3025
    rw [mixed_numbers_code239]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,10) 3 2 12 12 239
      masks045 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[239]!.signs[5]! = 1
    rw [mixed_signs_code239]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code239 :
    ∀ i : Fin ((mixedCoordinates directData).gram 239).dimension,
      MixedRowSound directData (239 : Fin 256) i := by
  apply mixed_rows_of_natural directData 239 6 mixed_dimension_code239
  intro j
  fin_cases j
  · exact mixed_row_code239_index000
  · exact mixed_row_code239_index001
  · exact mixed_row_code239_index002
  · exact mixed_row_code239_index003
  · exact mixed_row_code239_index004
  · exact mixed_row_code239_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
