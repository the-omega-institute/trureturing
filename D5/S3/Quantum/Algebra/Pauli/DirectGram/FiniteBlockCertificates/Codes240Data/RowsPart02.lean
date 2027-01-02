/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart02.holo_row_code242_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code242_index000 :
    HoloNaturalRow directData (242 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 242 0 950 (sortPair 15 65) 1
  · change directData.holoMaps[242]!.pairNumbers[0]! = 950
    rw [holo_numbers_code242]
    decide
  · exact row_decode_of_list_query directData 950 (sortPair 15 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 65) 0 12 2 3 242
      masks015 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[242]!.signs[0]! = 1
    rw [holo_signs_code242]
    decide
  · exact Or.inl rfl

theorem holo_row_code242_index001 :
    HoloNaturalRow directData (242 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 242 1 1454 (sortPair 26 63) 1
  · change directData.holoMaps[242]!.pairNumbers[1]! = 1454
    rw [holo_numbers_code242]
    decide
  · exact row_decode_of_list_query directData 1454 (sortPair 26 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 63) 2 10 0 5 242
      masks026 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[242]!.signs[1]! = 1
    rw [holo_signs_code242]
    decide
  · exact Or.inl rfl

theorem holo_row_code242_index002 :
    HoloNaturalRow directData (242 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 242 2 1568 (sortPair 29 60) 1
  · change directData.holoMaps[242]!.pairNumbers[2]! = 1568
    rw [holo_numbers_code242]
    decide
  · exact row_decode_of_list_query directData 1568 (sortPair 29 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 60) 2 6 0 9 242
      masks029 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[242]!.signs[2]! = 1
    rw [holo_signs_code242]
    decide
  · exact Or.inl rfl

theorem holo_rows_code242 :
    ∀ i : Fin ((holoCoordinates directData).gram 242).dimension,
      HoloRowSound directData (242 : Fin 256) i := by
  apply holo_rows_of_natural directData 242 3 holo_dimension_code242
  intro j
  fin_cases j
  · exact holo_row_code242_index000
  · exact holo_row_code242_index001
  · exact holo_row_code242_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code242_index000 :
    MixedNaturalRow directData (242 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 242 0 1070 (15,65) 1
  · change directData.mixedMaps[242]!.pairNumbers[0]! = 1070
    rw [mixed_numbers_code242]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,65) 0 12 2 3 242
      masks015 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[242]!.signs[0]! = 1
    rw [mixed_signs_code242]
    decide
  · exact Or.inl rfl

theorem mixed_row_code242_index001 :
    MixedNaturalRow directData (242 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 242 1 1805 (26,63) 1
  · change directData.mixedMaps[242]!.pairNumbers[1]! = 1805
    rw [mixed_numbers_code242]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,63) 2 10 0 5 242
      masks026 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[242]!.signs[1]! = 1
    rw [mixed_signs_code242]
    decide
  · exact Or.inl rfl

theorem mixed_row_code242_index002 :
    MixedNaturalRow directData (242 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 242 2 2003 (29,60) 1
  · change directData.mixedMaps[242]!.pairNumbers[2]! = 2003
    rw [mixed_numbers_code242]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,60) 2 6 0 9 242
      masks029 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[242]!.signs[2]! = 1
    rw [mixed_signs_code242]
    decide
  · exact Or.inl rfl

theorem mixed_row_code242_index003 :
    MixedNaturalRow directData (242 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 242 3 4049 (60,29) 1
  · change directData.mixedMaps[242]!.pairNumbers[3]! = 4049
    rw [mixed_numbers_code242]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,29) 0 9 2 6 242
      masks060 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[242]!.signs[3]! = 1
    rw [mixed_signs_code242]
    decide
  · exact Or.inl rfl

theorem mixed_row_code242_index004 :
    MixedNaturalRow directData (242 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 242 4 4247 (63,26) 1
  · change directData.mixedMaps[242]!.pairNumbers[4]! = 4247
    rw [mixed_numbers_code242]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,26) 0 5 2 10 242
      masks063 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[242]!.signs[4]! = 1
    rw [mixed_signs_code242]
    decide
  · exact Or.inl rfl

theorem mixed_row_code242_index005 :
    MixedNaturalRow directData (242 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 242 5 4370 (65,15) 1
  · change directData.mixedMaps[242]!.pairNumbers[5]! = 4370
    rw [mixed_numbers_code242]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,15) 2 3 0 12 242
      masks065 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[242]!.signs[5]! = 1
    rw [mixed_signs_code242]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code242 :
    ∀ i : Fin ((mixedCoordinates directData).gram 242).dimension,
      MixedRowSound directData (242 : Fin 256) i := by
  apply mixed_rows_of_natural directData 242 6 mixed_dimension_code242
  intro j
  fin_cases j
  · exact mixed_row_code242_index000
  · exact mixed_row_code242_index001
  · exact mixed_row_code242_index002
  · exact mixed_row_code242_index003
  · exact mixed_row_code242_index004
  · exact mixed_row_code242_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
