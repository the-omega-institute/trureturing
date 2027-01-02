/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart11.holo_row_code235_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code235_index000 :
    HoloNaturalRow directData (235 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 235 0 878 (sortPair 14 45) 1
  · change directData.holoMaps[235]!.pairNumbers[0]! = 878
    rw [holo_numbers_code235]
    decide
  · exact row_decode_of_list_query directData 878 (sortPair 14 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 45) 8 12 3 2 235
      masks014 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[235]!.signs[0]! = 1
    rw [holo_signs_code235]
    decide
  · exact Or.inl rfl

theorem holo_row_code235_index001 :
    HoloNaturalRow directData (235 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 235 1 1393 (sortPair 25 43) 1
  · change directData.holoMaps[235]!.pairNumbers[1]! = 1393
    rw [holo_numbers_code235]
    decide
  · exact row_decode_of_list_query directData 1393 (sortPair 25 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 43) 10 10 1 4 235
      masks025 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[235]!.signs[1]! = 1
    rw [holo_signs_code235]
    decide
  · exact Or.inl rfl

theorem holo_row_code235_index002 :
    HoloNaturalRow directData (235 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 235 2 1547 (sortPair 29 39) 1
  · change directData.holoMaps[235]!.pairNumbers[2]! = 1547
    rw [holo_numbers_code235]
    decide
  · exact row_decode_of_list_query directData 1547 (sortPair 29 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 39) 2 6 9 8 235
      masks029 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[235]!.signs[2]! = 1
    rw [holo_signs_code235]
    decide
  · exact Or.inl rfl

theorem holo_rows_code235 :
    ∀ i : Fin ((holoCoordinates directData).gram 235).dimension,
      HoloRowSound directData (235 : Fin 256) i := by
  apply holo_rows_of_natural directData 235 3 holo_dimension_code235
  intro j
  fin_cases j
  · exact holo_row_code235_index000
  · exact holo_row_code235_index001
  · exact holo_row_code235_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code235_index000 :
    MixedNaturalRow directData (235 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 235 0 983 (14,45) 1
  · change directData.mixedMaps[235]!.pairNumbers[0]! = 983
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,45) 8 12 3 2 235
      masks014 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[0]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index001 :
    MixedNaturalRow directData (235 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 235 1 1718 (25,43) 1
  · change directData.mixedMaps[235]!.pairNumbers[1]! = 1718
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,43) 10 10 1 4 235
      masks025 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[1]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index002 :
    MixedNaturalRow directData (235 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 235 2 1982 (29,39) 1
  · change directData.mixedMaps[235]!.pairNumbers[2]! = 1982
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,39) 2 6 9 8 235
      masks029 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[2]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index003 :
    MixedNaturalRow directData (235 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 235 3 2642 (39,29) 1
  · change directData.mixedMaps[235]!.pairNumbers[3]! = 2642
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,29) 9 8 2 6 235
      masks039 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[3]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index004 :
    MixedNaturalRow directData (235 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 235 4 2906 (43,25) 1
  · change directData.mixedMaps[235]!.pairNumbers[4]! = 2906
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,25) 1 4 10 10 235
      masks043 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[4]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index005 :
    MixedNaturalRow directData (235 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 235 5 3029 (45,14) 1
  · change directData.mixedMaps[235]!.pairNumbers[5]! = 3029
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,14) 3 2 8 12 235
      masks045 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[5]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code235 :
    ∀ i : Fin ((mixedCoordinates directData).gram 235).dimension,
      MixedRowSound directData (235 : Fin 256) i := by
  apply mixed_rows_of_natural directData 235 6 mixed_dimension_code235
  intro j
  fin_cases j
  · exact mixed_row_code235_index000
  · exact mixed_row_code235_index001
  · exact mixed_row_code235_index002
  · exact mixed_row_code235_index003
  · exact mixed_row_code235_index004
  · exact mixed_row_code235_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
