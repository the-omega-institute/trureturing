/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart05.holo_row_code165_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code165_index000 :
    HoloNaturalRow directData (165 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 165 0 487 (sortPair 7 46) 1
  · change directData.holoMaps[165]!.pairNumbers[0]! = 487
    rw [holo_numbers_code165]
    decide
  · exact row_decode_of_list_query directData 487 (sortPair 7 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 46) 4 8 1 2 165
      masks007 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[165]!.signs[0]! = 1
    rw [holo_signs_code165]
    decide
  · exact Or.inl rfl

theorem holo_row_code165_index001 :
    HoloNaturalRow directData (165 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 165 1 1691 (sortPair 33 41) 1
  · change directData.holoMaps[165]!.pairNumbers[1]! = 1691
    rw [holo_numbers_code165]
    decide
  · exact row_decode_of_list_query directData 1691 (sortPair 33 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 41) 0 10 5 0 165
      masks033 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[165]!.signs[1]! = 1
    rw [holo_signs_code165]
    decide
  · exact Or.inl rfl

theorem holo_row_code165_index002 :
    HoloNaturalRow directData (165 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 165 2 1723 (sortPair 34 40) 1
  · change directData.holoMaps[165]!.pairNumbers[2]! = 1723
    rw [holo_numbers_code165]
    decide
  · exact row_decode_of_list_query directData 1723 (sortPair 34 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 40) 4 2 1 8 165
      masks034 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[165]!.signs[2]! = 1
    rw [holo_signs_code165]
    decide
  · exact Or.inl rfl

theorem holo_rows_code165 :
    ∀ i : Fin ((holoCoordinates directData).gram 165).dimension,
      HoloRowSound directData (165 : Fin 256) i := by
  apply holo_rows_of_natural directData 165 3 holo_dimension_code165
  intro j
  fin_cases j
  · exact holo_row_code165_index000
  · exact holo_row_code165_index001
  · exact holo_row_code165_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code165_index000 :
    MixedNaturalRow directData (165 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 165 0 515 (7,46) 1
  · change directData.mixedMaps[165]!.pairNumbers[0]! = 515
    rw [mixed_numbers_code165]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,46) 4 8 1 2 165
      masks007 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[165]!.signs[0]! = 1
    rw [mixed_signs_code165]
    decide
  · exact Or.inl rfl

theorem mixed_row_code165_index001 :
    MixedNaturalRow directData (165 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 165 1 2252 (33,41) 1
  · change directData.mixedMaps[165]!.pairNumbers[1]! = 2252
    rw [mixed_numbers_code165]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,41) 0 10 5 0 165
      masks033 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[165]!.signs[1]! = 1
    rw [mixed_signs_code165]
    decide
  · exact Or.inl rfl

theorem mixed_row_code165_index002 :
    MixedNaturalRow directData (165 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 165 2 2318 (34,40) 1
  · change directData.mixedMaps[165]!.pairNumbers[2]! = 2318
    rw [mixed_numbers_code165]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,40) 4 2 1 8 165
      masks034 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[165]!.signs[2]! = 1
    rw [mixed_signs_code165]
    decide
  · exact Or.inl rfl

theorem mixed_row_code165_index003 :
    MixedNaturalRow directData (165 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 165 3 2714 (40,34) 1
  · change directData.mixedMaps[165]!.pairNumbers[3]! = 2714
    rw [mixed_numbers_code165]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,34) 1 8 4 2 165
      masks040 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[165]!.signs[3]! = 1
    rw [mixed_signs_code165]
    decide
  · exact Or.inl rfl

theorem mixed_row_code165_index004 :
    MixedNaturalRow directData (165 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 165 4 2780 (41,33) 1
  · change directData.mixedMaps[165]!.pairNumbers[4]! = 2780
    rw [mixed_numbers_code165]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,33) 5 0 0 10 165
      masks041 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[165]!.signs[4]! = 1
    rw [mixed_signs_code165]
    decide
  · exact Or.inl rfl

theorem mixed_row_code165_index005 :
    MixedNaturalRow directData (165 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 165 5 3089 (46,7) 1
  · change directData.mixedMaps[165]!.pairNumbers[5]! = 3089
    rw [mixed_numbers_code165]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,7) 1 2 4 8 165
      masks046 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[165]!.signs[5]! = 1
    rw [mixed_signs_code165]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code165 :
    ∀ i : Fin ((mixedCoordinates directData).gram 165).dimension,
      MixedRowSound directData (165 : Fin 256) i := by
  apply mixed_rows_of_natural directData 165 6 mixed_dimension_code165
  intro j
  fin_cases j
  · exact mixed_row_code165_index000
  · exact mixed_row_code165_index001
  · exact mixed_row_code165_index002
  · exact mixed_row_code165_index003
  · exact mixed_row_code165_index004
  · exact mixed_row_code165_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
