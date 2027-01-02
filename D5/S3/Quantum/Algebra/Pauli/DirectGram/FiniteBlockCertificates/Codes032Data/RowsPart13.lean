/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart13.holo_row_code047_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code047_index000 :
    HoloNaturalRow directData (47 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 47 0 365 (sortPair 5 45) 1
  · change directData.holoMaps[47]!.pairNumbers[0]! = 365
    rw [holo_numbers_code047]
    decide
  · exact row_decode_of_list_query directData 365 (sortPair 5 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 45) 12 0 3 2 47
      masks005 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[47]!.signs[0]! = 1
    rw [holo_signs_code047]
    decide
  · exact Or.inl rfl

theorem holo_row_code047_index001 :
    HoloNaturalRow directData (47 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 47 1 1349 (sortPair 24 41) 1
  · change directData.holoMaps[47]!.pairNumbers[1]! = 1349
    rw [holo_numbers_code047]
    decide
  · exact row_decode_of_list_query directData 1349 (sortPair 24 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 41) 10 2 5 0 47
      masks024 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[47]!.signs[1]! = 1
    rw [holo_signs_code047]
    decide
  · exact Or.inl rfl

theorem holo_row_code047_index002 :
    HoloNaturalRow directData (47 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 47 2 1469 (sortPair 27 38) 1
  · change directData.holoMaps[47]!.pairNumbers[2]! = 1469
    rw [holo_numbers_code047]
    decide
  · exact row_decode_of_list_query directData 1469 (sortPair 27 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 38) 6 2 9 0 47
      masks027 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[47]!.signs[2]! = 1
    rw [holo_signs_code047]
    decide
  · exact Or.inl rfl

theorem holo_rows_code047 :
    ∀ i : Fin ((holoCoordinates directData).gram 47).dimension,
      HoloRowSound directData (47 : Fin 256) i := by
  apply holo_rows_of_natural directData 47 3 holo_dimension_code047
  intro j
  fin_cases j
  · exact holo_row_code047_index000
  · exact holo_row_code047_index001
  · exact holo_row_code047_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code047_index000 :
    MixedNaturalRow directData (47 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 47 0 380 (5,45) 1
  · change directData.mixedMaps[47]!.pairNumbers[0]! = 380
    rw [mixed_numbers_code047]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,45) 12 0 3 2 47
      masks005 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[47]!.signs[0]! = 1
    rw [mixed_signs_code047]
    decide
  · exact Or.inl rfl

theorem mixed_row_code047_index001 :
    MixedNaturalRow directData (47 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 47 1 1649 (24,41) 1
  · change directData.mixedMaps[47]!.pairNumbers[1]! = 1649
    rw [mixed_numbers_code047]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,41) 10 2 5 0 47
      masks024 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[47]!.signs[1]! = 1
    rw [mixed_signs_code047]
    decide
  · exact Or.inl rfl

theorem mixed_row_code047_index002 :
    MixedNaturalRow directData (47 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 47 2 1847 (27,38) 1
  · change directData.mixedMaps[47]!.pairNumbers[2]! = 1847
    rw [mixed_numbers_code047]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,38) 6 2 9 0 47
      masks027 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[47]!.signs[2]! = 1
    rw [mixed_signs_code047]
    decide
  · exact Or.inl rfl

theorem mixed_row_code047_index003 :
    MixedNaturalRow directData (47 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 47 3 2573 (38,27) 1
  · change directData.mixedMaps[47]!.pairNumbers[3]! = 2573
    rw [mixed_numbers_code047]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,27) 9 0 6 2 47
      masks038 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[47]!.signs[3]! = 1
    rw [mixed_signs_code047]
    decide
  · exact Or.inl rfl

theorem mixed_row_code047_index004 :
    MixedNaturalRow directData (47 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 47 4 2771 (41,24) 1
  · change directData.mixedMaps[47]!.pairNumbers[4]! = 2771
    rw [mixed_numbers_code047]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,24) 5 0 10 2 47
      masks041 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[47]!.signs[4]! = 1
    rw [mixed_signs_code047]
    decide
  · exact Or.inl rfl

theorem mixed_row_code047_index005 :
    MixedNaturalRow directData (47 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 47 5 3020 (45,5) 1
  · change directData.mixedMaps[47]!.pairNumbers[5]! = 3020
    rw [mixed_numbers_code047]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,5) 3 2 12 0 47
      masks045 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[47]!.signs[5]! = 1
    rw [mixed_signs_code047]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code047 :
    ∀ i : Fin ((mixedCoordinates directData).gram 47).dimension,
      MixedRowSound directData (47 : Fin 256) i := by
  apply mixed_rows_of_natural directData 47 6 mixed_dimension_code047
  intro j
  fin_cases j
  · exact mixed_row_code047_index000
  · exact mixed_row_code047_index001
  · exact mixed_row_code047_index002
  · exact mixed_row_code047_index003
  · exact mixed_row_code047_index004
  · exact mixed_row_code047_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
