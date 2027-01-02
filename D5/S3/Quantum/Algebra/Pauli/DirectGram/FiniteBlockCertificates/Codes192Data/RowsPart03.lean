/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart03.holo_row_code195_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code195_index000 :
    HoloNaturalRow directData (195 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 195 0 929 (sortPair 15 44) 1
  · change directData.holoMaps[195]!.pairNumbers[0]! = 929
    rw [holo_numbers_code195]
    decide
  · exact row_decode_of_list_query directData 929 (sortPair 15 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 44) 0 12 3 0 195
      masks015 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[195]!.signs[0]! = 1
    rw [holo_signs_code195]
    decide
  · exact Or.inl rfl

theorem holo_row_code195_index001 :
    HoloNaturalRow directData (195 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 195 1 1126 (sortPair 19 43) 1
  · change directData.holoMaps[195]!.pairNumbers[1]! = 1126
    rw [holo_numbers_code195]
    decide
  · exact row_decode_of_list_query directData 1126 (sortPair 19 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 43) 2 8 1 4 195
      masks019 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[195]!.signs[1]! = 1
    rw [holo_signs_code195]
    decide
  · exact Or.inl rfl

theorem holo_row_code195_index002 :
    HoloNaturalRow directData (195 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 195 2 1261 (sortPair 22 40) 1
  · change directData.holoMaps[195]!.pairNumbers[2]! = 1261
    rw [holo_numbers_code195]
    decide
  · exact row_decode_of_list_query directData 1261 (sortPair 22 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 40) 2 4 1 8 195
      masks022 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[195]!.signs[2]! = 1
    rw [holo_signs_code195]
    decide
  · exact Or.inl rfl

theorem holo_rows_code195 :
    ∀ i : Fin ((holoCoordinates directData).gram 195).dimension,
      HoloRowSound directData (195 : Fin 256) i := by
  apply holo_rows_of_natural directData 195 3 holo_dimension_code195
  intro j
  fin_cases j
  · exact holo_row_code195_index000
  · exact holo_row_code195_index001
  · exact holo_row_code195_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code195_index000 :
    MixedNaturalRow directData (195 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 195 0 1049 (15,44) 1
  · change directData.mixedMaps[195]!.pairNumbers[0]! = 1049
    rw [mixed_numbers_code195]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,44) 0 12 3 0 195
      masks015 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[195]!.signs[0]! = 1
    rw [mixed_signs_code195]
    decide
  · exact Or.inl rfl

theorem mixed_row_code195_index001 :
    MixedNaturalRow directData (195 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 195 1 1316 (19,43) 1
  · change directData.mixedMaps[195]!.pairNumbers[1]! = 1316
    rw [mixed_numbers_code195]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,43) 2 8 1 4 195
      masks019 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[195]!.signs[1]! = 1
    rw [mixed_signs_code195]
    decide
  · exact Or.inl rfl

theorem mixed_row_code195_index002 :
    MixedNaturalRow directData (195 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 195 2 1514 (22,40) 1
  · change directData.mixedMaps[195]!.pairNumbers[2]! = 1514
    rw [mixed_numbers_code195]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,40) 2 4 1 8 195
      masks022 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[195]!.signs[2]! = 1
    rw [mixed_signs_code195]
    decide
  · exact Or.inl rfl

theorem mixed_row_code195_index003 :
    MixedNaturalRow directData (195 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 195 3 2702 (40,22) 1
  · change directData.mixedMaps[195]!.pairNumbers[3]! = 2702
    rw [mixed_numbers_code195]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,22) 1 8 2 4 195
      masks040 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[195]!.signs[3]! = 1
    rw [mixed_signs_code195]
    decide
  · exact Or.inl rfl

theorem mixed_row_code195_index004 :
    MixedNaturalRow directData (195 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 195 4 2900 (43,19) 1
  · change directData.mixedMaps[195]!.pairNumbers[4]! = 2900
    rw [mixed_numbers_code195]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,19) 1 4 2 8 195
      masks043 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[195]!.signs[4]! = 1
    rw [mixed_signs_code195]
    decide
  · exact Or.inl rfl

theorem mixed_row_code195_index005 :
    MixedNaturalRow directData (195 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 195 5 2963 (44,15) 1
  · change directData.mixedMaps[195]!.pairNumbers[5]! = 2963
    rw [mixed_numbers_code195]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,15) 3 0 0 12 195
      masks044 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[195]!.signs[5]! = 1
    rw [mixed_signs_code195]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code195 :
    ∀ i : Fin ((mixedCoordinates directData).gram 195).dimension,
      MixedRowSound directData (195 : Fin 256) i := by
  apply mixed_rows_of_natural directData 195 6 mixed_dimension_code195
  intro j
  fin_cases j
  · exact mixed_row_code195_index000
  · exact mixed_row_code195_index001
  · exact mixed_row_code195_index002
  · exact mixed_row_code195_index003
  · exact mixed_row_code195_index004
  · exact mixed_row_code195_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
