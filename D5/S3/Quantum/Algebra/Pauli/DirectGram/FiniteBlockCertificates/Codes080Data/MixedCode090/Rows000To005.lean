/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/MixedCode090/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code090 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/MixedCode090/Rows000To005.mixed_rows_code090
   digest: Exact mixed_rows_code090 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code090Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code090_index000 :
    MixedNaturalRow directData (90 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 90 0 935 (13,64) 1
  · change directData.mixedMaps[90]!.pairNumbers[0]! = 935
    rw [mixed_numbers_code090]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,64) 8 4 2 1 90
      masks013 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[90]!.signs[0]! = 1
    rw [mixed_signs_code090]
    decide
  · exact Or.inl rfl

theorem mixed_row_code090_index001 :
    MixedNaturalRow directData (90 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 90 1 1202 (17,63) 1
  · change directData.mixedMaps[90]!.pairNumbers[1]! = 1202
    rw [mixed_numbers_code090]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,63) 10 0 0 5 90
      masks017 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[90]!.signs[1]! = 1
    rw [mixed_signs_code090]
    decide
  · exact Or.inl rfl

theorem mixed_row_code090_index002 :
    MixedNaturalRow directData (90 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 90 2 1532 (22,58) 1
  · change directData.mixedMaps[90]!.pairNumbers[2]! = 1532
    rw [mixed_numbers_code090]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,58) 2 4 8 1 90
      masks022 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[90]!.signs[2]! = 1
    rw [mixed_signs_code090]
    decide
  · exact Or.inl rfl

theorem mixed_row_code090_index003 :
    MixedNaturalRow directData (90 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 90 3 3908 (58,22) 1
  · change directData.mixedMaps[90]!.pairNumbers[3]! = 3908
    rw [mixed_numbers_code090]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,22) 8 1 2 4 90
      masks058 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[90]!.signs[3]! = 1
    rw [mixed_signs_code090]
    decide
  · exact Or.inl rfl

theorem mixed_row_code090_index004 :
    MixedNaturalRow directData (90 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 90 4 4238 (63,17) 1
  · change directData.mixedMaps[90]!.pairNumbers[4]! = 4238
    rw [mixed_numbers_code090]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,17) 0 5 10 0 90
      masks063 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[90]!.signs[4]! = 1
    rw [mixed_signs_code090]
    decide
  · exact Or.inl rfl

theorem mixed_row_code090_index005 :
    MixedNaturalRow directData (90 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 90 5 4301 (64,13) 1
  · change directData.mixedMaps[90]!.pairNumbers[5]! = 4301
    rw [mixed_numbers_code090]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,13) 2 1 8 4 90
      masks064 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[90]!.signs[5]! = 1
    rw [mixed_signs_code090]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code090 :
    ∀ i : Fin ((mixedCoordinates directData).gram 90).dimension,
      MixedRowSound directData (90 : Fin 256) i := by
  apply mixed_rows_of_natural directData 90 6 mixed_dimension_code090
  intro j
  fin_cases j
  · exact mixed_row_code090_index000
  · exact mixed_row_code090_index001
  · exact mixed_row_code090_index002
  · exact mixed_row_code090_index003
  · exact mixed_row_code090_index004
  · exact mixed_row_code090_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
