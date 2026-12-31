/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode241/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code241 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode241/Rows000To005.mixed_rows_code241
   digest: Exact mixed_rows_code241 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code241Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code241_index000 :
    MixedNaturalRow directData (241 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 241 0 1061 (15,56) 1
  · change directData.mixedMaps[241]!.pairNumbers[0]! = 1061
    rw [mixed_numbers_code241]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,56) 0 12 1 3 241
      masks015 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[241]!.signs[0]! = 1
    rw [mixed_signs_code241]
    decide
  · exact Or.inl rfl

theorem mixed_row_code241_index001 :
    MixedNaturalRow directData (241 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 241 1 2264 (33,53) 1
  · change directData.mixedMaps[241]!.pairNumbers[1]! = 2264
    rw [mixed_numbers_code241]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,53) 0 10 1 5 241
      masks033 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[241]!.signs[1]! = 1
    rw [mixed_signs_code241]
    decide
  · exact Or.inl rfl

theorem mixed_row_code241_index002 :
    MixedNaturalRow directData (241 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 241 2 2462 (36,50) 1
  · change directData.mixedMaps[241]!.pairNumbers[2]! = 2462
    rw [mixed_numbers_code241]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,50) 0 6 1 9 241
      masks036 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[241]!.signs[2]! = 1
    rw [mixed_signs_code241]
    decide
  · exact Or.inl rfl

theorem mixed_row_code241_index003 :
    MixedNaturalRow directData (241 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 241 3 3386 (50,36) 1
  · change directData.mixedMaps[241]!.pairNumbers[3]! = 3386
    rw [mixed_numbers_code241]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,36) 1 9 0 6 241
      masks050 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[241]!.signs[3]! = 1
    rw [mixed_signs_code241]
    decide
  · exact Or.inl rfl

theorem mixed_row_code241_index004 :
    MixedNaturalRow directData (241 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 241 4 3584 (53,33) 1
  · change directData.mixedMaps[241]!.pairNumbers[4]! = 3584
    rw [mixed_numbers_code241]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,33) 1 5 0 10 241
      masks053 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[241]!.signs[4]! = 1
    rw [mixed_signs_code241]
    decide
  · exact Or.inl rfl

theorem mixed_row_code241_index005 :
    MixedNaturalRow directData (241 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 241 5 3767 (56,15) 1
  · change directData.mixedMaps[241]!.pairNumbers[5]! = 3767
    rw [mixed_numbers_code241]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,15) 1 3 0 12 241
      masks056 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[241]!.signs[5]! = 1
    rw [mixed_signs_code241]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code241 :
    ∀ i : Fin ((mixedCoordinates directData).gram 241).dimension,
      MixedRowSound directData (241 : Fin 256) i := by
  apply mixed_rows_of_natural directData 241 6 mixed_dimension_code241
  intro j
  fin_cases j
  · exact mixed_row_code241_index000
  · exact mixed_row_code241_index001
  · exact mixed_row_code241_index002
  · exact mixed_row_code241_index003
  · exact mixed_row_code241_index004
  · exact mixed_row_code241_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
