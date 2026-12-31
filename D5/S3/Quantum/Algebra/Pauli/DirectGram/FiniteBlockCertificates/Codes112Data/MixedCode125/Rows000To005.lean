/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/MixedCode125/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code125 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/MixedCode125/Rows000To005.mixed_rows_code125
   digest: Exact mixed_rows_code125 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code125Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code125_index000 :
    MixedNaturalRow directData (125 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 125 0 659 (9,56) 1
  · change directData.mixedMaps[125]!.pairNumbers[0]! = 659
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,56) 12 4 1 3 125
      masks009 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[0]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index001 :
    MixedNaturalRow directData (125 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 125 1 2129 (31,52) 1
  · change directData.mixedMaps[125]!.pairNumbers[1]! = 2129
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,52) 8 2 5 5 125
      masks031 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[1]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index002 :
    MixedNaturalRow directData (125 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 125 2 2393 (35,48) 1
  · change directData.mixedMaps[125]!.pairNumbers[2]! = 2393
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,48) 4 6 9 1 125
      masks035 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[2]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index003 :
    MixedNaturalRow directData (125 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 125 3 3251 (48,35) 1
  · change directData.mixedMaps[125]!.pairNumbers[3]! = 3251
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,35) 9 1 4 6 125
      masks048 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[3]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index004 :
    MixedNaturalRow directData (125 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 125 4 3515 (52,31) 1
  · change directData.mixedMaps[125]!.pairNumbers[4]! = 3515
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,31) 5 5 8 2 125
      masks052 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[4]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index005 :
    MixedNaturalRow directData (125 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 125 5 3761 (56,9) 1
  · change directData.mixedMaps[125]!.pairNumbers[5]! = 3761
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,9) 1 3 12 4 125
      masks056 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[5]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code125 :
    ∀ i : Fin ((mixedCoordinates directData).gram 125).dimension,
      MixedRowSound directData (125 : Fin 256) i := by
  apply mixed_rows_of_natural directData 125 6 mixed_dimension_code125
  intro j
  fin_cases j
  · exact mixed_row_code125_index000
  · exact mixed_row_code125_index001
  · exact mixed_row_code125_index002
  · exact mixed_row_code125_index003
  · exact mixed_row_code125_index004
  · exact mixed_row_code125_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
