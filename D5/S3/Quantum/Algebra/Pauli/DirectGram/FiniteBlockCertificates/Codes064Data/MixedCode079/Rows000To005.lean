/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode079/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code079 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/MixedCode079/Rows000To005.mixed_rows_code079
   digest: Exact mixed_rows_code079 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code079Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code079_index000 :
    MixedNaturalRow directData (79 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 79 0 647 (9,44) 1
  · change directData.mixedMaps[79]!.pairNumbers[0]! = 647
    rw [mixed_numbers_code079]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,44) 12 4 3 0 79
      masks009 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[79]!.signs[0]! = 1
    rw [mixed_signs_code079]
    decide
  · exact Or.inl rfl

theorem mixed_row_code079_index001 :
    MixedNaturalRow directData (79 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 79 1 1181 (17,42) 1
  · change directData.mixedMaps[79]!.pairNumbers[1]! = 1181
    rw [mixed_numbers_code079]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,42) 10 0 5 4 79
      masks017 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[79]!.signs[1]! = 1
    rw [mixed_signs_code079]
    decide
  · exact Or.inl rfl

theorem mixed_row_code079_index002 :
    MixedNaturalRow directData (79 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 79 2 1445 (21,38) 1
  · change directData.mixedMaps[79]!.pairNumbers[2]! = 1445
    rw [mixed_numbers_code079]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,38) 6 4 9 0 79
      masks021 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[79]!.signs[2]! = 1
    rw [mixed_signs_code079]
    decide
  · exact Or.inl rfl

theorem mixed_row_code079_index003 :
    MixedNaturalRow directData (79 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 79 3 2567 (38,21) 1
  · change directData.mixedMaps[79]!.pairNumbers[3]! = 2567
    rw [mixed_numbers_code079]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,21) 9 0 6 4 79
      masks038 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[79]!.signs[3]! = 1
    rw [mixed_signs_code079]
    decide
  · exact Or.inl rfl

theorem mixed_row_code079_index004 :
    MixedNaturalRow directData (79 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 79 4 2831 (42,17) 1
  · change directData.mixedMaps[79]!.pairNumbers[4]! = 2831
    rw [mixed_numbers_code079]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,17) 5 4 10 0 79
      masks042 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[79]!.signs[4]! = 1
    rw [mixed_signs_code079]
    decide
  · exact Or.inl rfl

theorem mixed_row_code079_index005 :
    MixedNaturalRow directData (79 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 79 5 2957 (44,9) 1
  · change directData.mixedMaps[79]!.pairNumbers[5]! = 2957
    rw [mixed_numbers_code079]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,9) 3 0 12 4 79
      masks044 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[79]!.signs[5]! = 1
    rw [mixed_signs_code079]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code079 :
    ∀ i : Fin ((mixedCoordinates directData).gram 79).dimension,
      MixedRowSound directData (79 : Fin 256) i := by
  apply mixed_rows_of_natural directData 79 6 mixed_dimension_code079
  intro j
  fin_cases j
  · exact mixed_row_code079_index000
  · exact mixed_row_code079_index001
  · exact mixed_row_code079_index002
  · exact mixed_row_code079_index003
  · exact mixed_row_code079_index004
  · exact mixed_row_code079_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
