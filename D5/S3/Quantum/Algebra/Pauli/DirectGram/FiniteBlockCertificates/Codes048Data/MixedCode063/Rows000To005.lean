/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/MixedCode063/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code063 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/MixedCode063/Rows000To005.mixed_rows_code063
   digest: Exact mixed_rows_code063 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code063Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code063_index000 :
    MixedNaturalRow directData (63 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 63 0 390 (5,55) 1
  · change directData.mixedMaps[63]!.pairNumbers[0]! = 390
    rw [mixed_numbers_code063]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,55) 12 0 3 3 63
      masks005 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[63]!.signs[0]! = 1
    rw [mixed_signs_code063]
    decide
  · exact Or.inl rfl

theorem mixed_row_code063_index001 :
    MixedNaturalRow directData (63 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 63 1 1659 (24,51) 1
  · change directData.mixedMaps[63]!.pairNumbers[1]! = 1659
    rw [mixed_numbers_code063]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,51) 10 2 5 1 63
      masks024 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[63]!.signs[1]! = 1
    rw [mixed_signs_code063]
    decide
  · exact Or.inl rfl

theorem mixed_row_code063_index002 :
    MixedNaturalRow directData (63 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 63 2 1857 (27,48) 1
  · change directData.mixedMaps[63]!.pairNumbers[2]! = 1857
    rw [mixed_numbers_code063]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,48) 6 2 9 1 63
      masks027 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[63]!.signs[2]! = 1
    rw [mixed_signs_code063]
    decide
  · exact Or.inl rfl

theorem mixed_row_code063_index003 :
    MixedNaturalRow directData (63 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 63 3 3243 (48,27) 1
  · change directData.mixedMaps[63]!.pairNumbers[3]! = 3243
    rw [mixed_numbers_code063]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,27) 9 1 6 2 63
      masks048 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[63]!.signs[3]! = 1
    rw [mixed_signs_code063]
    decide
  · exact Or.inl rfl

theorem mixed_row_code063_index004 :
    MixedNaturalRow directData (63 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 63 4 3441 (51,24) 1
  · change directData.mixedMaps[63]!.pairNumbers[4]! = 3441
    rw [mixed_numbers_code063]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,24) 5 1 10 2 63
      masks051 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[63]!.signs[4]! = 1
    rw [mixed_signs_code063]
    decide
  · exact Or.inl rfl

theorem mixed_row_code063_index005 :
    MixedNaturalRow directData (63 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 63 5 3690 (55,5) 1
  · change directData.mixedMaps[63]!.pairNumbers[5]! = 3690
    rw [mixed_numbers_code063]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,5) 3 3 12 0 63
      masks055 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[63]!.signs[5]! = 1
    rw [mixed_signs_code063]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code063 :
    ∀ i : Fin ((mixedCoordinates directData).gram 63).dimension,
      MixedRowSound directData (63 : Fin 256) i := by
  apply mixed_rows_of_natural directData 63 6 mixed_dimension_code063
  intro j
  fin_cases j
  · exact mixed_row_code063_index000
  · exact mixed_row_code063_index001
  · exact mixed_row_code063_index002
  · exact mixed_row_code063_index003
  · exact mixed_row_code063_index004
  · exact mixed_row_code063_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
