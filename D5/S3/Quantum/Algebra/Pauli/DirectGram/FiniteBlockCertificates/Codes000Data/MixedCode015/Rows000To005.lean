/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/MixedCode015/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code015 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/MixedCode015/Rows000To005.mixed_rows_code015
   digest: Exact mixed_rows_code015 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.Code015Facts

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem mixed_row_code015_index000 : MixedNaturalRow directData (15 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 15 0 379 (5, 44) 1
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.pairNumbers
      0 379 (by decide +kernel)
  · decide
  · decide
  · decide
  · decide +kernel
  · apply location_of_list_projection_queries
    · decide +kernel
    · decide +kernel
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.signs
      0 1 (by decide +kernel)
  · exact Or.inl rfl

theorem mixed_row_code015_index001 : MixedNaturalRow directData (15 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 15 1 1180 (17, 41) 1
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.pairNumbers
      1 1180 (by decide +kernel)
  · decide
  · decide
  · decide
  · decide +kernel
  · apply location_of_list_projection_queries
    · decide +kernel
    · decide +kernel
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.signs
      1 1 (by decide +kernel)
  · exact Or.inl rfl

theorem mixed_row_code015_index002 : MixedNaturalRow directData (15 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 15 2 1378 (20, 38) 1
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.pairNumbers
      2 1378 (by decide +kernel)
  · decide
  · decide
  · decide
  · decide +kernel
  · apply location_of_list_projection_queries
    · decide +kernel
    · decide +kernel
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.signs
      2 1 (by decide +kernel)
  · exact Or.inl rfl

theorem mixed_row_code015_index003 : MixedNaturalRow directData (15 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 15 3 2566 (38, 20) 1
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.pairNumbers
      3 2566 (by decide +kernel)
  · decide
  · decide
  · decide
  · decide +kernel
  · apply location_of_list_projection_queries
    · decide +kernel
    · decide +kernel
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.signs
      3 1 (by decide +kernel)
  · exact Or.inl rfl

theorem mixed_row_code015_index004 : MixedNaturalRow directData (15 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 15 4 2764 (41, 17) 1
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.pairNumbers
      4 2764 (by decide +kernel)
  · decide
  · decide
  · decide
  · decide +kernel
  · apply location_of_list_projection_queries
    · decide +kernel
    · decide +kernel
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.signs
      4 1 (by decide +kernel)
  · exact Or.inl rfl

theorem mixed_row_code015_index005 : MixedNaturalRow directData (15 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 15 5 2953 (44, 5) 1
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.pairNumbers
      5 2953 (by decide +kernel)
  · decide
  · decide
  · decide
  · decide +kernel
  · apply location_of_list_projection_queries
    · decide +kernel
    · decide +kernel
  · exact row_array_entry_of_list_query directData.mixedMaps[15]!.signs
      5 1 (by decide +kernel)
  · exact Or.inl rfl

theorem mixed_rows_code015 :
    ∀ i : Fin ((mixedCoordinates directData).gram 15).dimension,
      MixedRowSound directData (15 : Fin 256) i := by
  apply mixed_rows_of_natural directData 15 6 mixed_dimension_code015
  intro j
  fin_cases j
  · exact mixed_row_code015_index000
  · exact mixed_row_code015_index001
  · exact mixed_row_code015_index002
  · exact mixed_row_code015_index003
  · exact mixed_row_code015_index004
  · exact mixed_row_code015_index005


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
