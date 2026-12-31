/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/MixedCode045/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code045 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/MixedCode045/Rows000To005.mixed_rows_code045
   digest: Exact mixed_rows_code045 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code045Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code045_index000 :
    MixedNaturalRow directData (45 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 45 0 381 (5,46) 1
  · change directData.mixedMaps[45]!.pairNumbers[0]! = 381
    rw [mixed_numbers_code045]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,46) 12 0 1 2 45
      masks005 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[45]!.signs[0]! = 1
    rw [mixed_signs_code045]
    decide
  · exact Or.inl rfl

theorem mixed_row_code045_index001 :
    MixedNaturalRow directData (45 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 45 1 2118 (31,41) 1
  · change directData.mixedMaps[45]!.pairNumbers[1]! = 2118
    rw [mixed_numbers_code045]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,41) 8 2 5 0 45
      masks031 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[45]!.signs[1]! = 1
    rw [mixed_signs_code045]
    decide
  · exact Or.inl rfl

theorem mixed_row_code045_index002 :
    MixedNaturalRow directData (45 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 45 2 2316 (34,38) 1
  · change directData.mixedMaps[45]!.pairNumbers[2]! = 2316
    rw [mixed_numbers_code045]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,38) 4 2 9 0 45
      masks034 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[45]!.signs[2]! = 1
    rw [mixed_signs_code045]
    decide
  · exact Or.inl rfl

theorem mixed_row_code045_index003 :
    MixedNaturalRow directData (45 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 45 3 2580 (38,34) 1
  · change directData.mixedMaps[45]!.pairNumbers[3]! = 2580
    rw [mixed_numbers_code045]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,34) 9 0 4 2 45
      masks038 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[45]!.signs[3]! = 1
    rw [mixed_signs_code045]
    decide
  · exact Or.inl rfl

theorem mixed_row_code045_index004 :
    MixedNaturalRow directData (45 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 45 4 2778 (41,31) 1
  · change directData.mixedMaps[45]!.pairNumbers[4]! = 2778
    rw [mixed_numbers_code045]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,31) 5 0 8 2 45
      masks041 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[45]!.signs[4]! = 1
    rw [mixed_signs_code045]
    decide
  · exact Or.inl rfl

theorem mixed_row_code045_index005 :
    MixedNaturalRow directData (45 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 45 5 3087 (46,5) 1
  · change directData.mixedMaps[45]!.pairNumbers[5]! = 3087
    rw [mixed_numbers_code045]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,5) 1 2 12 0 45
      masks046 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[45]!.signs[5]! = 1
    rw [mixed_signs_code045]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code045 :
    ∀ i : Fin ((mixedCoordinates directData).gram 45).dimension,
      MixedRowSound directData (45 : Fin 256) i := by
  apply mixed_rows_of_natural directData 45 6 mixed_dimension_code045
  intro j
  fin_cases j
  · exact mixed_row_code045_index000
  · exact mixed_row_code045_index001
  · exact mixed_row_code045_index002
  · exact mixed_row_code045_index003
  · exact mixed_row_code045_index004
  · exact mixed_row_code045_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
