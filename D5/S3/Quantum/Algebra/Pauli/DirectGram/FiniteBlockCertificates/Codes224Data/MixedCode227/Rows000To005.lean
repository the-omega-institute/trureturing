/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/MixedCode227/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code227 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/MixedCode227/Rows000To005.mixed_rows_code227
   digest: Exact mixed_rows_code227 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code227Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code227_index000 :
    MixedNaturalRow directData (227 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 227 0 1050 (15,45) 1
  · change directData.mixedMaps[227]!.pairNumbers[0]! = 1050
    rw [mixed_numbers_code227]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,45) 0 12 3 2 227
      masks015 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[227]!.signs[0]! = 1
    rw [mixed_signs_code227]
    decide
  · exact Or.inl rfl

theorem mixed_row_code227_index001 :
    MixedNaturalRow directData (227 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 227 1 1785 (26,43) 1
  · change directData.mixedMaps[227]!.pairNumbers[1]! = 1785
    rw [mixed_numbers_code227]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,43) 2 10 1 4 227
      masks026 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[227]!.signs[1]! = 1
    rw [mixed_signs_code227]
    decide
  · exact Or.inl rfl

theorem mixed_row_code227_index002 :
    MixedNaturalRow directData (227 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 227 2 1983 (29,40) 1
  · change directData.mixedMaps[227]!.pairNumbers[2]! = 1983
    rw [mixed_numbers_code227]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,40) 2 6 1 8 227
      masks029 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[227]!.signs[2]! = 1
    rw [mixed_signs_code227]
    decide
  · exact Or.inl rfl

theorem mixed_row_code227_index003 :
    MixedNaturalRow directData (227 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 227 3 2709 (40,29) 1
  · change directData.mixedMaps[227]!.pairNumbers[3]! = 2709
    rw [mixed_numbers_code227]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,29) 1 8 2 6 227
      masks040 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[227]!.signs[3]! = 1
    rw [mixed_signs_code227]
    decide
  · exact Or.inl rfl

theorem mixed_row_code227_index004 :
    MixedNaturalRow directData (227 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 227 4 2907 (43,26) 1
  · change directData.mixedMaps[227]!.pairNumbers[4]! = 2907
    rw [mixed_numbers_code227]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,26) 1 4 2 10 227
      masks043 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[227]!.signs[4]! = 1
    rw [mixed_signs_code227]
    decide
  · exact Or.inl rfl

theorem mixed_row_code227_index005 :
    MixedNaturalRow directData (227 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 227 5 3030 (45,15) 1
  · change directData.mixedMaps[227]!.pairNumbers[5]! = 3030
    rw [mixed_numbers_code227]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,15) 3 2 0 12 227
      masks045 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[227]!.signs[5]! = 1
    rw [mixed_signs_code227]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code227 :
    ∀ i : Fin ((mixedCoordinates directData).gram 227).dimension,
      MixedRowSound directData (227 : Fin 256) i := by
  apply mixed_rows_of_natural directData 227 6 mixed_dimension_code227
  intro j
  fin_cases j
  · exact mixed_row_code227_index000
  · exact mixed_row_code227_index001
  · exact mixed_row_code227_index002
  · exact mixed_row_code227_index003
  · exact mixed_row_code227_index004
  · exact mixed_row_code227_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
