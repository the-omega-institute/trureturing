/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/MixedCode131/Rows000To017
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code131 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/MixedCode131/Rows000To017.mixed_rows_code131
   digest: Exact mixed_rows_code131 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code131Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code131_index000 :
    MixedNaturalRow directData (131 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 131 0 245 (3,44) 1
  · change directData.mixedMaps[131]!.pairNumbers[0]! = 245
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,44) 0 8 3 0 131
      masks003 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[0]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index001 :
    MixedNaturalRow directData (131 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 131 1 1112 (16,40) 1
  · change directData.mixedMaps[131]!.pairNumbers[1]! = 1112
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,40) 2 0 1 8 131
      masks016 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[1]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index002 :
    MixedNaturalRow directData (131 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 131 2 1310 (19,37) 1
  · change directData.mixedMaps[131]!.pairNumbers[2]! = 1310
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,37) 2 8 1 0 131
      masks019 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[2]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index003 :
    MixedNaturalRow directData (131 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 131 3 1244 (18,38) (-1)
  · change directData.mixedMaps[131]!.pairNumbers[3]! = 1244
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,38) 10 8 9 0 131
      masks018 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[3]! = (-1)
    rw [mixed_signs_code131]
    decide
  · exact Or.inr rfl

theorem mixed_row_code131_index004 :
    MixedNaturalRow directData (131 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 131 4 1178 (17,39) (-1)
  · change directData.mixedMaps[131]!.pairNumbers[4]! = 1178
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,39) 10 0 9 8 131
      masks017 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[4]! = (-1)
    rw [mixed_signs_code131]
    decide
  · exact Or.inr rfl

theorem mixed_row_code131_index005 :
    MixedNaturalRow directData (131 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 131 5 1788 (26,46) 1
  · change directData.mixedMaps[131]!.pairNumbers[5]! = 1788
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,46) 2 10 1 2 131
      masks026 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[5]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index006 :
    MixedNaturalRow directData (131 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 131 6 2256 (33,45) 1
  · change directData.mixedMaps[131]!.pairNumbers[6]! = 2256
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,45) 0 10 3 2 131
      masks033 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[6]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index007 :
    MixedNaturalRow directData (131 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 131 7 2498 (37,19) 1
  · change directData.mixedMaps[131]!.pairNumbers[7]! = 2498
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,19) 1 0 2 8 131
      masks037 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[7]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index008 :
    MixedNaturalRow directData (131 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 131 8 2696 (40,16) 1
  · change directData.mixedMaps[131]!.pairNumbers[8]! = 2696
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,16) 1 8 2 0 131
      masks040 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[8]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index009 :
    MixedNaturalRow directData (131 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 131 9 2630 (39,17) (-1)
  · change directData.mixedMaps[131]!.pairNumbers[9]! = 2630
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,17) 9 8 10 0 131
      masks039 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[9]! = (-1)
    rw [mixed_signs_code131]
    decide
  · exact Or.inr rfl

theorem mixed_row_code131_index010 :
    MixedNaturalRow directData (131 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 131 10 2564 (38,18) (-1)
  · change directData.mixedMaps[131]!.pairNumbers[10]! = 2564
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,18) 9 0 10 8 131
      masks038 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[10]! = (-1)
    rw [mixed_signs_code131]
    decide
  · exact Or.inr rfl

theorem mixed_row_code131_index011 :
    MixedNaturalRow directData (131 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 131 11 2951 (44,3) 1
  · change directData.mixedMaps[131]!.pairNumbers[11]! = 2951
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,3) 3 0 0 8 131
      masks044 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[11]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index012 :
    MixedNaturalRow directData (131 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 131 12 3048 (45,33) 1
  · change directData.mixedMaps[131]!.pairNumbers[12]! = 3048
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,33) 3 2 0 10 131
      masks045 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[12]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index013 :
    MixedNaturalRow directData (131 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 131 13 3108 (46,26) 1
  · change directData.mixedMaps[131]!.pairNumbers[13]! = 3108
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,26) 1 2 2 10 131
      masks046 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[13]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index014 :
    MixedNaturalRow directData (131 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 131 14 3414 (50,64) 1
  · change directData.mixedMaps[131]!.pairNumbers[14]! = 3414
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,64) 1 9 2 1 131
      masks050 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[14]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index015 :
    MixedNaturalRow directData (131 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 131 15 3678 (54,60) 1
  · change directData.mixedMaps[131]!.pairNumbers[15]! = 3678
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,60) 3 1 0 9 131
      masks054 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[15]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index016 :
    MixedNaturalRow directData (131 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 131 16 4074 (60,54) 1
  · change directData.mixedMaps[131]!.pairNumbers[16]! = 4074
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,54) 0 9 3 1 131
      masks060 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[16]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_row_code131_index017 :
    MixedNaturalRow directData (131 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 131 17 4338 (64,50) 1
  · change directData.mixedMaps[131]!.pairNumbers[17]! = 4338
    rw [mixed_numbers_code131]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,50) 2 1 1 9 131
      masks064 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[131]!.signs[17]! = 1
    rw [mixed_signs_code131]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code131 :
    ∀ i : Fin ((mixedCoordinates directData).gram 131).dimension,
      MixedRowSound directData (131 : Fin 256) i := by
  apply mixed_rows_of_natural directData 131 18 mixed_dimension_code131
  intro j
  fin_cases j
  · exact mixed_row_code131_index000
  · exact mixed_row_code131_index001
  · exact mixed_row_code131_index002
  · exact mixed_row_code131_index003
  · exact mixed_row_code131_index004
  · exact mixed_row_code131_index005
  · exact mixed_row_code131_index006
  · exact mixed_row_code131_index007
  · exact mixed_row_code131_index008
  · exact mixed_row_code131_index009
  · exact mixed_row_code131_index010
  · exact mixed_row_code131_index011
  · exact mixed_row_code131_index012
  · exact mixed_row_code131_index013
  · exact mixed_row_code131_index014
  · exact mixed_row_code131_index015
  · exact mixed_row_code131_index016
  · exact mixed_row_code131_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
