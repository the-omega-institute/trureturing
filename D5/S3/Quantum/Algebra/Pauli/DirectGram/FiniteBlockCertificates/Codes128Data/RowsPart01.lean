/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart01.holo_row_code130_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code130_index000 :
    HoloNaturalRow directData (130 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 130 0 19 (sortPair 0 19) 1
  · change directData.holoMaps[130]!.pairNumbers[0]! = 19
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 19 (sortPair 0 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 19) 0 0 2 8 130
      masks000 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[0]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index001 :
    HoloNaturalRow directData (130 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 130 1 211 (sortPair 3 16) 1
  · change directData.holoMaps[130]!.pairNumbers[1]! = 211
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 211 (sortPair 3 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 16) 0 8 2 0 130
      masks003 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[1]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index002 :
    HoloNaturalRow directData (130 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 130 2 461 (sortPair 7 20) 1
  · change directData.holoMaps[130]!.pairNumbers[2]! = 461
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 461 (sortPair 7 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 20) 4 8 6 0 130
      masks007 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[2]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index003 :
    HoloNaturalRow directData (130 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 130 3 692 (sortPair 11 21) 1
  · change directData.holoMaps[130]!.pairNumbers[3]! = 692
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 692 (sortPair 11 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 21) 4 12 6 4 130
      masks011 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[3]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index004 :
    HoloNaturalRow directData (130 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 130 4 907 (sortPair 15 22) 1
  · change directData.holoMaps[130]!.pairNumbers[4]! = 907
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 907 (sortPair 15 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 22) 0 12 2 4 130
      masks015 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[4]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index005 :
    HoloNaturalRow directData (130 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 130 5 1904 (sortPair 40 44) 1
  · change directData.holoMaps[130]!.pairNumbers[5]! = 1904
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1904 (sortPair 40 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 44) 1 8 3 0 130
      masks040 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[5]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index006 :
    HoloNaturalRow directData (130 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 130 6 2129 (sortPair 50 54) 1
  · change directData.holoMaps[130]!.pairNumbers[6]! = 2129
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 2129 (sortPair 50 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 54) 1 9 3 1 130
      masks050 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[6]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index007 :
    HoloNaturalRow directData (130 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 130 7 2254 (sortPair 60 64) 1
  · change directData.holoMaps[130]!.pairNumbers[7]! = 2254
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 2254 (sortPair 60 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 64) 0 9 2 1 130
      masks060 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[7]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index008 :
    HoloNaturalRow directData (130 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 130 8 148 (sortPair 2 17) (-1)
  · change directData.holoMaps[130]!.pairNumbers[8]! = 148
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 148 (sortPair 2 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 17) 8 8 10 0 130
      masks002 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[8]! = (-1)
    rw [holo_signs_code130]
    decide
  · exact Or.inr rfl

theorem holo_row_code130_index009 :
    HoloNaturalRow directData (130 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 130 9 84 (sortPair 1 18) (-1)
  · change directData.holoMaps[130]!.pairNumbers[9]! = 84
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 84 (sortPair 1 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 18) 8 0 10 8 130
      masks001 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[9]! = (-1)
    rw [holo_signs_code130]
    decide
  · exact Or.inr rfl

theorem holo_row_code130_index010 :
    HoloNaturalRow directData (130 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 130 10 1298 (sortPair 23 33) 1
  · change directData.holoMaps[130]!.pairNumbers[10]! = 1298
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1298 (sortPair 23 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 33) 2 2 0 10 130
      masks023 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[10]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index011 :
    HoloNaturalRow directData (130 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 130 11 1421 (sortPair 26 30) 1
  · change directData.holoMaps[130]!.pairNumbers[11]! = 1421
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1421 (sortPair 26 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 30) 2 10 0 2 130
      masks026 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[11]! = 1
    rw [holo_signs_code130]
    decide
  · exact Or.inl rfl

theorem holo_row_code130_index012 :
    HoloNaturalRow directData (130 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 130 12 1381 (sortPair 25 31) (-1)
  · change directData.holoMaps[130]!.pairNumbers[12]! = 1381
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1381 (sortPair 25 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 31) 10 10 8 2 130
      masks025 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[12]! = (-1)
    rw [holo_signs_code130]
    decide
  · exact Or.inr rfl

theorem holo_row_code130_index013 :
    HoloNaturalRow directData (130 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 130 13 1340 (sortPair 24 32) (-1)
  · change directData.holoMaps[130]!.pairNumbers[13]! = 1340
    rw [holo_numbers_code130]
    decide
  · exact row_decode_of_list_query directData 1340 (sortPair 24 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 32) 10 2 8 10 130
      masks024 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[130]!.signs[13]! = (-1)
    rw [holo_signs_code130]
    decide
  · exact Or.inr rfl

theorem holo_rows_code130 :
    ∀ i : Fin ((holoCoordinates directData).gram 130).dimension,
      HoloRowSound directData (130 : Fin 256) i := by
  apply holo_rows_of_natural directData 130 14 holo_dimension_code130
  intro j
  fin_cases j
  · exact holo_row_code130_index000
  · exact holo_row_code130_index001
  · exact holo_row_code130_index002
  · exact holo_row_code130_index003
  · exact holo_row_code130_index004
  · exact holo_row_code130_index005
  · exact holo_row_code130_index006
  · exact holo_row_code130_index007
  · exact holo_row_code130_index008
  · exact holo_row_code130_index009
  · exact holo_row_code130_index010
  · exact holo_row_code130_index011
  · exact holo_row_code130_index012
  · exact holo_row_code130_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code130_index000 :
    MixedNaturalRow directData (130 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 130 0 19 (0,19) 1
  · change directData.mixedMaps[130]!.pairNumbers[0]! = 19
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,19) 0 0 2 8 130
      masks000 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[0]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index001 :
    MixedNaturalRow directData (130 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 130 1 217 (3,16) 1
  · change directData.mixedMaps[130]!.pairNumbers[1]! = 217
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,16) 0 8 2 0 130
      masks003 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[1]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index002 :
    MixedNaturalRow directData (130 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 130 2 489 (7,20) 1
  · change directData.mixedMaps[130]!.pairNumbers[2]! = 489
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,20) 4 8 6 0 130
      masks007 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[2]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index003 :
    MixedNaturalRow directData (130 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 130 3 758 (11,21) 1
  · change directData.mixedMaps[130]!.pairNumbers[3]! = 758
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,21) 4 12 6 4 130
      masks011 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[3]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index004 :
    MixedNaturalRow directData (130 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 130 4 1027 (15,22) 1
  · change directData.mixedMaps[130]!.pairNumbers[4]! = 1027
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,22) 0 12 2 4 130
      masks015 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[4]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index005 :
    MixedNaturalRow directData (130 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 130 5 2724 (40,44) 1
  · change directData.mixedMaps[130]!.pairNumbers[5]! = 2724
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,44) 1 8 3 0 130
      masks040 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[5]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index006 :
    MixedNaturalRow directData (130 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 130 6 3404 (50,54) 1
  · change directData.mixedMaps[130]!.pairNumbers[6]! = 3404
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,54) 1 9 3 1 130
      masks050 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[6]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index007 :
    MixedNaturalRow directData (130 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 130 7 4084 (60,64) 1
  · change directData.mixedMaps[130]!.pairNumbers[7]! = 4084
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,64) 0 9 2 1 130
      masks060 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[7]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index008 :
    MixedNaturalRow directData (130 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 130 8 151 (2,17) (-1)
  · change directData.mixedMaps[130]!.pairNumbers[8]! = 151
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,17) 8 8 10 0 130
      masks002 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[8]! = (-1)
    rw [mixed_signs_code130]
    decide
  · exact Or.inr rfl

theorem mixed_row_code130_index009 :
    MixedNaturalRow directData (130 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 130 9 85 (1,18) (-1)
  · change directData.mixedMaps[130]!.pairNumbers[9]! = 85
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,18) 8 0 10 8 130
      masks001 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[9]! = (-1)
    rw [mixed_signs_code130]
    decide
  · exact Or.inr rfl

theorem mixed_row_code130_index010 :
    MixedNaturalRow directData (130 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 130 10 1075 (16,3) 1
  · change directData.mixedMaps[130]!.pairNumbers[10]! = 1075
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,3) 2 0 0 8 130
      masks016 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[10]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index011 :
    MixedNaturalRow directData (130 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 130 11 1347 (20,7) 1
  · change directData.mixedMaps[130]!.pairNumbers[11]! = 1347
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,7) 6 0 4 8 130
      masks020 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[11]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index012 :
    MixedNaturalRow directData (130 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 130 12 1418 (21,11) 1
  · change directData.mixedMaps[130]!.pairNumbers[12]! = 1418
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,11) 6 4 4 12 130
      masks021 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[12]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index013 :
    MixedNaturalRow directData (130 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 130 13 1489 (22,15) 1
  · change directData.mixedMaps[130]!.pairNumbers[13]! = 1489
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,15) 2 4 0 12 130
      masks022 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[13]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index014 :
    MixedNaturalRow directData (130 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 130 14 2988 (44,40) 1
  · change directData.mixedMaps[130]!.pairNumbers[14]! = 2988
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,40) 3 0 1 8 130
      masks044 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[14]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index015 :
    MixedNaturalRow directData (130 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 130 15 3668 (54,50) 1
  · change directData.mixedMaps[130]!.pairNumbers[15]! = 3668
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,50) 3 1 1 9 130
      masks054 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[15]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index016 :
    MixedNaturalRow directData (130 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 130 16 4348 (64,60) 1
  · change directData.mixedMaps[130]!.pairNumbers[16]! = 4348
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,60) 2 1 0 9 130
      masks064 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[16]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index017 :
    MixedNaturalRow directData (130 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 130 17 1273 (19,0) 1
  · change directData.mixedMaps[130]!.pairNumbers[17]! = 1273
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,0) 2 8 0 0 130
      masks019 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[17]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index018 :
    MixedNaturalRow directData (130 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 130 18 1207 (18,1) (-1)
  · change directData.mixedMaps[130]!.pairNumbers[18]! = 1207
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,1) 10 8 8 0 130
      masks018 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[18]! = (-1)
    rw [mixed_signs_code130]
    decide
  · exact Or.inr rfl

theorem mixed_row_code130_index019 :
    MixedNaturalRow directData (130 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 130 19 1141 (17,2) (-1)
  · change directData.mixedMaps[130]!.pairNumbers[19]! = 1141
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,2) 10 0 8 8 130
      masks017 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[19]! = (-1)
    rw [mixed_signs_code130]
    decide
  · exact Or.inr rfl

theorem mixed_row_code130_index020 :
    MixedNaturalRow directData (130 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 130 20 1574 (23,33) 1
  · change directData.mixedMaps[130]!.pairNumbers[20]! = 1574
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,33) 2 2 0 10 130
      masks023 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[20]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index021 :
    MixedNaturalRow directData (130 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 130 21 1772 (26,30) 1
  · change directData.mixedMaps[130]!.pairNumbers[21]! = 1772
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,30) 2 10 0 2 130
      masks026 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[21]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index022 :
    MixedNaturalRow directData (130 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 130 22 1706 (25,31) (-1)
  · change directData.mixedMaps[130]!.pairNumbers[22]! = 1706
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,31) 10 10 8 2 130
      masks025 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[22]! = (-1)
    rw [mixed_signs_code130]
    decide
  · exact Or.inr rfl

theorem mixed_row_code130_index023 :
    MixedNaturalRow directData (130 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 130 23 1640 (24,32) (-1)
  · change directData.mixedMaps[130]!.pairNumbers[23]! = 1640
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,32) 10 2 8 10 130
      masks024 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[23]! = (-1)
    rw [mixed_signs_code130]
    decide
  · exact Or.inr rfl

theorem mixed_row_code130_index024 :
    MixedNaturalRow directData (130 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 130 24 2036 (30,26) 1
  · change directData.mixedMaps[130]!.pairNumbers[24]! = 2036
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,26) 0 2 2 10 130
      masks030 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[24]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index025 :
    MixedNaturalRow directData (130 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 130 25 2234 (33,23) 1
  · change directData.mixedMaps[130]!.pairNumbers[25]! = 2234
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,23) 0 10 2 2 130
      masks033 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[25]! = 1
    rw [mixed_signs_code130]
    decide
  · exact Or.inl rfl

theorem mixed_row_code130_index026 :
    MixedNaturalRow directData (130 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 130 26 2168 (32,24) (-1)
  · change directData.mixedMaps[130]!.pairNumbers[26]! = 2168
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,24) 8 10 10 2 130
      masks032 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[26]! = (-1)
    rw [mixed_signs_code130]
    decide
  · exact Or.inr rfl

theorem mixed_row_code130_index027 :
    MixedNaturalRow directData (130 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 130 27 2102 (31,25) (-1)
  · change directData.mixedMaps[130]!.pairNumbers[27]! = 2102
    rw [mixed_numbers_code130]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,25) 8 2 10 10 130
      masks031 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[130]!.signs[27]! = (-1)
    rw [mixed_signs_code130]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code130 :
    ∀ i : Fin ((mixedCoordinates directData).gram 130).dimension,
      MixedRowSound directData (130 : Fin 256) i := by
  apply mixed_rows_of_natural directData 130 28 mixed_dimension_code130
  intro j
  fin_cases j
  · exact mixed_row_code130_index000
  · exact mixed_row_code130_index001
  · exact mixed_row_code130_index002
  · exact mixed_row_code130_index003
  · exact mixed_row_code130_index004
  · exact mixed_row_code130_index005
  · exact mixed_row_code130_index006
  · exact mixed_row_code130_index007
  · exact mixed_row_code130_index008
  · exact mixed_row_code130_index009
  · exact mixed_row_code130_index010
  · exact mixed_row_code130_index011
  · exact mixed_row_code130_index012
  · exact mixed_row_code130_index013
  · exact mixed_row_code130_index014
  · exact mixed_row_code130_index015
  · exact mixed_row_code130_index016
  · exact mixed_row_code130_index017
  · exact mixed_row_code130_index018
  · exact mixed_row_code130_index019
  · exact mixed_row_code130_index020
  · exact mixed_row_code130_index021
  · exact mixed_row_code130_index022
  · exact mixed_row_code130_index023
  · exact mixed_row_code130_index024
  · exact mixed_row_code130_index025
  · exact mixed_row_code130_index026
  · exact mixed_row_code130_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
