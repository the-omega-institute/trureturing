/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart06.holo_row_code230_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code230_index000 :
    HoloNaturalRow directData (230 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 230 0 223 (sortPair 3 28) 1
  · change directData.holoMaps[230]!.pairNumbers[0]! = 223
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 223 (sortPair 3 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 28) 0 8 6 6 230
      masks003 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[0]! = 1
    rw [holo_signs_code230]
    decide
  · exact Or.inl rfl

theorem holo_row_code230_index001 :
    HoloNaturalRow directData (230 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 230 1 526 (sortPair 8 26) 1
  · change directData.holoMaps[230]!.pairNumbers[1]! = 526
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 526 (sortPair 8 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 26) 4 4 2 10 230
      masks008 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[1]! = 1
    rw [holo_signs_code230]
    decide
  · exact Or.inl rfl

theorem holo_row_code230_index002 :
    HoloNaturalRow directData (230 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 230 2 694 (sortPair 11 23) 1
  · change directData.holoMaps[230]!.pairNumbers[2]! = 694
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 694 (sortPair 11 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 23) 4 12 2 2 230
      masks011 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[2]! = 1
    rw [holo_signs_code230]
    decide
  · exact Or.inl rfl

theorem holo_row_code230_index003 :
    HoloNaturalRow directData (230 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 230 3 639 (sortPair 10 24) (-1)
  · change directData.holoMaps[230]!.pairNumbers[3]! = 639
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 639 (sortPair 10 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 24) 12 12 10 2 230
      masks010 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[3]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index004 :
    HoloNaturalRow directData (230 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 230 4 583 (sortPair 9 25) (-1)
  · change directData.holoMaps[230]!.pairNumbers[4]! = 583
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 583 (sortPair 9 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 25) 12 4 10 10 230
      masks009 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[4]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index005 :
    HoloNaturalRow directData (230 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 230 5 470 (sortPair 7 29) (-1)
  · change directData.holoMaps[230]!.pairNumbers[5]! = 470
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 470 (sortPair 7 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 29) 4 8 2 6 230
      masks007 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[5]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index006 :
    HoloNaturalRow directData (230 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 230 6 912 (sortPair 15 27) (-1)
  · change directData.holoMaps[230]!.pairNumbers[6]! = 912
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 912 (sortPair 15 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 27) 0 12 6 2 230
      masks015 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[6]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index007 :
    HoloNaturalRow directData (230 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 230 7 1118 (sortPair 19 35) (-1)
  · change directData.holoMaps[230]!.pairNumbers[7]! = 1118
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 1118 (sortPair 19 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 35) 2 8 4 6 230
      masks019 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[7]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index008 :
    HoloNaturalRow directData (230 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 230 8 1209 (sortPair 21 33) (-1)
  · change directData.holoMaps[230]!.pairNumbers[8]! = 1209
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 1209 (sortPair 21 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 33) 6 4 0 10 230
      masks021 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[8]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_rows_code230 :
    ∀ i : Fin ((holoCoordinates directData).gram 230).dimension,
      HoloRowSound directData (230 : Fin 256) i := by
  apply holo_rows_of_natural directData 230 9 holo_dimension_code230
  intro j
  fin_cases j
  · exact holo_row_code230_index000
  · exact holo_row_code230_index001
  · exact holo_row_code230_index002
  · exact holo_row_code230_index003
  · exact holo_row_code230_index004
  · exact holo_row_code230_index005
  · exact holo_row_code230_index006
  · exact holo_row_code230_index007
  · exact holo_row_code230_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code230_index000 :
    MixedNaturalRow directData (230 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 230 0 229 (3,28) 1
  · change directData.mixedMaps[230]!.pairNumbers[0]! = 229
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,28) 0 8 6 6 230
      masks003 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[0]! = 1
    rw [mixed_signs_code230]
    decide
  · exact Or.inl rfl

theorem mixed_row_code230_index001 :
    MixedNaturalRow directData (230 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 230 1 562 (8,26) 1
  · change directData.mixedMaps[230]!.pairNumbers[1]! = 562
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,26) 4 4 2 10 230
      masks008 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[1]! = 1
    rw [mixed_signs_code230]
    decide
  · exact Or.inl rfl

theorem mixed_row_code230_index002 :
    MixedNaturalRow directData (230 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 230 2 760 (11,23) 1
  · change directData.mixedMaps[230]!.pairNumbers[2]! = 760
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,23) 4 12 2 2 230
      masks011 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[2]! = 1
    rw [mixed_signs_code230]
    decide
  · exact Or.inl rfl

theorem mixed_row_code230_index003 :
    MixedNaturalRow directData (230 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 230 3 694 (10,24) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[3]! = 694
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,24) 12 12 10 2 230
      masks010 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[3]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index004 :
    MixedNaturalRow directData (230 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 230 4 628 (9,25) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[4]! = 628
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,25) 12 4 10 10 230
      masks009 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[4]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index005 :
    MixedNaturalRow directData (230 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 230 5 498 (7,29) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[5]! = 498
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,29) 4 8 2 6 230
      masks007 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[5]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index006 :
    MixedNaturalRow directData (230 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 230 6 1032 (15,27) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[6]! = 1032
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,27) 0 12 6 2 230
      masks015 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[6]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index007 :
    MixedNaturalRow directData (230 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 230 7 1552 (23,11) 1
  · change directData.mixedMaps[230]!.pairNumbers[7]! = 1552
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,11) 2 2 4 12 230
      masks023 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[7]! = 1
    rw [mixed_signs_code230]
    decide
  · exact Or.inl rfl

theorem mixed_row_code230_index008 :
    MixedNaturalRow directData (230 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 230 8 1750 (26,8) 1
  · change directData.mixedMaps[230]!.pairNumbers[8]! = 1750
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,8) 2 10 4 4 230
      masks026 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[8]! = 1
    rw [mixed_signs_code230]
    decide
  · exact Or.inl rfl

theorem mixed_row_code230_index009 :
    MixedNaturalRow directData (230 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 230 9 1684 (25,9) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[9]! = 1684
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,9) 10 10 12 4 230
      masks025 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[9]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index010 :
    MixedNaturalRow directData (230 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 230 10 1618 (24,10) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[10]! = 1618
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,10) 10 2 12 12 230
      masks024 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[10]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index011 :
    MixedNaturalRow directData (230 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 230 11 1879 (28,3) 1
  · change directData.mixedMaps[230]!.pairNumbers[11]! = 1879
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,3) 6 6 0 8 230
      masks028 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[11]! = 1
    rw [mixed_signs_code230]
    decide
  · exact Or.inl rfl

theorem mixed_row_code230_index012 :
    MixedNaturalRow directData (230 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 230 12 1824 (27,15) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[12]! = 1824
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,15) 6 2 0 12 230
      masks027 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[12]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index013 :
    MixedNaturalRow directData (230 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 230 13 1950 (29,7) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[13]! = 1950
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,7) 2 6 4 8 230
      masks029 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[13]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index014 :
    MixedNaturalRow directData (230 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 230 14 1308 (19,35) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[14]! = 1308
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,35) 2 8 4 6 230
      masks019 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[14]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index015 :
    MixedNaturalRow directData (230 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 230 15 1440 (21,33) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[15]! = 1440
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,33) 6 4 0 10 230
      masks021 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[15]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index016 :
    MixedNaturalRow directData (230 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 230 16 2232 (33,21) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[16]! = 2232
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,21) 0 10 6 4 230
      masks033 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[16]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_row_code230_index017 :
    MixedNaturalRow directData (230 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 230 17 2364 (35,19) (-1)
  · change directData.mixedMaps[230]!.pairNumbers[17]! = 2364
    rw [mixed_numbers_code230]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,19) 4 6 2 8 230
      masks035 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[230]!.signs[17]! = (-1)
    rw [mixed_signs_code230]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code230 :
    ∀ i : Fin ((mixedCoordinates directData).gram 230).dimension,
      MixedRowSound directData (230 : Fin 256) i := by
  apply mixed_rows_of_natural directData 230 18 mixed_dimension_code230
  intro j
  fin_cases j
  · exact mixed_row_code230_index000
  · exact mixed_row_code230_index001
  · exact mixed_row_code230_index002
  · exact mixed_row_code230_index003
  · exact mixed_row_code230_index004
  · exact mixed_row_code230_index005
  · exact mixed_row_code230_index006
  · exact mixed_row_code230_index007
  · exact mixed_row_code230_index008
  · exact mixed_row_code230_index009
  · exact mixed_row_code230_index010
  · exact mixed_row_code230_index011
  · exact mixed_row_code230_index012
  · exact mixed_row_code230_index013
  · exact mixed_row_code230_index014
  · exact mixed_row_code230_index015
  · exact mixed_row_code230_index016
  · exact mixed_row_code230_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
