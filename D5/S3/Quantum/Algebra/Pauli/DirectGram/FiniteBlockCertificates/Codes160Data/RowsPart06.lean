/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart06.holo_row_code166_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code166_index000 :
    HoloNaturalRow directData (166 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 166 0 222 (sortPair 3 27) 1
  · change directData.holoMaps[166]!.pairNumbers[0]! = 222
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 222 (sortPair 3 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 27) 0 8 6 2 166
      masks003 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[0]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index001 :
    HoloNaturalRow directData (166 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 166 1 284 (sortPair 4 26) 1
  · change directData.holoMaps[166]!.pairNumbers[1]! = 284
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 284 (sortPair 4 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 26) 4 0 2 10 166
      masks004 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[1]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index002 :
    HoloNaturalRow directData (166 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 166 2 464 (sortPair 7 23) 1
  · change directData.holoMaps[166]!.pairNumbers[2]! = 464
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 464 (sortPair 7 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 23) 4 8 2 2 166
      masks007 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[2]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index003 :
    HoloNaturalRow directData (166 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 166 3 405 (sortPair 6 24) (-1)
  · change directData.holoMaps[166]!.pairNumbers[3]! = 405
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 405 (sortPair 6 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 24) 12 8 10 2 166
      masks006 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[3]! = (-1)
    rw [holo_signs_code166]
    decide
  · exact Or.inr rfl

theorem holo_row_code166_index004 :
    HoloNaturalRow directData (166 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 166 4 345 (sortPair 5 25) (-1)
  · change directData.holoMaps[166]!.pairNumbers[4]! = 345
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 345 (sortPair 5 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 25) 12 0 10 10 166
      masks005 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[4]! = (-1)
    rw [holo_signs_code166]
    decide
  · exact Or.inr rfl

theorem holo_row_code166_index005 :
    HoloNaturalRow directData (166 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 166 5 700 (sortPair 11 29) 1
  · change directData.holoMaps[166]!.pairNumbers[5]! = 700
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 700 (sortPair 11 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 29) 4 12 2 6 166
      masks011 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[5]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index006 :
    HoloNaturalRow directData (166 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 166 6 913 (sortPair 15 28) 1
  · change directData.holoMaps[166]!.pairNumbers[6]! = 913
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 913 (sortPair 15 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 28) 0 12 6 6 166
      masks015 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[6]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index007 :
    HoloNaturalRow directData (166 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 166 7 1117 (sortPair 19 34) (-1)
  · change directData.holoMaps[166]!.pairNumbers[7]! = 1117
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 1117 (sortPair 19 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 34) 2 8 4 2 166
      masks019 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[7]! = (-1)
    rw [holo_signs_code166]
    decide
  · exact Or.inr rfl

theorem holo_row_code166_index008 :
    HoloNaturalRow directData (166 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 166 8 1163 (sortPair 20 33) (-1)
  · change directData.holoMaps[166]!.pairNumbers[8]! = 1163
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 1163 (sortPair 20 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 33) 6 0 0 10 166
      masks020 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[8]! = (-1)
    rw [holo_signs_code166]
    decide
  · exact Or.inr rfl

theorem holo_rows_code166 :
    ∀ i : Fin ((holoCoordinates directData).gram 166).dimension,
      HoloRowSound directData (166 : Fin 256) i := by
  apply holo_rows_of_natural directData 166 9 holo_dimension_code166
  intro j
  fin_cases j
  · exact holo_row_code166_index000
  · exact holo_row_code166_index001
  · exact holo_row_code166_index002
  · exact holo_row_code166_index003
  · exact holo_row_code166_index004
  · exact holo_row_code166_index005
  · exact holo_row_code166_index006
  · exact holo_row_code166_index007
  · exact holo_row_code166_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code166_index000 :
    MixedNaturalRow directData (166 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 166 0 228 (3,27) 1
  · change directData.mixedMaps[166]!.pairNumbers[0]! = 228
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,27) 0 8 6 2 166
      masks003 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[0]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index001 :
    MixedNaturalRow directData (166 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 166 1 294 (4,26) 1
  · change directData.mixedMaps[166]!.pairNumbers[1]! = 294
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,26) 4 0 2 10 166
      masks004 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[1]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index002 :
    MixedNaturalRow directData (166 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 166 2 492 (7,23) 1
  · change directData.mixedMaps[166]!.pairNumbers[2]! = 492
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,23) 4 8 2 2 166
      masks007 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[2]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index003 :
    MixedNaturalRow directData (166 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 166 3 426 (6,24) (-1)
  · change directData.mixedMaps[166]!.pairNumbers[3]! = 426
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,24) 12 8 10 2 166
      masks006 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[3]! = (-1)
    rw [mixed_signs_code166]
    decide
  · exact Or.inr rfl

theorem mixed_row_code166_index004 :
    MixedNaturalRow directData (166 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 166 4 360 (5,25) (-1)
  · change directData.mixedMaps[166]!.pairNumbers[4]! = 360
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,25) 12 0 10 10 166
      masks005 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[4]! = (-1)
    rw [mixed_signs_code166]
    decide
  · exact Or.inr rfl

theorem mixed_row_code166_index005 :
    MixedNaturalRow directData (166 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 166 5 766 (11,29) 1
  · change directData.mixedMaps[166]!.pairNumbers[5]! = 766
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,29) 4 12 2 6 166
      masks011 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[5]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index006 :
    MixedNaturalRow directData (166 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 166 6 1033 (15,28) 1
  · change directData.mixedMaps[166]!.pairNumbers[6]! = 1033
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,28) 0 12 6 6 166
      masks015 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[6]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index007 :
    MixedNaturalRow directData (166 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 166 7 1548 (23,7) 1
  · change directData.mixedMaps[166]!.pairNumbers[7]! = 1548
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,7) 2 2 4 8 166
      masks023 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[7]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index008 :
    MixedNaturalRow directData (166 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 166 8 1746 (26,4) 1
  · change directData.mixedMaps[166]!.pairNumbers[8]! = 1746
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,4) 2 10 4 0 166
      masks026 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[8]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index009 :
    MixedNaturalRow directData (166 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 166 9 1680 (25,5) (-1)
  · change directData.mixedMaps[166]!.pairNumbers[9]! = 1680
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,5) 10 10 12 0 166
      masks025 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[9]! = (-1)
    rw [mixed_signs_code166]
    decide
  · exact Or.inr rfl

theorem mixed_row_code166_index010 :
    MixedNaturalRow directData (166 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 166 10 1614 (24,6) (-1)
  · change directData.mixedMaps[166]!.pairNumbers[10]! = 1614
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,6) 10 2 12 8 166
      masks024 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[10]! = (-1)
    rw [mixed_signs_code166]
    decide
  · exact Or.inr rfl

theorem mixed_row_code166_index011 :
    MixedNaturalRow directData (166 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 166 11 1812 (27,3) 1
  · change directData.mixedMaps[166]!.pairNumbers[11]! = 1812
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,3) 6 2 0 8 166
      masks027 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[11]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index012 :
    MixedNaturalRow directData (166 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 166 12 1891 (28,15) 1
  · change directData.mixedMaps[166]!.pairNumbers[12]! = 1891
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,15) 6 6 0 12 166
      masks028 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[12]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index013 :
    MixedNaturalRow directData (166 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 166 13 1954 (29,11) 1
  · change directData.mixedMaps[166]!.pairNumbers[13]! = 1954
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,11) 2 6 4 12 166
      masks029 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[13]! = 1
    rw [mixed_signs_code166]
    decide
  · exact Or.inl rfl

theorem mixed_row_code166_index014 :
    MixedNaturalRow directData (166 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 166 14 1307 (19,34) (-1)
  · change directData.mixedMaps[166]!.pairNumbers[14]! = 1307
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,34) 2 8 4 2 166
      masks019 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[14]! = (-1)
    rw [mixed_signs_code166]
    decide
  · exact Or.inr rfl

theorem mixed_row_code166_index015 :
    MixedNaturalRow directData (166 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 166 15 1373 (20,33) (-1)
  · change directData.mixedMaps[166]!.pairNumbers[15]! = 1373
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,33) 6 0 0 10 166
      masks020 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[15]! = (-1)
    rw [mixed_signs_code166]
    decide
  · exact Or.inr rfl

theorem mixed_row_code166_index016 :
    MixedNaturalRow directData (166 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 166 16 2231 (33,20) (-1)
  · change directData.mixedMaps[166]!.pairNumbers[16]! = 2231
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,20) 0 10 6 0 166
      masks033 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[16]! = (-1)
    rw [mixed_signs_code166]
    decide
  · exact Or.inr rfl

theorem mixed_row_code166_index017 :
    MixedNaturalRow directData (166 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 166 17 2297 (34,19) (-1)
  · change directData.mixedMaps[166]!.pairNumbers[17]! = 2297
    rw [mixed_numbers_code166]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,19) 4 2 2 8 166
      masks034 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[166]!.signs[17]! = (-1)
    rw [mixed_signs_code166]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code166 :
    ∀ i : Fin ((mixedCoordinates directData).gram 166).dimension,
      MixedRowSound directData (166 : Fin 256) i := by
  apply mixed_rows_of_natural directData 166 18 mixed_dimension_code166
  intro j
  fin_cases j
  · exact mixed_row_code166_index000
  · exact mixed_row_code166_index001
  · exact mixed_row_code166_index002
  · exact mixed_row_code166_index003
  · exact mixed_row_code166_index004
  · exact mixed_row_code166_index005
  · exact mixed_row_code166_index006
  · exact mixed_row_code166_index007
  · exact mixed_row_code166_index008
  · exact mixed_row_code166_index009
  · exact mixed_row_code166_index010
  · exact mixed_row_code166_index011
  · exact mixed_row_code166_index012
  · exact mixed_row_code166_index013
  · exact mixed_row_code166_index014
  · exact mixed_row_code166_index015
  · exact mixed_row_code166_index016
  · exact mixed_row_code166_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
