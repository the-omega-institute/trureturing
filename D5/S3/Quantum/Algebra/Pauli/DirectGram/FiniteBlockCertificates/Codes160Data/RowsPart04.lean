/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart04.holo_row_code164_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code164_index000 :
    HoloNaturalRow directData (164 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 164 0 229 (sortPair 3 34) 1
  · change directData.holoMaps[164]!.pairNumbers[0]! = 229
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 229 (sortPair 3 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 34) 0 8 4 2 164
      masks003 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[0]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index001 :
    HoloNaturalRow directData (164 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 164 1 291 (sortPair 4 33) 1
  · change directData.holoMaps[164]!.pairNumbers[1]! = 291
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 291 (sortPair 4 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 33) 4 0 0 10 164
      masks004 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[1]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index002 :
    HoloNaturalRow directData (164 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 164 2 471 (sortPair 7 30) 1
  · change directData.holoMaps[164]!.pairNumbers[2]! = 471
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 471 (sortPair 7 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 30) 4 8 0 2 164
      masks007 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[2]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index003 :
    HoloNaturalRow directData (164 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 164 3 412 (sortPair 6 31) (-1)
  · change directData.holoMaps[164]!.pairNumbers[3]! = 412
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 412 (sortPair 6 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 31) 12 8 8 2 164
      masks006 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[3]! = (-1)
    rw [holo_signs_code164]
    decide
  · exact Or.inr rfl

theorem holo_row_code164_index004 :
    HoloNaturalRow directData (164 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 164 4 352 (sortPair 5 32) (-1)
  · change directData.holoMaps[164]!.pairNumbers[4]! = 352
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 352 (sortPair 5 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 32) 12 0 8 10 164
      masks005 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[4]! = (-1)
    rw [holo_signs_code164]
    decide
  · exact Or.inr rfl

theorem holo_row_code164_index005 :
    HoloNaturalRow directData (164 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 164 5 707 (sortPair 11 36) 1
  · change directData.holoMaps[164]!.pairNumbers[5]! = 707
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 707 (sortPair 11 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 36) 4 12 0 6 164
      masks011 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[5]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index006 :
    HoloNaturalRow directData (164 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 164 6 920 (sortPair 15 35) 1
  · change directData.holoMaps[164]!.pairNumbers[6]! = 920
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 920 (sortPair 15 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 35) 0 12 4 6 164
      masks015 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[6]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index007 :
    HoloNaturalRow directData (164 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 164 7 1156 (sortPair 20 26) (-1)
  · change directData.holoMaps[164]!.pairNumbers[7]! = 1156
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 1156 (sortPair 20 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 26) 6 0 2 10 164
      masks020 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[7]! = (-1)
    rw [holo_signs_code164]
    decide
  · exact Or.inr rfl

theorem holo_row_code164_index008 :
    HoloNaturalRow directData (164 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 164 8 1110 (sortPair 19 27) (-1)
  · change directData.holoMaps[164]!.pairNumbers[8]! = 1110
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 1110 (sortPair 19 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 27) 2 8 6 2 164
      masks019 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[8]! = (-1)
    rw [holo_signs_code164]
    decide
  · exact Or.inr rfl

theorem holo_rows_code164 :
    ∀ i : Fin ((holoCoordinates directData).gram 164).dimension,
      HoloRowSound directData (164 : Fin 256) i := by
  apply holo_rows_of_natural directData 164 9 holo_dimension_code164
  intro j
  fin_cases j
  · exact holo_row_code164_index000
  · exact holo_row_code164_index001
  · exact holo_row_code164_index002
  · exact holo_row_code164_index003
  · exact holo_row_code164_index004
  · exact holo_row_code164_index005
  · exact holo_row_code164_index006
  · exact holo_row_code164_index007
  · exact holo_row_code164_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code164_index000 :
    MixedNaturalRow directData (164 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 164 0 235 (3,34) 1
  · change directData.mixedMaps[164]!.pairNumbers[0]! = 235
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,34) 0 8 4 2 164
      masks003 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[0]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index001 :
    MixedNaturalRow directData (164 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 164 1 301 (4,33) 1
  · change directData.mixedMaps[164]!.pairNumbers[1]! = 301
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,33) 4 0 0 10 164
      masks004 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[1]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index002 :
    MixedNaturalRow directData (164 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 164 2 499 (7,30) 1
  · change directData.mixedMaps[164]!.pairNumbers[2]! = 499
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,30) 4 8 0 2 164
      masks007 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[2]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index003 :
    MixedNaturalRow directData (164 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 164 3 433 (6,31) (-1)
  · change directData.mixedMaps[164]!.pairNumbers[3]! = 433
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,31) 12 8 8 2 164
      masks006 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[3]! = (-1)
    rw [mixed_signs_code164]
    decide
  · exact Or.inr rfl

theorem mixed_row_code164_index004 :
    MixedNaturalRow directData (164 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 164 4 367 (5,32) (-1)
  · change directData.mixedMaps[164]!.pairNumbers[4]! = 367
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,32) 12 0 8 10 164
      masks005 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[4]! = (-1)
    rw [mixed_signs_code164]
    decide
  · exact Or.inr rfl

theorem mixed_row_code164_index005 :
    MixedNaturalRow directData (164 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 164 5 773 (11,36) 1
  · change directData.mixedMaps[164]!.pairNumbers[5]! = 773
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,36) 4 12 0 6 164
      masks011 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[5]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index006 :
    MixedNaturalRow directData (164 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 164 6 1040 (15,35) 1
  · change directData.mixedMaps[164]!.pairNumbers[6]! = 1040
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,35) 0 12 4 6 164
      masks015 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[6]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index007 :
    MixedNaturalRow directData (164 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 164 7 2017 (30,7) 1
  · change directData.mixedMaps[164]!.pairNumbers[7]! = 2017
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,7) 0 2 4 8 164
      masks030 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[7]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index008 :
    MixedNaturalRow directData (164 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 164 8 2215 (33,4) 1
  · change directData.mixedMaps[164]!.pairNumbers[8]! = 2215
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,4) 0 10 4 0 164
      masks033 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[8]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index009 :
    MixedNaturalRow directData (164 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 164 9 2149 (32,5) (-1)
  · change directData.mixedMaps[164]!.pairNumbers[9]! = 2149
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,5) 8 10 12 0 164
      masks032 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[9]! = (-1)
    rw [mixed_signs_code164]
    decide
  · exact Or.inr rfl

theorem mixed_row_code164_index010 :
    MixedNaturalRow directData (164 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 164 10 2083 (31,6) (-1)
  · change directData.mixedMaps[164]!.pairNumbers[10]! = 2083
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,6) 8 2 12 8 164
      masks031 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[10]! = (-1)
    rw [mixed_signs_code164]
    decide
  · exact Or.inr rfl

theorem mixed_row_code164_index011 :
    MixedNaturalRow directData (164 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 164 11 2281 (34,3) 1
  · change directData.mixedMaps[164]!.pairNumbers[11]! = 2281
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,3) 4 2 0 8 164
      masks034 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[11]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index012 :
    MixedNaturalRow directData (164 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 164 12 2360 (35,15) 1
  · change directData.mixedMaps[164]!.pairNumbers[12]! = 2360
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,15) 4 6 0 12 164
      masks035 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[12]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index013 :
    MixedNaturalRow directData (164 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 164 13 2423 (36,11) 1
  · change directData.mixedMaps[164]!.pairNumbers[13]! = 2423
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,11) 0 6 4 12 164
      masks036 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[13]! = 1
    rw [mixed_signs_code164]
    decide
  · exact Or.inl rfl

theorem mixed_row_code164_index014 :
    MixedNaturalRow directData (164 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 164 14 1762 (26,20) (-1)
  · change directData.mixedMaps[164]!.pairNumbers[14]! = 1762
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,20) 2 10 6 0 164
      masks026 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[14]! = (-1)
    rw [mixed_signs_code164]
    decide
  · exact Or.inr rfl

theorem mixed_row_code164_index015 :
    MixedNaturalRow directData (164 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 164 15 1828 (27,19) (-1)
  · change directData.mixedMaps[164]!.pairNumbers[15]! = 1828
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,19) 6 2 2 8 164
      masks027 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[15]! = (-1)
    rw [mixed_signs_code164]
    decide
  · exact Or.inr rfl

theorem mixed_row_code164_index016 :
    MixedNaturalRow directData (164 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 164 16 1300 (19,27) (-1)
  · change directData.mixedMaps[164]!.pairNumbers[16]! = 1300
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,27) 2 8 6 2 164
      masks019 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[16]! = (-1)
    rw [mixed_signs_code164]
    decide
  · exact Or.inr rfl

theorem mixed_row_code164_index017 :
    MixedNaturalRow directData (164 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 164 17 1366 (20,26) (-1)
  · change directData.mixedMaps[164]!.pairNumbers[17]! = 1366
    rw [mixed_numbers_code164]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,26) 6 0 2 10 164
      masks020 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[164]!.signs[17]! = (-1)
    rw [mixed_signs_code164]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code164 :
    ∀ i : Fin ((mixedCoordinates directData).gram 164).dimension,
      MixedRowSound directData (164 : Fin 256) i := by
  apply mixed_rows_of_natural directData 164 18 mixed_dimension_code164
  intro j
  fin_cases j
  · exact mixed_row_code164_index000
  · exact mixed_row_code164_index001
  · exact mixed_row_code164_index002
  · exact mixed_row_code164_index003
  · exact mixed_row_code164_index004
  · exact mixed_row_code164_index005
  · exact mixed_row_code164_index006
  · exact mixed_row_code164_index007
  · exact mixed_row_code164_index008
  · exact mixed_row_code164_index009
  · exact mixed_row_code164_index010
  · exact mixed_row_code164_index011
  · exact mixed_row_code164_index012
  · exact mixed_row_code164_index013
  · exact mixed_row_code164_index014
  · exact mixed_row_code164_index015
  · exact mixed_row_code164_index016
  · exact mixed_row_code164_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
