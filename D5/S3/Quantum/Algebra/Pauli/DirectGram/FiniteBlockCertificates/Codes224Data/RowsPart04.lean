/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart04.holo_row_code228_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code228_index000 :
    HoloNaturalRow directData (228 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 228 0 230 (sortPair 3 35) 1
  · change directData.holoMaps[228]!.pairNumbers[0]! = 230
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 230 (sortPair 3 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 35) 0 8 4 6 228
      masks003 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[0]! = 1
    rw [holo_signs_code228]
    decide
  · exact Or.inl rfl

theorem holo_row_code228_index001 :
    HoloNaturalRow directData (228 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 228 1 533 (sortPair 8 33) 1
  · change directData.holoMaps[228]!.pairNumbers[1]! = 533
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 533 (sortPair 8 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 33) 4 4 0 10 228
      masks008 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[1]! = 1
    rw [holo_signs_code228]
    decide
  · exact Or.inl rfl

theorem holo_row_code228_index002 :
    HoloNaturalRow directData (228 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 228 2 701 (sortPair 11 30) 1
  · change directData.holoMaps[228]!.pairNumbers[2]! = 701
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 701 (sortPair 11 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 30) 4 12 0 2 228
      masks011 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[2]! = 1
    rw [holo_signs_code228]
    decide
  · exact Or.inl rfl

theorem holo_row_code228_index003 :
    HoloNaturalRow directData (228 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 228 3 646 (sortPair 10 31) (-1)
  · change directData.holoMaps[228]!.pairNumbers[3]! = 646
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 646 (sortPair 10 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 31) 12 12 8 2 228
      masks010 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[3]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index004 :
    HoloNaturalRow directData (228 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 228 4 590 (sortPair 9 32) (-1)
  · change directData.holoMaps[228]!.pairNumbers[4]! = 590
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 590 (sortPair 9 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 32) 12 4 8 10 228
      masks009 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[4]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index005 :
    HoloNaturalRow directData (228 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 228 5 477 (sortPair 7 36) (-1)
  · change directData.holoMaps[228]!.pairNumbers[5]! = 477
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 477 (sortPair 7 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 36) 4 8 0 6 228
      masks007 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[5]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index006 :
    HoloNaturalRow directData (228 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 228 6 919 (sortPair 15 34) (-1)
  · change directData.holoMaps[228]!.pairNumbers[6]! = 919
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 919 (sortPair 15 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 34) 0 12 4 2 228
      masks015 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[6]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index007 :
    HoloNaturalRow directData (228 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 228 7 1202 (sortPair 21 26) (-1)
  · change directData.holoMaps[228]!.pairNumbers[7]! = 1202
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 1202 (sortPair 21 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 26) 6 4 2 10 228
      masks021 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[7]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_row_code228_index008 :
    HoloNaturalRow directData (228 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 228 8 1111 (sortPair 19 28) (-1)
  · change directData.holoMaps[228]!.pairNumbers[8]! = 1111
    rw [holo_numbers_code228]
    decide
  · exact row_decode_of_list_query directData 1111 (sortPair 19 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 28) 2 8 6 6 228
      masks019 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[228]!.signs[8]! = (-1)
    rw [holo_signs_code228]
    decide
  · exact Or.inr rfl

theorem holo_rows_code228 :
    ∀ i : Fin ((holoCoordinates directData).gram 228).dimension,
      HoloRowSound directData (228 : Fin 256) i := by
  apply holo_rows_of_natural directData 228 9 holo_dimension_code228
  intro j
  fin_cases j
  · exact holo_row_code228_index000
  · exact holo_row_code228_index001
  · exact holo_row_code228_index002
  · exact holo_row_code228_index003
  · exact holo_row_code228_index004
  · exact holo_row_code228_index005
  · exact holo_row_code228_index006
  · exact holo_row_code228_index007
  · exact holo_row_code228_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code228_index000 :
    MixedNaturalRow directData (228 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 228 0 236 (3,35) 1
  · change directData.mixedMaps[228]!.pairNumbers[0]! = 236
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,35) 0 8 4 6 228
      masks003 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[0]! = 1
    rw [mixed_signs_code228]
    decide
  · exact Or.inl rfl

theorem mixed_row_code228_index001 :
    MixedNaturalRow directData (228 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 228 1 569 (8,33) 1
  · change directData.mixedMaps[228]!.pairNumbers[1]! = 569
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,33) 4 4 0 10 228
      masks008 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[1]! = 1
    rw [mixed_signs_code228]
    decide
  · exact Or.inl rfl

theorem mixed_row_code228_index002 :
    MixedNaturalRow directData (228 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 228 2 767 (11,30) 1
  · change directData.mixedMaps[228]!.pairNumbers[2]! = 767
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,30) 4 12 0 2 228
      masks011 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[2]! = 1
    rw [mixed_signs_code228]
    decide
  · exact Or.inl rfl

theorem mixed_row_code228_index003 :
    MixedNaturalRow directData (228 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 228 3 701 (10,31) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[3]! = 701
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,31) 12 12 8 2 228
      masks010 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[3]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index004 :
    MixedNaturalRow directData (228 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 228 4 635 (9,32) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[4]! = 635
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,32) 12 4 8 10 228
      masks009 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[4]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index005 :
    MixedNaturalRow directData (228 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 228 5 505 (7,36) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[5]! = 505
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,36) 4 8 0 6 228
      masks007 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[5]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index006 :
    MixedNaturalRow directData (228 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 228 6 1039 (15,34) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[6]! = 1039
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,34) 0 12 4 2 228
      masks015 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[6]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index007 :
    MixedNaturalRow directData (228 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 228 7 2021 (30,11) 1
  · change directData.mixedMaps[228]!.pairNumbers[7]! = 2021
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,11) 0 2 4 12 228
      masks030 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[7]! = 1
    rw [mixed_signs_code228]
    decide
  · exact Or.inl rfl

theorem mixed_row_code228_index008 :
    MixedNaturalRow directData (228 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 228 8 2219 (33,8) 1
  · change directData.mixedMaps[228]!.pairNumbers[8]! = 2219
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,8) 0 10 4 4 228
      masks033 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[8]! = 1
    rw [mixed_signs_code228]
    decide
  · exact Or.inl rfl

theorem mixed_row_code228_index009 :
    MixedNaturalRow directData (228 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 228 9 2153 (32,9) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[9]! = 2153
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,9) 8 10 12 4 228
      masks032 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[9]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index010 :
    MixedNaturalRow directData (228 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 228 10 2087 (31,10) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[10]! = 2087
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,10) 8 2 12 12 228
      masks031 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[10]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index011 :
    MixedNaturalRow directData (228 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 228 11 2348 (35,3) 1
  · change directData.mixedMaps[228]!.pairNumbers[11]! = 2348
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,3) 4 6 0 8 228
      masks035 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[11]! = 1
    rw [mixed_signs_code228]
    decide
  · exact Or.inl rfl

theorem mixed_row_code228_index012 :
    MixedNaturalRow directData (228 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 228 12 2293 (34,15) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[12]! = 2293
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,15) 4 2 0 12 228
      masks034 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[12]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index013 :
    MixedNaturalRow directData (228 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 228 13 2419 (36,7) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[13]! = 2419
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,7) 0 6 4 8 228
      masks036 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[13]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index014 :
    MixedNaturalRow directData (228 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 228 14 1763 (26,21) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[14]! = 1763
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,21) 2 10 6 4 228
      masks026 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[14]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index015 :
    MixedNaturalRow directData (228 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 228 15 1895 (28,19) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[15]! = 1895
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,19) 6 6 2 8 228
      masks028 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[15]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index016 :
    MixedNaturalRow directData (228 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 228 16 1301 (19,28) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[16]! = 1301
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,28) 2 8 6 6 228
      masks019 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[16]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_row_code228_index017 :
    MixedNaturalRow directData (228 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 228 17 1433 (21,26) (-1)
  · change directData.mixedMaps[228]!.pairNumbers[17]! = 1433
    rw [mixed_numbers_code228]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,26) 6 4 2 10 228
      masks021 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[228]!.signs[17]! = (-1)
    rw [mixed_signs_code228]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code228 :
    ∀ i : Fin ((mixedCoordinates directData).gram 228).dimension,
      MixedRowSound directData (228 : Fin 256) i := by
  apply mixed_rows_of_natural directData 228 18 mixed_dimension_code228
  intro j
  fin_cases j
  · exact mixed_row_code228_index000
  · exact mixed_row_code228_index001
  · exact mixed_row_code228_index002
  · exact mixed_row_code228_index003
  · exact mixed_row_code228_index004
  · exact mixed_row_code228_index005
  · exact mixed_row_code228_index006
  · exact mixed_row_code228_index007
  · exact mixed_row_code228_index008
  · exact mixed_row_code228_index009
  · exact mixed_row_code228_index010
  · exact mixed_row_code228_index011
  · exact mixed_row_code228_index012
  · exact mixed_row_code228_index013
  · exact mixed_row_code228_index014
  · exact mixed_row_code228_index015
  · exact mixed_row_code228_index016
  · exact mixed_row_code228_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
