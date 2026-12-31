/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart00.holo_row_code112_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code112_index000 :
    HoloNaturalRow directData (112 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 112 0 792 (sortPair 12 66) 1
  · change directData.holoMaps[112]!.pairNumbers[0]! = 792
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 792 (sortPair 12 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 66) 0 4 0 3 112
      masks012 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[0]! = 1
    rw [holo_signs_code112]
    decide
  · exact Or.inl rfl

theorem holo_row_code112_index001 :
    HoloNaturalRow directData (112 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 112 1 1608 (sortPair 30 63) 1
  · change directData.holoMaps[112]!.pairNumbers[1]! = 1608
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1608 (sortPair 30 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 63) 0 2 0 5 112
      masks030 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[1]! = 1
    rw [holo_signs_code112]
    decide
  · exact Or.inl rfl

theorem holo_row_code112_index002 :
    HoloNaturalRow directData (112 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 112 2 1803 (sortPair 36 57) 1
  · change directData.holoMaps[112]!.pairNumbers[2]! = 1803
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1803 (sortPair 36 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 57) 0 6 0 1 112
      masks036 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[2]! = 1
    rw [holo_signs_code112]
    decide
  · exact Or.inl rfl

theorem holo_row_code112_index003 :
    HoloNaturalRow directData (112 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 112 3 1776 (sortPair 35 61) (-1)
  · change directData.holoMaps[112]!.pairNumbers[3]! = 1776
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1776 (sortPair 35 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 61) 4 6 4 1 112
      masks035 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[3]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index004 :
    HoloNaturalRow directData (112 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 112 4 1745 (sortPair 34 62) (-1)
  · change directData.holoMaps[112]!.pairNumbers[4]! = 1745
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1745 (sortPair 34 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 62) 4 2 4 5 112
      masks034 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[4]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index005 :
    HoloNaturalRow directData (112 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 112 5 1572 (sortPair 29 64) (-1)
  · change directData.holoMaps[112]!.pairNumbers[5]! = 1572
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1572 (sortPair 29 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 64) 2 6 2 1 112
      masks029 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[5]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index006 :
    HoloNaturalRow directData (112 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 112 6 1286 (sortPair 22 65) (-1)
  · change directData.holoMaps[112]!.pairNumbers[6]! = 1286
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1286 (sortPair 22 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 65) 2 4 2 3 112
      masks022 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[6]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index007 :
    HoloNaturalRow directData (112 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 112 7 2054 (sortPair 46 53) (-1)
  · change directData.holoMaps[112]!.pairNumbers[7]! = 2054
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 2054 (sortPair 46 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 53) 1 2 1 5 112
      masks046 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[7]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index008 :
    HoloNaturalRow directData (112 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 112 8 1991 (sortPair 43 56) (-1)
  · change directData.holoMaps[112]!.pairNumbers[8]! = 1991
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1991 (sortPair 43 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 56) 1 4 1 3 112
      masks043 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[8]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_rows_code112 :
    ∀ i : Fin ((holoCoordinates directData).gram 112).dimension,
      HoloRowSound directData (112 : Fin 256) i := by
  apply holo_rows_of_natural directData 112 9 holo_dimension_code112
  intro j
  fin_cases j
  · exact holo_row_code112_index000
  · exact holo_row_code112_index001
  · exact holo_row_code112_index002
  · exact holo_row_code112_index003
  · exact holo_row_code112_index004
  · exact holo_row_code112_index005
  · exact holo_row_code112_index006
  · exact holo_row_code112_index007
  · exact holo_row_code112_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code112_index000 :
    MixedNaturalRow directData (112 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 112 0 870 (12,66) 1
  · change directData.mixedMaps[112]!.pairNumbers[0]! = 870
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,66) 0 4 0 3 112
      masks012 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[0]! = 1
    rw [mixed_signs_code112]
    decide
  · exact Or.inl rfl

theorem mixed_row_code112_index001 :
    MixedNaturalRow directData (112 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 112 1 2073 (30,63) 1
  · change directData.mixedMaps[112]!.pairNumbers[1]! = 2073
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,63) 0 2 0 5 112
      masks030 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[1]! = 1
    rw [mixed_signs_code112]
    decide
  · exact Or.inl rfl

theorem mixed_row_code112_index002 :
    MixedNaturalRow directData (112 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 112 2 2469 (36,57) 1
  · change directData.mixedMaps[112]!.pairNumbers[2]! = 2469
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,57) 0 6 0 1 112
      masks036 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[2]! = 1
    rw [mixed_signs_code112]
    decide
  · exact Or.inl rfl

theorem mixed_row_code112_index003 :
    MixedNaturalRow directData (112 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 112 3 2406 (35,61) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[3]! = 2406
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,61) 4 6 4 1 112
      masks035 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[3]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index004 :
    MixedNaturalRow directData (112 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 112 4 2340 (34,62) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[4]! = 2340
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,62) 4 2 4 5 112
      masks034 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[4]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index005 :
    MixedNaturalRow directData (112 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 112 5 2007 (29,64) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[5]! = 2007
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,64) 2 6 2 1 112
      masks029 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[5]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index006 :
    MixedNaturalRow directData (112 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 112 6 1539 (22,65) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[6]! = 1539
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,65) 2 4 2 3 112
      masks022 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[6]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index007 :
    MixedNaturalRow directData (112 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 112 7 3855 (57,36) 1
  · change directData.mixedMaps[112]!.pairNumbers[7]! = 3855
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,36) 0 1 0 6 112
      masks057 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[7]! = 1
    rw [mixed_signs_code112]
    decide
  · exact Or.inl rfl

theorem mixed_row_code112_index008 :
    MixedNaturalRow directData (112 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 112 8 4251 (63,30) 1
  · change directData.mixedMaps[112]!.pairNumbers[8]! = 4251
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,30) 0 5 0 2 112
      masks063 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[8]! = 1
    rw [mixed_signs_code112]
    decide
  · exact Or.inl rfl

theorem mixed_row_code112_index009 :
    MixedNaturalRow directData (112 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 112 9 4188 (62,34) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[9]! = 4188
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,34) 4 5 4 2 112
      masks062 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[9]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index010 :
    MixedNaturalRow directData (112 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 112 10 4122 (61,35) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[10]! = 4122
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,35) 4 1 4 6 112
      masks061 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[10]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index011 :
    MixedNaturalRow directData (112 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 112 11 4434 (66,12) 1
  · change directData.mixedMaps[112]!.pairNumbers[11]! = 4434
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,12) 0 3 0 4 112
      masks066 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[11]! = 1
    rw [mixed_signs_code112]
    decide
  · exact Or.inl rfl

theorem mixed_row_code112_index012 :
    MixedNaturalRow directData (112 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 112 12 4377 (65,22) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[12]! = 4377
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,22) 2 3 2 4 112
      masks065 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[12]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index013 :
    MixedNaturalRow directData (112 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 112 13 4317 (64,29) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[13]! = 4317
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,29) 2 1 2 6 112
      masks064 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[13]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index014 :
    MixedNaturalRow directData (112 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 112 14 3597 (53,46) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[14]! = 3597
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,46) 1 5 1 2 112
      masks053 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[14]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index015 :
    MixedNaturalRow directData (112 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 112 15 3795 (56,43) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[15]! = 3795
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,43) 1 3 1 4 112
      masks056 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[15]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index016 :
    MixedNaturalRow directData (112 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 112 16 2937 (43,56) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[16]! = 2937
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,56) 1 4 1 3 112
      masks043 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[16]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_row_code112_index017 :
    MixedNaturalRow directData (112 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 112 17 3135 (46,53) (-1)
  · change directData.mixedMaps[112]!.pairNumbers[17]! = 3135
    rw [mixed_numbers_code112]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,53) 1 2 1 5 112
      masks046 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[112]!.signs[17]! = (-1)
    rw [mixed_signs_code112]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code112 :
    ∀ i : Fin ((mixedCoordinates directData).gram 112).dimension,
      MixedRowSound directData (112 : Fin 256) i := by
  apply mixed_rows_of_natural directData 112 18 mixed_dimension_code112
  intro j
  fin_cases j
  · exact mixed_row_code112_index000
  · exact mixed_row_code112_index001
  · exact mixed_row_code112_index002
  · exact mixed_row_code112_index003
  · exact mixed_row_code112_index004
  · exact mixed_row_code112_index005
  · exact mixed_row_code112_index006
  · exact mixed_row_code112_index007
  · exact mixed_row_code112_index008
  · exact mixed_row_code112_index009
  · exact mixed_row_code112_index010
  · exact mixed_row_code112_index011
  · exact mixed_row_code112_index012
  · exact mixed_row_code112_index013
  · exact mixed_row_code112_index014
  · exact mixed_row_code112_index015
  · exact mixed_row_code112_index016
  · exact mixed_row_code112_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
