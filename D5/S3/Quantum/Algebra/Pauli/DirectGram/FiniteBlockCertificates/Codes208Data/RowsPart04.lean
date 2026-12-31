/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart04.holo_row_code212_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code212_index000 :
    HoloNaturalRow directData (212 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 212 0 257 (sortPair 3 62) 1
  · change directData.holoMaps[212]!.pairNumbers[0]! = 257
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 257 (sortPair 3 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 62) 0 8 4 5 212
      masks003 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[0]! = 1
    rw [holo_signs_code212]
    decide
  · exact Or.inl rfl

theorem holo_row_code212_index001 :
    HoloNaturalRow directData (212 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 212 1 560 (sortPair 8 60) 1
  · change directData.holoMaps[212]!.pairNumbers[1]! = 560
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 560 (sortPair 8 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 60) 4 4 0 9 212
      masks008 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[1]! = 1
    rw [holo_signs_code212]
    decide
  · exact Or.inl rfl

theorem holo_row_code212_index002 :
    HoloNaturalRow directData (212 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 212 2 728 (sortPair 11 57) 1
  · change directData.holoMaps[212]!.pairNumbers[2]! = 728
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 728 (sortPair 11 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 57) 4 12 0 1 212
      masks011 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[2]! = 1
    rw [holo_signs_code212]
    decide
  · exact Or.inl rfl

theorem holo_row_code212_index003 :
    HoloNaturalRow directData (212 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 212 3 673 (sortPair 10 58) (-1)
  · change directData.holoMaps[212]!.pairNumbers[3]! = 673
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 673 (sortPair 10 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 58) 12 12 8 1 212
      masks010 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[3]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index004 :
    HoloNaturalRow directData (212 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 212 4 617 (sortPair 9 59) (-1)
  · change directData.holoMaps[212]!.pairNumbers[4]! = 617
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 617 (sortPair 9 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 59) 12 4 8 9 212
      masks009 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[4]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index005 :
    HoloNaturalRow directData (212 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 212 5 504 (sortPair 7 63) (-1)
  · change directData.holoMaps[212]!.pairNumbers[5]! = 504
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 504 (sortPair 7 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 63) 4 8 0 5 212
      masks007 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[5]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index006 :
    HoloNaturalRow directData (212 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 212 6 946 (sortPair 15 61) (-1)
  · change directData.holoMaps[212]!.pairNumbers[6]! = 946
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 946 (sortPair 15 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 61) 0 12 4 1 212
      masks015 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[6]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index007 :
    HoloNaturalRow directData (212 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 212 7 1961 (sortPair 42 50) (-1)
  · change directData.holoMaps[212]!.pairNumbers[7]! = 1961
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 1961 (sortPair 42 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 50) 5 4 1 9 212
      masks042 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[7]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index008 :
    HoloNaturalRow directData (212 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 212 8 1912 (sortPair 40 52) (-1)
  · change directData.holoMaps[212]!.pairNumbers[8]! = 1912
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 1912 (sortPair 40 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 52) 1 8 5 5 212
      masks040 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[8]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_rows_code212 :
    ∀ i : Fin ((holoCoordinates directData).gram 212).dimension,
      HoloRowSound directData (212 : Fin 256) i := by
  apply holo_rows_of_natural directData 212 9 holo_dimension_code212
  intro j
  fin_cases j
  · exact holo_row_code212_index000
  · exact holo_row_code212_index001
  · exact holo_row_code212_index002
  · exact holo_row_code212_index003
  · exact holo_row_code212_index004
  · exact holo_row_code212_index005
  · exact holo_row_code212_index006
  · exact holo_row_code212_index007
  · exact holo_row_code212_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code212_index000 :
    MixedNaturalRow directData (212 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 212 0 263 (3,62) 1
  · change directData.mixedMaps[212]!.pairNumbers[0]! = 263
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,62) 0 8 4 5 212
      masks003 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[0]! = 1
    rw [mixed_signs_code212]
    decide
  · exact Or.inl rfl

theorem mixed_row_code212_index001 :
    MixedNaturalRow directData (212 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 212 1 596 (8,60) 1
  · change directData.mixedMaps[212]!.pairNumbers[1]! = 596
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,60) 4 4 0 9 212
      masks008 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[1]! = 1
    rw [mixed_signs_code212]
    decide
  · exact Or.inl rfl

theorem mixed_row_code212_index002 :
    MixedNaturalRow directData (212 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 212 2 794 (11,57) 1
  · change directData.mixedMaps[212]!.pairNumbers[2]! = 794
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,57) 4 12 0 1 212
      masks011 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[2]! = 1
    rw [mixed_signs_code212]
    decide
  · exact Or.inl rfl

theorem mixed_row_code212_index003 :
    MixedNaturalRow directData (212 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 212 3 728 (10,58) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[3]! = 728
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,58) 12 12 8 1 212
      masks010 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[3]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index004 :
    MixedNaturalRow directData (212 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 212 4 662 (9,59) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[4]! = 662
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,59) 12 4 8 9 212
      masks009 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[4]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index005 :
    MixedNaturalRow directData (212 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 212 5 532 (7,63) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[5]! = 532
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,63) 4 8 0 5 212
      masks007 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[5]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index006 :
    MixedNaturalRow directData (212 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 212 6 1066 (15,61) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[6]! = 1066
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,61) 0 12 4 1 212
      masks015 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[6]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index007 :
    MixedNaturalRow directData (212 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 212 7 3830 (57,11) 1
  · change directData.mixedMaps[212]!.pairNumbers[7]! = 3830
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,11) 0 1 4 12 212
      masks057 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[7]! = 1
    rw [mixed_signs_code212]
    decide
  · exact Or.inl rfl

theorem mixed_row_code212_index008 :
    MixedNaturalRow directData (212 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 212 8 4028 (60,8) 1
  · change directData.mixedMaps[212]!.pairNumbers[8]! = 4028
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,8) 0 9 4 4 212
      masks060 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[8]! = 1
    rw [mixed_signs_code212]
    decide
  · exact Or.inl rfl

theorem mixed_row_code212_index009 :
    MixedNaturalRow directData (212 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 212 9 3962 (59,9) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[9]! = 3962
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,9) 8 9 12 4 212
      masks059 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[9]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index010 :
    MixedNaturalRow directData (212 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 212 10 3896 (58,10) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[10]! = 3896
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,10) 8 1 12 12 212
      masks058 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[10]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index011 :
    MixedNaturalRow directData (212 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 212 11 4157 (62,3) 1
  · change directData.mixedMaps[212]!.pairNumbers[11]! = 4157
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,3) 4 5 0 8 212
      masks062 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[11]! = 1
    rw [mixed_signs_code212]
    decide
  · exact Or.inl rfl

theorem mixed_row_code212_index012 :
    MixedNaturalRow directData (212 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 212 12 4102 (61,15) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[12]! = 4102
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,15) 4 1 0 12 212
      masks061 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[12]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index013 :
    MixedNaturalRow directData (212 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 212 13 4228 (63,7) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[13]! = 4228
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,7) 0 5 4 8 212
      masks063 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[13]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index014 :
    MixedNaturalRow directData (212 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 212 14 3392 (50,42) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[14]! = 3392
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,42) 1 9 5 4 212
      masks050 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[14]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index015 :
    MixedNaturalRow directData (212 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 212 15 3524 (52,40) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[15]! = 3524
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,40) 5 5 1 8 212
      masks052 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[15]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index016 :
    MixedNaturalRow directData (212 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 212 16 2732 (40,52) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[16]! = 2732
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,52) 1 8 5 5 212
      masks040 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[16]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_row_code212_index017 :
    MixedNaturalRow directData (212 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 212 17 2864 (42,50) (-1)
  · change directData.mixedMaps[212]!.pairNumbers[17]! = 2864
    rw [mixed_numbers_code212]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,50) 5 4 1 9 212
      masks042 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[212]!.signs[17]! = (-1)
    rw [mixed_signs_code212]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code212 :
    ∀ i : Fin ((mixedCoordinates directData).gram 212).dimension,
      MixedRowSound directData (212 : Fin 256) i := by
  apply mixed_rows_of_natural directData 212 18 mixed_dimension_code212
  intro j
  fin_cases j
  · exact mixed_row_code212_index000
  · exact mixed_row_code212_index001
  · exact mixed_row_code212_index002
  · exact mixed_row_code212_index003
  · exact mixed_row_code212_index004
  · exact mixed_row_code212_index005
  · exact mixed_row_code212_index006
  · exact mixed_row_code212_index007
  · exact mixed_row_code212_index008
  · exact mixed_row_code212_index009
  · exact mixed_row_code212_index010
  · exact mixed_row_code212_index011
  · exact mixed_row_code212_index012
  · exact mixed_row_code212_index013
  · exact mixed_row_code212_index014
  · exact mixed_row_code212_index015
  · exact mixed_row_code212_index016
  · exact mixed_row_code212_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
