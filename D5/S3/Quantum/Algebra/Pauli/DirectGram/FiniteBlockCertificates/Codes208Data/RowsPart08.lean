/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart08.holo_row_code216_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code216_index000 :
    HoloNaturalRow directData (216 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 216 0 194 (sortPair 2 63) 1
  · change directData.holoMaps[216]!.pairNumbers[0]! = 194
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 194 (sortPair 2 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 63) 8 8 0 5 216
      masks002 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[0]! = 1
    rw [holo_signs_code216]
    decide
  · exact Or.inl rfl

theorem holo_row_code216_index001 :
    HoloNaturalRow directData (216 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 216 1 785 (sortPair 12 59) 1
  · change directData.holoMaps[216]!.pairNumbers[1]! = 785
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 785 (sortPair 12 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 59) 0 4 8 9 216
      masks012 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[1]! = 1
    rw [holo_signs_code216]
    decide
  · exact Or.inl rfl

theorem holo_row_code216_index002 :
    HoloNaturalRow directData (216 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 216 2 890 (sortPair 14 57) 1
  · change directData.holoMaps[216]!.pairNumbers[2]! = 890
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 890 (sortPair 14 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 57) 8 12 0 1 216
      masks014 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[2]! = 1
    rw [holo_signs_code216]
    decide
  · exact Or.inl rfl

theorem holo_row_code216_index003 :
    HoloNaturalRow directData (216 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 216 3 840 (sortPair 13 60) (-1)
  · change directData.holoMaps[216]!.pairNumbers[3]! = 840
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 840 (sortPair 13 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 60) 8 4 0 9 216
      masks013 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[3]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index004 :
    HoloNaturalRow directData (216 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 216 4 943 (sortPair 15 58) (-1)
  · change directData.holoMaps[216]!.pairNumbers[4]! = 943
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 943 (sortPair 15 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 58) 0 12 8 1 216
      masks015 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[4]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index005 :
    HoloNaturalRow directData (216 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 216 5 676 (sortPair 10 61) (-1)
  · change directData.holoMaps[216]!.pairNumbers[5]! = 676
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 676 (sortPair 10 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 61) 12 12 4 1 216
      masks010 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[5]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index006 :
    HoloNaturalRow directData (216 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 216 6 443 (sortPair 6 62) (-1)
  · change directData.holoMaps[216]!.pairNumbers[6]! = 443
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 443 (sortPair 6 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 62) 12 8 4 5 216
      masks006 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[6]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index007 :
    HoloNaturalRow directData (216 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 216 7 1984 (sortPair 43 49) (-1)
  · change directData.holoMaps[216]!.pairNumbers[7]! = 1984
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 1984 (sortPair 43 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 49) 1 4 9 9 216
      masks043 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[7]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_row_code216_index008 :
    HoloNaturalRow directData (216 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 216 8 1886 (sortPair 39 53) (-1)
  · change directData.holoMaps[216]!.pairNumbers[8]! = 1886
    rw [holo_numbers_code216]
    decide
  · exact row_decode_of_list_query directData 1886 (sortPair 39 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 53) 9 8 1 5 216
      masks039 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[216]!.signs[8]! = (-1)
    rw [holo_signs_code216]
    decide
  · exact Or.inr rfl

theorem holo_rows_code216 :
    ∀ i : Fin ((holoCoordinates directData).gram 216).dimension,
      HoloRowSound directData (216 : Fin 256) i := by
  apply holo_rows_of_natural directData 216 9 holo_dimension_code216
  intro j
  fin_cases j
  · exact holo_row_code216_index000
  · exact holo_row_code216_index001
  · exact holo_row_code216_index002
  · exact holo_row_code216_index003
  · exact holo_row_code216_index004
  · exact holo_row_code216_index005
  · exact holo_row_code216_index006
  · exact holo_row_code216_index007
  · exact holo_row_code216_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code216_index000 :
    MixedNaturalRow directData (216 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 216 0 197 (2,63) 1
  · change directData.mixedMaps[216]!.pairNumbers[0]! = 197
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,63) 8 8 0 5 216
      masks002 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[0]! = 1
    rw [mixed_signs_code216]
    decide
  · exact Or.inl rfl

theorem mixed_row_code216_index001 :
    MixedNaturalRow directData (216 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 216 1 863 (12,59) 1
  · change directData.mixedMaps[216]!.pairNumbers[1]! = 863
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,59) 0 4 8 9 216
      masks012 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[1]! = 1
    rw [mixed_signs_code216]
    decide
  · exact Or.inl rfl

theorem mixed_row_code216_index002 :
    MixedNaturalRow directData (216 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 216 2 995 (14,57) 1
  · change directData.mixedMaps[216]!.pairNumbers[2]! = 995
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,57) 8 12 0 1 216
      masks014 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[2]! = 1
    rw [mixed_signs_code216]
    decide
  · exact Or.inl rfl

theorem mixed_row_code216_index003 :
    MixedNaturalRow directData (216 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 216 3 931 (13,60) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[3]! = 931
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,60) 8 4 0 9 216
      masks013 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[3]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index004 :
    MixedNaturalRow directData (216 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 216 4 1063 (15,58) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[4]! = 1063
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,58) 0 12 8 1 216
      masks015 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[4]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index005 :
    MixedNaturalRow directData (216 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 216 5 731 (10,61) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[5]! = 731
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,61) 12 12 4 1 216
      masks010 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[5]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index006 :
    MixedNaturalRow directData (216 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 216 6 464 (6,62) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[6]! = 464
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,62) 12 8 4 5 216
      masks006 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[6]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index007 :
    MixedNaturalRow directData (216 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 216 7 3833 (57,14) 1
  · change directData.mixedMaps[216]!.pairNumbers[7]! = 3833
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,14) 0 1 8 12 216
      masks057 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[7]! = 1
    rw [mixed_signs_code216]
    decide
  · exact Or.inl rfl

theorem mixed_row_code216_index008 :
    MixedNaturalRow directData (216 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 216 8 3965 (59,12) 1
  · change directData.mixedMaps[216]!.pairNumbers[8]! = 3965
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,12) 8 9 0 4 216
      masks059 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[8]! = 1
    rw [mixed_signs_code216]
    decide
  · exact Or.inl rfl

theorem mixed_row_code216_index009 :
    MixedNaturalRow directData (216 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 216 9 3901 (58,15) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[9]! = 3901
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,15) 8 1 0 12 216
      masks058 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[9]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index010 :
    MixedNaturalRow directData (216 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 216 10 4033 (60,13) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[10]! = 4033
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,13) 0 9 8 4 216
      masks060 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[10]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index011 :
    MixedNaturalRow directData (216 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 216 11 4223 (63,2) 1
  · change directData.mixedMaps[216]!.pairNumbers[11]! = 4223
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,2) 0 5 8 8 216
      masks063 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[11]! = 1
    rw [mixed_signs_code216]
    decide
  · exact Or.inl rfl

theorem mixed_row_code216_index012 :
    MixedNaturalRow directData (216 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 216 12 4160 (62,6) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[12]! = 4160
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,6) 4 5 12 8 216
      masks062 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[12]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index013 :
    MixedNaturalRow directData (216 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 216 13 4097 (61,10) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[13]! = 4097
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,10) 4 1 12 12 216
      masks061 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[13]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index014 :
    MixedNaturalRow directData (216 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 216 14 3326 (49,43) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[14]! = 3326
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,43) 9 9 1 4 216
      masks049 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[14]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index015 :
    MixedNaturalRow directData (216 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 216 15 3590 (53,39) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[15]! = 3590
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,39) 1 5 9 8 216
      masks053 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[15]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index016 :
    MixedNaturalRow directData (216 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 216 16 2666 (39,53) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[16]! = 2666
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,53) 9 8 1 5 216
      masks039 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[16]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_row_code216_index017 :
    MixedNaturalRow directData (216 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 216 17 2930 (43,49) (-1)
  · change directData.mixedMaps[216]!.pairNumbers[17]! = 2930
    rw [mixed_numbers_code216]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,49) 1 4 9 9 216
      masks043 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[216]!.signs[17]! = (-1)
    rw [mixed_signs_code216]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code216 :
    ∀ i : Fin ((mixedCoordinates directData).gram 216).dimension,
      MixedRowSound directData (216 : Fin 256) i := by
  apply mixed_rows_of_natural directData 216 18 mixed_dimension_code216
  intro j
  fin_cases j
  · exact mixed_row_code216_index000
  · exact mixed_row_code216_index001
  · exact mixed_row_code216_index002
  · exact mixed_row_code216_index003
  · exact mixed_row_code216_index004
  · exact mixed_row_code216_index005
  · exact mixed_row_code216_index006
  · exact mixed_row_code216_index007
  · exact mixed_row_code216_index008
  · exact mixed_row_code216_index009
  · exact mixed_row_code216_index010
  · exact mixed_row_code216_index011
  · exact mixed_row_code216_index012
  · exact mixed_row_code216_index013
  · exact mixed_row_code216_index014
  · exact mixed_row_code216_index015
  · exact mixed_row_code216_index016
  · exact mixed_row_code216_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
