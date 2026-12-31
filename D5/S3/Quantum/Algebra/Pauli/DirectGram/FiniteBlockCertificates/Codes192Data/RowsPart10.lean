/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart10.holo_row_code202_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code202_index000 :
    HoloNaturalRow directData (202 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 202 0 153 (sortPair 2 22) 1
  · change directData.holoMaps[202]!.pairNumbers[0]! = 153
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 153 (sortPair 2 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 22) 8 8 2 4 202
      masks002 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[0]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_row_code202_index001 :
    HoloNaturalRow directData (202 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 202 1 744 (sortPair 12 18) 1
  · change directData.holoMaps[202]!.pairNumbers[1]! = 744
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 744 (sortPair 12 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 18) 0 4 10 8 202
      masks012 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[1]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_row_code202_index002 :
    HoloNaturalRow directData (202 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 202 2 849 (sortPair 14 16) 1
  · change directData.holoMaps[202]!.pairNumbers[2]! = 849
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 849 (sortPair 14 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 16) 8 12 2 0 202
      masks014 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[2]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_row_code202_index003 :
    HoloNaturalRow directData (202 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 202 3 799 (sortPair 13 19) (-1)
  · change directData.holoMaps[202]!.pairNumbers[3]! = 799
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 799 (sortPair 13 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 19) 8 4 2 8 202
      masks013 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[3]! = (-1)
    rw [holo_signs_code202]
    decide
  · exact Or.inr rfl

theorem holo_row_code202_index004 :
    HoloNaturalRow directData (202 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 202 4 902 (sortPair 15 17) (-1)
  · change directData.holoMaps[202]!.pairNumbers[4]! = 902
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 902 (sortPair 15 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 17) 0 12 10 0 202
      masks015 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[4]! = (-1)
    rw [holo_signs_code202]
    decide
  · exact Or.inr rfl

theorem holo_row_code202_index005 :
    HoloNaturalRow directData (202 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 202 5 635 (sortPair 10 20) (-1)
  · change directData.holoMaps[202]!.pairNumbers[5]! = 635
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 635 (sortPair 10 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 20) 12 12 6 0 202
      masks010 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[5]! = (-1)
    rw [holo_signs_code202]
    decide
  · exact Or.inr rfl

theorem holo_row_code202_index006 :
    HoloNaturalRow directData (202 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 202 6 402 (sortPair 6 21) (-1)
  · change directData.holoMaps[202]!.pairNumbers[6]! = 402
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 402 (sortPair 6 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 21) 12 8 6 4 202
      masks006 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[6]! = (-1)
    rw [holo_signs_code202]
    decide
  · exact Or.inr rfl

theorem holo_row_code202_index007 :
    HoloNaturalRow directData (202 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 202 7 1386 (sortPair 25 36) 1
  · change directData.holoMaps[202]!.pairNumbers[7]! = 1386
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 1386 (sortPair 25 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 36) 10 10 0 6 202
      masks025 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[7]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_row_code202_index008 :
    HoloNaturalRow directData (202 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 202 8 1540 (sortPair 29 32) 1
  · change directData.holoMaps[202]!.pairNumbers[8]! = 1540
    rw [holo_numbers_code202]
    decide
  · exact row_decode_of_list_query directData 1540 (sortPair 29 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 32) 2 6 8 10 202
      masks029 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[202]!.signs[8]! = 1
    rw [holo_signs_code202]
    decide
  · exact Or.inl rfl

theorem holo_rows_code202 :
    ∀ i : Fin ((holoCoordinates directData).gram 202).dimension,
      HoloRowSound directData (202 : Fin 256) i := by
  apply holo_rows_of_natural directData 202 9 holo_dimension_code202
  intro j
  fin_cases j
  · exact holo_row_code202_index000
  · exact holo_row_code202_index001
  · exact holo_row_code202_index002
  · exact holo_row_code202_index003
  · exact holo_row_code202_index004
  · exact holo_row_code202_index005
  · exact holo_row_code202_index006
  · exact holo_row_code202_index007
  · exact holo_row_code202_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code202_index000 :
    MixedNaturalRow directData (202 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 202 0 156 (2,22) 1
  · change directData.mixedMaps[202]!.pairNumbers[0]! = 156
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,22) 8 8 2 4 202
      masks002 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[0]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_row_code202_index001 :
    MixedNaturalRow directData (202 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 202 1 822 (12,18) 1
  · change directData.mixedMaps[202]!.pairNumbers[1]! = 822
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,18) 0 4 10 8 202
      masks012 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[1]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_row_code202_index002 :
    MixedNaturalRow directData (202 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 202 2 954 (14,16) 1
  · change directData.mixedMaps[202]!.pairNumbers[2]! = 954
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,16) 8 12 2 0 202
      masks014 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[2]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_row_code202_index003 :
    MixedNaturalRow directData (202 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 202 3 890 (13,19) (-1)
  · change directData.mixedMaps[202]!.pairNumbers[3]! = 890
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,19) 8 4 2 8 202
      masks013 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[3]! = (-1)
    rw [mixed_signs_code202]
    decide
  · exact Or.inr rfl

theorem mixed_row_code202_index004 :
    MixedNaturalRow directData (202 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 202 4 1022 (15,17) (-1)
  · change directData.mixedMaps[202]!.pairNumbers[4]! = 1022
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,17) 0 12 10 0 202
      masks015 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[4]! = (-1)
    rw [mixed_signs_code202]
    decide
  · exact Or.inr rfl

theorem mixed_row_code202_index005 :
    MixedNaturalRow directData (202 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 202 5 690 (10,20) (-1)
  · change directData.mixedMaps[202]!.pairNumbers[5]! = 690
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,20) 12 12 6 0 202
      masks010 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[5]! = (-1)
    rw [mixed_signs_code202]
    decide
  · exact Or.inr rfl

theorem mixed_row_code202_index006 :
    MixedNaturalRow directData (202 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 202 6 423 (6,21) (-1)
  · change directData.mixedMaps[202]!.pairNumbers[6]! = 423
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,21) 12 8 6 4 202
      masks006 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[6]! = (-1)
    rw [mixed_signs_code202]
    decide
  · exact Or.inr rfl

theorem mixed_row_code202_index007 :
    MixedNaturalRow directData (202 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 202 7 1086 (16,14) 1
  · change directData.mixedMaps[202]!.pairNumbers[7]! = 1086
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,14) 2 0 8 12 202
      masks016 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[7]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_row_code202_index008 :
    MixedNaturalRow directData (202 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 202 8 1218 (18,12) 1
  · change directData.mixedMaps[202]!.pairNumbers[8]! = 1218
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,12) 10 8 0 4 202
      masks018 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[8]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_row_code202_index009 :
    MixedNaturalRow directData (202 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 202 9 1154 (17,15) (-1)
  · change directData.mixedMaps[202]!.pairNumbers[9]! = 1154
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,15) 10 0 0 12 202
      masks017 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[9]! = (-1)
    rw [mixed_signs_code202]
    decide
  · exact Or.inr rfl

theorem mixed_row_code202_index010 :
    MixedNaturalRow directData (202 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 202 10 1286 (19,13) (-1)
  · change directData.mixedMaps[202]!.pairNumbers[10]! = 1286
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,13) 2 8 8 4 202
      masks019 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[10]! = (-1)
    rw [mixed_signs_code202]
    decide
  · exact Or.inr rfl

theorem mixed_row_code202_index011 :
    MixedNaturalRow directData (202 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 202 11 1476 (22,2) 1
  · change directData.mixedMaps[202]!.pairNumbers[11]! = 1476
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,2) 2 4 8 8 202
      masks022 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[11]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_row_code202_index012 :
    MixedNaturalRow directData (202 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 202 12 1413 (21,6) (-1)
  · change directData.mixedMaps[202]!.pairNumbers[12]! = 1413
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,6) 6 4 12 8 202
      masks021 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[12]! = (-1)
    rw [mixed_signs_code202]
    decide
  · exact Or.inr rfl

theorem mixed_row_code202_index013 :
    MixedNaturalRow directData (202 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 202 13 1350 (20,10) (-1)
  · change directData.mixedMaps[202]!.pairNumbers[13]! = 1350
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,10) 6 0 12 12 202
      masks020 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[13]! = (-1)
    rw [mixed_signs_code202]
    decide
  · exact Or.inr rfl

theorem mixed_row_code202_index014 :
    MixedNaturalRow directData (202 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 202 14 1711 (25,36) 1
  · change directData.mixedMaps[202]!.pairNumbers[14]! = 1711
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,36) 10 10 0 6 202
      masks025 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[14]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_row_code202_index015 :
    MixedNaturalRow directData (202 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 202 15 1975 (29,32) 1
  · change directData.mixedMaps[202]!.pairNumbers[15]! = 1975
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,32) 2 6 8 10 202
      masks029 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[15]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_row_code202_index016 :
    MixedNaturalRow directData (202 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 202 16 2173 (32,29) 1
  · change directData.mixedMaps[202]!.pairNumbers[16]! = 2173
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,29) 8 10 2 6 202
      masks032 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[16]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_row_code202_index017 :
    MixedNaturalRow directData (202 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 202 17 2437 (36,25) 1
  · change directData.mixedMaps[202]!.pairNumbers[17]! = 2437
    rw [mixed_numbers_code202]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,25) 0 6 10 10 202
      masks036 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[202]!.signs[17]! = 1
    rw [mixed_signs_code202]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code202 :
    ∀ i : Fin ((mixedCoordinates directData).gram 202).dimension,
      MixedRowSound directData (202 : Fin 256) i := by
  apply mixed_rows_of_natural directData 202 18 mixed_dimension_code202
  intro j
  fin_cases j
  · exact mixed_row_code202_index000
  · exact mixed_row_code202_index001
  · exact mixed_row_code202_index002
  · exact mixed_row_code202_index003
  · exact mixed_row_code202_index004
  · exact mixed_row_code202_index005
  · exact mixed_row_code202_index006
  · exact mixed_row_code202_index007
  · exact mixed_row_code202_index008
  · exact mixed_row_code202_index009
  · exact mixed_row_code202_index010
  · exact mixed_row_code202_index011
  · exact mixed_row_code202_index012
  · exact mixed_row_code202_index013
  · exact mixed_row_code202_index014
  · exact mixed_row_code202_index015
  · exact mixed_row_code202_index016
  · exact mixed_row_code202_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
