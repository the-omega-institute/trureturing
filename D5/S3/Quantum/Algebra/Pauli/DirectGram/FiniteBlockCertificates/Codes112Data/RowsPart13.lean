/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart13.holo_row_code125_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code125_index000 :
    HoloNaturalRow directData (125 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 125 0 614 (sortPair 9 56) 1
  · change directData.holoMaps[125]!.pairNumbers[0]! = 614
    rw [holo_numbers_code125]
    decide
  · exact row_decode_of_list_query directData 614 (sortPair 9 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 56) 12 4 1 3 125
      masks009 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[125]!.signs[0]! = 1
    rw [holo_signs_code125]
    decide
  · exact Or.inl rfl

theorem holo_row_code125_index001 :
    HoloNaturalRow directData (125 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 125 1 1633 (sortPair 31 52) 1
  · change directData.holoMaps[125]!.pairNumbers[1]! = 1633
    rw [holo_numbers_code125]
    decide
  · exact row_decode_of_list_query directData 1633 (sortPair 31 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 52) 8 2 5 5 125
      masks031 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[125]!.signs[1]! = 1
    rw [holo_signs_code125]
    decide
  · exact Or.inl rfl

theorem holo_row_code125_index002 :
    HoloNaturalRow directData (125 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 125 2 1763 (sortPair 35 48) 1
  · change directData.holoMaps[125]!.pairNumbers[2]! = 1763
    rw [holo_numbers_code125]
    decide
  · exact row_decode_of_list_query directData 1763 (sortPair 35 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 48) 4 6 9 1 125
      masks035 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[125]!.signs[2]! = 1
    rw [holo_signs_code125]
    decide
  · exact Or.inl rfl

theorem holo_rows_code125 :
    ∀ i : Fin ((holoCoordinates directData).gram 125).dimension,
      HoloRowSound directData (125 : Fin 256) i := by
  apply holo_rows_of_natural directData 125 3 holo_dimension_code125
  intro j
  fin_cases j
  · exact holo_row_code125_index000
  · exact holo_row_code125_index001
  · exact holo_row_code125_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code125_index000 :
    MixedNaturalRow directData (125 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 125 0 659 (9,56) 1
  · change directData.mixedMaps[125]!.pairNumbers[0]! = 659
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,56) 12 4 1 3 125
      masks009 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[0]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index001 :
    MixedNaturalRow directData (125 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 125 1 2129 (31,52) 1
  · change directData.mixedMaps[125]!.pairNumbers[1]! = 2129
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,52) 8 2 5 5 125
      masks031 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[1]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index002 :
    MixedNaturalRow directData (125 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 125 2 2393 (35,48) 1
  · change directData.mixedMaps[125]!.pairNumbers[2]! = 2393
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,48) 4 6 9 1 125
      masks035 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[2]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index003 :
    MixedNaturalRow directData (125 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 125 3 3251 (48,35) 1
  · change directData.mixedMaps[125]!.pairNumbers[3]! = 3251
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,35) 9 1 4 6 125
      masks048 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[3]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index004 :
    MixedNaturalRow directData (125 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 125 4 3515 (52,31) 1
  · change directData.mixedMaps[125]!.pairNumbers[4]! = 3515
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,31) 5 5 8 2 125
      masks052 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[4]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_row_code125_index005 :
    MixedNaturalRow directData (125 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 125 5 3761 (56,9) 1
  · change directData.mixedMaps[125]!.pairNumbers[5]! = 3761
    rw [mixed_numbers_code125]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,9) 1 3 12 4 125
      masks056 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[125]!.signs[5]! = 1
    rw [mixed_signs_code125]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code125 :
    ∀ i : Fin ((mixedCoordinates directData).gram 125).dimension,
      MixedRowSound directData (125 : Fin 256) i := by
  apply mixed_rows_of_natural directData 125 6 mixed_dimension_code125
  intro j
  fin_cases j
  · exact mixed_row_code125_index000
  · exact mixed_row_code125_index001
  · exact mixed_row_code125_index002
  · exact mixed_row_code125_index003
  · exact mixed_row_code125_index004
  · exact mixed_row_code125_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
