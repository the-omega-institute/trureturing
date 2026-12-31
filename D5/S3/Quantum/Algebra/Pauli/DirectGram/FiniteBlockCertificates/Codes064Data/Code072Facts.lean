/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code072Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code072 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code072Facts.holo_dimension_code072
   digest: Exact holo_dimension_code072 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers072 : Array Nat := #[13, 78, 1008, 1337, 1617, 1848, 2093, 2238, 146, 209, 328, 267, 451, 392]
def holoSigns072 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code072 :
    (directData.holoMaps[72]!.representative,
      directData.holoMaps[72]!.pairNumbers,
      directData.holoMaps[72]!.signs) =
        (2,holoNumbers072,holoSigns072) := by
  exact projection_of_list_query directData.holoMaps 72
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers072,holoSigns072) (by decide +kernel)

theorem holo_representative_code072 : directData.holoMaps[72]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers072 holoSigns072 holo_map_data_code072

theorem holo_numbers_code072 : directData.holoMaps[72]!.pairNumbers = holoNumbers072 :=
  map_numbers_of_tuple _ 2 holoNumbers072 holoSigns072 holo_map_data_code072

theorem holo_signs_code072 : directData.holoMaps[72]!.signs = holoSigns072 :=
  map_signs_of_tuple _ 2 holoNumbers072 holoSigns072 holo_map_data_code072

theorem holo_dimension_code072 :
    ((holoCoordinates directData).gram 72).dimension = 14 :=
  holo_dimension_of_queries directData 72 2 14
    holo_representative_code072 holo_gram_dimension002

theorem holo_shape_code072 :
    directData.holoMaps[72]!.representative < 5 ∧
      directData.holoMaps[72]!.signs.size = directData.holoMaps[72]!.pairNumbers.size ∧
      directData.holoMaps[72]!.pairNumbers.size =
        ((holoCoordinates directData).gram 72).dimension := by
  apply holo_shape_of_queries directData 72 2 14
    holo_representative_code072 (by decide)
  · rw [holo_signs_code072]
    decide
  · rw [holo_numbers_code072]
    decide
  · exact holo_gram_dimension002

def mixedNumbers072 : Array Nat := #[13, 79, 1161, 1637, 2113, 2589, 3269, 3949, 149, 215, 805, 1491, 1967, 2443, 2919, 3599, 4279, 871, 941, 1007, 541, 607, 677, 743, 277, 343, 413, 479]
def mixedSigns072 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code072 :
    (directData.mixedMaps[72]!.representative,
      directData.mixedMaps[72]!.pairNumbers,
      directData.mixedMaps[72]!.signs) =
        (2,mixedNumbers072,mixedSigns072) := by
  exact projection_of_list_query directData.mixedMaps 72
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers072,mixedSigns072) (by decide +kernel)

theorem mixed_representative_code072 : directData.mixedMaps[72]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers072 mixedSigns072 mixed_map_data_code072

theorem mixed_numbers_code072 : directData.mixedMaps[72]!.pairNumbers = mixedNumbers072 :=
  map_numbers_of_tuple _ 2 mixedNumbers072 mixedSigns072 mixed_map_data_code072

theorem mixed_signs_code072 : directData.mixedMaps[72]!.signs = mixedSigns072 :=
  map_signs_of_tuple _ 2 mixedNumbers072 mixedSigns072 mixed_map_data_code072

theorem mixed_dimension_code072 :
    ((mixedCoordinates directData).gram 72).dimension = 28 :=
  mixed_dimension_of_queries directData 72 2 28
    mixed_representative_code072 mixed_gram_dimension002

theorem mixed_shape_code072 :
    directData.mixedMaps[72]!.representative < 5 ∧
      directData.mixedMaps[72]!.signs.size = directData.mixedMaps[72]!.pairNumbers.size ∧
      directData.mixedMaps[72]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 72).dimension := by
  apply mixed_shape_of_queries directData 72 2 28
    mixed_representative_code072 (by decide)
  · rw [mixed_signs_code072]
    decide
  · rw [mixed_numbers_code072]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
