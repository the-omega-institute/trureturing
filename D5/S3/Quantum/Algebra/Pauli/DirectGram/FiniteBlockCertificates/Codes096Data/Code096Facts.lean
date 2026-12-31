/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code096Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code096 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code096Facts.holo_dimension_code096
   digest: Exact holo_dimension_code096 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers096 : Array Nat := #[36, 756, 811, 865, 918, 1981, 2176, 2271, 534, 293, 1244, 965, 1158, 1203]
def holoSigns096 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code096 :
    (directData.holoMaps[96]!.representative,
      directData.holoMaps[96]!.pairNumbers,
      directData.holoMaps[96]!.signs) =
        (2,holoNumbers096,holoSigns096) := by
  exact projection_of_list_query directData.holoMaps 96
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers096,holoSigns096) (by decide +kernel)

theorem holo_representative_code096 : directData.holoMaps[96]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers096 holoSigns096 holo_map_data_code096

theorem holo_numbers_code096 : directData.holoMaps[96]!.pairNumbers = holoNumbers096 :=
  map_numbers_of_tuple _ 2 holoNumbers096 holoSigns096 holo_map_data_code096

theorem holo_signs_code096 : directData.holoMaps[96]!.signs = holoSigns096 :=
  map_signs_of_tuple _ 2 holoNumbers096 holoSigns096 holo_map_data_code096

theorem holo_dimension_code096 :
    ((holoCoordinates directData).gram 96).dimension = 14 :=
  holo_dimension_of_queries directData 96 2 14
    holo_representative_code096 holo_gram_dimension002

theorem holo_shape_code096 :
    directData.holoMaps[96]!.representative < 5 ∧
      directData.holoMaps[96]!.signs.size = directData.holoMaps[96]!.pairNumbers.size ∧
      directData.holoMaps[96]!.pairNumbers.size =
        ((holoCoordinates directData).gram 96).dimension := by
  apply holo_shape_of_queries directData 96 2 14
    holo_representative_code096 (by decide)
  · rw [holo_signs_code096]
    decide
  · rw [holo_numbers_code096]
    decide
  · exact holo_gram_dimension002

def mixedNumbers096 : Array Nat := #[36, 834, 902, 970, 1038, 2927, 3607, 4287, 570, 303, 2022, 2090, 2158, 2226, 3125, 3805, 4485, 2412, 2349, 2286, 1563, 1959, 1896, 1830, 1101, 1497, 1434, 1368]
def mixedSigns096 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code096 :
    (directData.mixedMaps[96]!.representative,
      directData.mixedMaps[96]!.pairNumbers,
      directData.mixedMaps[96]!.signs) =
        (2,mixedNumbers096,mixedSigns096) := by
  exact projection_of_list_query directData.mixedMaps 96
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers096,mixedSigns096) (by decide +kernel)

theorem mixed_representative_code096 : directData.mixedMaps[96]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers096 mixedSigns096 mixed_map_data_code096

theorem mixed_numbers_code096 : directData.mixedMaps[96]!.pairNumbers = mixedNumbers096 :=
  map_numbers_of_tuple _ 2 mixedNumbers096 mixedSigns096 mixed_map_data_code096

theorem mixed_signs_code096 : directData.mixedMaps[96]!.signs = mixedSigns096 :=
  map_signs_of_tuple _ 2 mixedNumbers096 mixedSigns096 mixed_map_data_code096

theorem mixed_dimension_code096 :
    ((mixedCoordinates directData).gram 96).dimension = 28 :=
  mixed_dimension_of_queries directData 96 2 28
    mixed_representative_code096 mixed_gram_dimension002

theorem mixed_shape_code096 :
    directData.mixedMaps[96]!.representative < 5 ∧
      directData.mixedMaps[96]!.signs.size = directData.mixedMaps[96]!.pairNumbers.size ∧
      directData.mixedMaps[96]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 96).dimension := by
  apply mixed_shape_of_queries directData 96 2 28
    mixed_representative_code096 (by decide)
  · rw [mixed_signs_code096]
    decide
  · rw [mixed_numbers_code096]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
