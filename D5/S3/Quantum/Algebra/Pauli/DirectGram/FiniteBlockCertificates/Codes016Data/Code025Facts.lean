/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code025Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code025 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code025Facts.holo_dimension_code025
   digest: Exact holo_dimension_code025 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers025 : Array Nat := #[48, 113, 371, 610, 833, 1040, 1363, 1637, 181, 244, 1834, 1862, 1893, 1919]
def holoSigns025 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code025 :
    (directData.holoMaps[25]!.representative,
      directData.holoMaps[25]!.pairNumbers,
      directData.holoMaps[25]!.signs) =
        (2,holoNumbers025,holoSigns025) := by
  exact projection_of_list_query directData.holoMaps 25
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers025,holoSigns025) (by decide +kernel)

theorem holo_representative_code025 : directData.holoMaps[25]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers025 holoSigns025 holo_map_data_code025

theorem holo_numbers_code025 : directData.holoMaps[25]!.pairNumbers = holoNumbers025 :=
  map_numbers_of_tuple _ 2 holoNumbers025 holoSigns025 holo_map_data_code025

theorem holo_signs_code025 : directData.holoMaps[25]!.signs = holoSigns025 :=
  map_signs_of_tuple _ 2 holoNumbers025 holoSigns025 holo_map_data_code025

theorem holo_dimension_code025 :
    ((holoCoordinates directData).gram 25).dimension = 14 :=
  holo_dimension_of_queries directData 25 2 14
    holo_representative_code025 holo_gram_dimension002

theorem holo_shape_code025 :
    directData.holoMaps[25]!.representative < 5 ∧
      directData.holoMaps[25]!.signs.size = directData.holoMaps[25]!.pairNumbers.size ∧
      directData.holoMaps[25]!.pairNumbers.size =
        ((holoCoordinates directData).gram 25).dimension := by
  apply holo_shape_of_queries directData 25 2 14
    holo_representative_code025 (by decide)
  · rw [holo_signs_code025]
    decide
  · rw [holo_numbers_code025]
    decide
  · exact holo_gram_dimension002

def mixedNumbers025 : Array Nat := #[48, 114, 386, 655, 924, 1193, 1663, 2133, 184, 250, 3150, 3422, 3493, 3564, 3635, 3709, 3783, 3216, 3286, 3352, 2537, 2603, 2673, 2739, 3857, 3923, 3993, 4059]
def mixedSigns025 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code025 :
    (directData.mixedMaps[25]!.representative,
      directData.mixedMaps[25]!.pairNumbers,
      directData.mixedMaps[25]!.signs) =
        (2,mixedNumbers025,mixedSigns025) := by
  exact projection_of_list_query directData.mixedMaps 25
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers025,mixedSigns025) (by decide +kernel)

theorem mixed_representative_code025 : directData.mixedMaps[25]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers025 mixedSigns025 mixed_map_data_code025

theorem mixed_numbers_code025 : directData.mixedMaps[25]!.pairNumbers = mixedNumbers025 :=
  map_numbers_of_tuple _ 2 mixedNumbers025 mixedSigns025 mixed_map_data_code025

theorem mixed_signs_code025 : directData.mixedMaps[25]!.signs = mixedSigns025 :=
  map_signs_of_tuple _ 2 mixedNumbers025 mixedSigns025 mixed_map_data_code025

theorem mixed_dimension_code025 :
    ((mixedCoordinates directData).gram 25).dimension = 28 :=
  mixed_dimension_of_queries directData 25 2 28
    mixed_representative_code025 mixed_gram_dimension002

theorem mixed_shape_code025 :
    directData.mixedMaps[25]!.representative < 5 ∧
      directData.mixedMaps[25]!.signs.size = directData.mixedMaps[25]!.pairNumbers.size ∧
      directData.mixedMaps[25]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 25).dimension := by
  apply mixed_shape_of_queries directData 25 2 28
    mixed_representative_code025 (by decide)
  · rw [mixed_signs_code025]
    decide
  · rw [mixed_numbers_code025]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
