/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code098Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code098 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code098Facts.holo_dimension_code098
   digest: Exact holo_dimension_code098 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers098 : Array Nat := #[29, 749, 804, 858, 911, 1980, 2175, 2270, 527, 286, 972, 1251, 1210, 1165]
def holoSigns098 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code098 :
    (directData.holoMaps[98]!.representative,
      directData.holoMaps[98]!.pairNumbers,
      directData.holoMaps[98]!.signs) =
        (2,holoNumbers098,holoSigns098) := by
  exact projection_of_list_query directData.holoMaps 98
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers098,holoSigns098) (by decide +kernel)

theorem holo_representative_code098 : directData.holoMaps[98]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers098 holoSigns098 holo_map_data_code098

theorem holo_numbers_code098 : directData.holoMaps[98]!.pairNumbers = holoNumbers098 :=
  map_numbers_of_tuple _ 2 holoNumbers098 holoSigns098 holo_map_data_code098

theorem holo_signs_code098 : directData.holoMaps[98]!.signs = holoSigns098 :=
  map_signs_of_tuple _ 2 holoNumbers098 holoSigns098 holo_map_data_code098

theorem holo_dimension_code098 :
    ((holoCoordinates directData).gram 98).dimension = 14 :=
  holo_dimension_of_queries directData 98 2 14
    holo_representative_code098 holo_gram_dimension002

theorem holo_shape_code098 :
    directData.holoMaps[98]!.representative < 5 ∧
      directData.holoMaps[98]!.signs.size = directData.holoMaps[98]!.pairNumbers.size ∧
      directData.holoMaps[98]!.pairNumbers.size =
        ((holoCoordinates directData).gram 98).dimension := by
  apply holo_shape_of_queries directData 98 2 14
    holo_representative_code098 (by decide)
  · rw [holo_signs_code098]
    decide
  · rw [holo_numbers_code098]
    decide
  · exact holo_gram_dimension002

def mixedNumbers098 : Array Nat := #[29, 827, 895, 963, 1031, 2926, 3606, 4286, 563, 296, 1553, 1621, 1689, 1757, 3058, 3738, 4418, 1943, 1880, 1817, 1108, 1504, 1441, 1375, 2032, 2428, 2365, 2299]
def mixedSigns098 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code098 :
    (directData.mixedMaps[98]!.representative,
      directData.mixedMaps[98]!.pairNumbers,
      directData.mixedMaps[98]!.signs) =
        (2,mixedNumbers098,mixedSigns098) := by
  exact projection_of_list_query directData.mixedMaps 98
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers098,mixedSigns098) (by decide +kernel)

theorem mixed_representative_code098 : directData.mixedMaps[98]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers098 mixedSigns098 mixed_map_data_code098

theorem mixed_numbers_code098 : directData.mixedMaps[98]!.pairNumbers = mixedNumbers098 :=
  map_numbers_of_tuple _ 2 mixedNumbers098 mixedSigns098 mixed_map_data_code098

theorem mixed_signs_code098 : directData.mixedMaps[98]!.signs = mixedSigns098 :=
  map_signs_of_tuple _ 2 mixedNumbers098 mixedSigns098 mixed_map_data_code098

theorem mixed_dimension_code098 :
    ((mixedCoordinates directData).gram 98).dimension = 28 :=
  mixed_dimension_of_queries directData 98 2 28
    mixed_representative_code098 mixed_gram_dimension002

theorem mixed_shape_code098 :
    directData.mixedMaps[98]!.representative < 5 ∧
      directData.mixedMaps[98]!.signs.size = directData.mixedMaps[98]!.pairNumbers.size ∧
      directData.mixedMaps[98]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 98).dimension := by
  apply mixed_shape_of_queries directData 98 2 28
    mixed_representative_code098 (by decide)
  · rw [mixed_signs_code098]
    decide
  · rw [mixed_numbers_code098]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
