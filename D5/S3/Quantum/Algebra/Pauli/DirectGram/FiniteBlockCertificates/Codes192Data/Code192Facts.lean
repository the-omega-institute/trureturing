/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code192Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code192 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code192Facts.holo_dimension_code192
   digest: Exact holo_dimension_code192 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers192 : Array Nat := #[15, 207, 1105, 1420, 1686, 1903, 2128, 2253, 144, 80, 449, 269, 330, 390]
def holoSigns192 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code192 :
    (directData.holoMaps[192]!.representative,
      directData.holoMaps[192]!.pairNumbers,
      directData.holoMaps[192]!.signs) =
        (2,holoNumbers192,holoSigns192) := by
  exact projection_of_list_query directData.holoMaps 192
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers192,holoSigns192) (by decide +kernel)

theorem holo_representative_code192 : directData.holoMaps[192]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers192 holoSigns192 holo_map_data_code192

theorem holo_numbers_code192 : directData.holoMaps[192]!.pairNumbers = holoNumbers192 :=
  map_numbers_of_tuple _ 2 holoNumbers192 holoSigns192 holo_map_data_code192

theorem holo_signs_code192 : directData.holoMaps[192]!.signs = holoSigns192 :=
  map_signs_of_tuple _ 2 holoNumbers192 holoSigns192 holo_map_data_code192

theorem holo_dimension_code192 :
    ((holoCoordinates directData).gram 192).dimension = 14 :=
  holo_dimension_of_queries directData 192 2 14
    holo_representative_code192 holo_gram_dimension002

theorem holo_shape_code192 :
    directData.holoMaps[192]!.representative < 5 ∧
      directData.holoMaps[192]!.signs.size = directData.holoMaps[192]!.pairNumbers.size ∧
      directData.holoMaps[192]!.pairNumbers.size =
        ((holoCoordinates directData).gram 192).dimension := by
  apply holo_shape_of_queries directData 192 2 14
    holo_representative_code192 (by decide)
  · rw [holo_signs_code192]
    decide
  · rw [holo_numbers_code192]
    decide
  · exact holo_gram_dimension002

def mixedNumbers192 : Array Nat := #[15, 213, 1295, 1771, 2247, 2723, 3403, 4083, 147, 81, 807, 1493, 1969, 2445, 2921, 3601, 4281, 1005, 939, 873, 543, 741, 675, 609, 279, 477, 411, 345]
def mixedSigns192 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code192 :
    (directData.mixedMaps[192]!.representative,
      directData.mixedMaps[192]!.pairNumbers,
      directData.mixedMaps[192]!.signs) =
        (2,mixedNumbers192,mixedSigns192) := by
  exact projection_of_list_query directData.mixedMaps 192
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers192,mixedSigns192) (by decide +kernel)

theorem mixed_representative_code192 : directData.mixedMaps[192]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers192 mixedSigns192 mixed_map_data_code192

theorem mixed_numbers_code192 : directData.mixedMaps[192]!.pairNumbers = mixedNumbers192 :=
  map_numbers_of_tuple _ 2 mixedNumbers192 mixedSigns192 mixed_map_data_code192

theorem mixed_signs_code192 : directData.mixedMaps[192]!.signs = mixedSigns192 :=
  map_signs_of_tuple _ 2 mixedNumbers192 mixedSigns192 mixed_map_data_code192

theorem mixed_dimension_code192 :
    ((mixedCoordinates directData).gram 192).dimension = 28 :=
  mixed_dimension_of_queries directData 192 2 28
    mixed_representative_code192 mixed_gram_dimension002

theorem mixed_shape_code192 :
    directData.mixedMaps[192]!.representative < 5 ∧
      directData.mixedMaps[192]!.signs.size = directData.mixedMaps[192]!.pairNumbers.size ∧
      directData.mixedMaps[192]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 192).dimension := by
  apply mixed_shape_of_queries directData 192 2 28
    mixed_representative_code192 (by decide)
  · rw [mixed_signs_code192]
    decide
  · rw [mixed_numbers_code192]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
