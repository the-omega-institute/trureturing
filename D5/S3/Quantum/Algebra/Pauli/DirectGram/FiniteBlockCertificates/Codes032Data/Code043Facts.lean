/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code043Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code043 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code043Facts.holo_dimension_code043
   digest: Exact holo_dimension_code043 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers043 : Array Nat := #[111, 1303, 1345, 1390, 1430, 1032, 1625, 2105, 2203]
def holoSigns043 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code043 :
    (directData.holoMaps[43]!.representative,
      directData.holoMaps[43]!.pairNumbers,
      directData.holoMaps[43]!.signs) =
        (3,holoNumbers043,holoSigns043) := by
  exact projection_of_list_query directData.holoMaps 43
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers043,holoSigns043) (by decide +kernel)

theorem holo_representative_code043 : directData.holoMaps[43]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers043 holoSigns043 holo_map_data_code043

theorem holo_numbers_code043 : directData.holoMaps[43]!.pairNumbers = holoNumbers043 :=
  map_numbers_of_tuple _ 3 holoNumbers043 holoSigns043 holo_map_data_code043

theorem holo_signs_code043 : directData.holoMaps[43]!.signs = holoSigns043 :=
  map_signs_of_tuple _ 3 holoNumbers043 holoSigns043 holo_map_data_code043

theorem holo_dimension_code043 :
    ((holoCoordinates directData).gram 43).dimension = 9 :=
  holo_dimension_of_queries directData 43 3 9
    holo_representative_code043 holo_gram_dimension003

theorem holo_shape_code043 :
    directData.holoMaps[43]!.representative < 5 ∧
      directData.holoMaps[43]!.signs.size = directData.holoMaps[43]!.pairNumbers.size ∧
      directData.holoMaps[43]!.pairNumbers.size =
        ((holoCoordinates directData).gram 43).dimension := by
  apply holo_shape_of_queries directData 43 3 9
    holo_representative_code043 (by decide)
  · rw [holo_signs_code043]
    decide
  · rw [holo_numbers_code043]
    decide
  · exact holo_gram_dimension003

def mixedNumbers043 : Array Nat := #[112, 1579, 1645, 1715, 1781, 1185, 2121, 2503, 2569, 2639, 2705, 3016, 2979, 3099, 3281, 3743, 3941, 4403]
def mixedSigns043 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code043 :
    (directData.mixedMaps[43]!.representative,
      directData.mixedMaps[43]!.pairNumbers,
      directData.mixedMaps[43]!.signs) =
        (3,mixedNumbers043,mixedSigns043) := by
  exact projection_of_list_query directData.mixedMaps 43
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers043,mixedSigns043) (by decide +kernel)

theorem mixed_representative_code043 : directData.mixedMaps[43]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers043 mixedSigns043 mixed_map_data_code043

theorem mixed_numbers_code043 : directData.mixedMaps[43]!.pairNumbers = mixedNumbers043 :=
  map_numbers_of_tuple _ 3 mixedNumbers043 mixedSigns043 mixed_map_data_code043

theorem mixed_signs_code043 : directData.mixedMaps[43]!.signs = mixedSigns043 :=
  map_signs_of_tuple _ 3 mixedNumbers043 mixedSigns043 mixed_map_data_code043

theorem mixed_dimension_code043 :
    ((mixedCoordinates directData).gram 43).dimension = 18 :=
  mixed_dimension_of_queries directData 43 3 18
    mixed_representative_code043 mixed_gram_dimension003

theorem mixed_shape_code043 :
    directData.mixedMaps[43]!.representative < 5 ∧
      directData.mixedMaps[43]!.signs.size = directData.mixedMaps[43]!.pairNumbers.size ∧
      directData.mixedMaps[43]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 43).dimension := by
  apply mixed_shape_of_queries directData 43 3 18
    mixed_representative_code043 (by decide)
  · rw [mixed_signs_code043]
    decide
  · rw [mixed_numbers_code043]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
