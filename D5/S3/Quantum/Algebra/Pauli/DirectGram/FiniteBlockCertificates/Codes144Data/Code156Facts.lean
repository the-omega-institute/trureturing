/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code156Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code156 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code156Facts.holo_dimension_code156
   digest: Exact holo_dimension_code156 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers156 : Array Nat := #[192, 317, 438, 380, 499, 678, 895, 1935, 1884]
def holoSigns156 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code156 :
    (directData.holoMaps[156]!.representative,
      directData.holoMaps[156]!.pairNumbers,
      directData.holoMaps[156]!.signs) =
        (3,holoNumbers156,holoSigns156) := by
  exact projection_of_list_query directData.holoMaps 156
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers156,holoSigns156) (by decide +kernel)

theorem holo_representative_code156 : directData.holoMaps[156]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers156 holoSigns156 holo_map_data_code156

theorem holo_numbers_code156 : directData.holoMaps[156]!.pairNumbers = holoNumbers156 :=
  map_numbers_of_tuple _ 3 holoNumbers156 holoSigns156 holo_map_data_code156

theorem holo_signs_code156 : directData.holoMaps[156]!.signs = holoSigns156 :=
  map_signs_of_tuple _ 3 holoNumbers156 holoSigns156 holo_map_data_code156

theorem holo_dimension_code156 :
    ((holoCoordinates directData).gram 156).dimension = 9 :=
  holo_dimension_of_queries directData 156 3 9
    holo_representative_code156 holo_gram_dimension003

theorem holo_shape_code156 :
    directData.holoMaps[156]!.representative < 5 ∧
      directData.holoMaps[156]!.signs.size = directData.holoMaps[156]!.pairNumbers.size ∧
      directData.holoMaps[156]!.pairNumbers.size =
        ((holoCoordinates directData).gram 156).dimension := by
  apply holo_shape_of_queries directData 156 3 9
    holo_representative_code156 (by decide)
  · rw [holo_signs_code156]
    decide
  · rw [holo_numbers_code156]
    decide
  · exact holo_gram_dimension003

def mixedNumbers156 : Array Nat := #[195, 327, 459, 395, 527, 733, 1000, 3825, 3957, 3893, 4025, 4089, 4168, 4231, 3324, 3456, 2664, 2796]
def mixedSigns156 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code156 :
    (directData.mixedMaps[156]!.representative,
      directData.mixedMaps[156]!.pairNumbers,
      directData.mixedMaps[156]!.signs) =
        (3,mixedNumbers156,mixedSigns156) := by
  exact projection_of_list_query directData.mixedMaps 156
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers156,mixedSigns156) (by decide +kernel)

theorem mixed_representative_code156 : directData.mixedMaps[156]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers156 mixedSigns156 mixed_map_data_code156

theorem mixed_numbers_code156 : directData.mixedMaps[156]!.pairNumbers = mixedNumbers156 :=
  map_numbers_of_tuple _ 3 mixedNumbers156 mixedSigns156 mixed_map_data_code156

theorem mixed_signs_code156 : directData.mixedMaps[156]!.signs = mixedSigns156 :=
  map_signs_of_tuple _ 3 mixedNumbers156 mixedSigns156 mixed_map_data_code156

theorem mixed_dimension_code156 :
    ((mixedCoordinates directData).gram 156).dimension = 18 :=
  mixed_dimension_of_queries directData 156 3 18
    mixed_representative_code156 mixed_gram_dimension003

theorem mixed_shape_code156 :
    directData.mixedMaps[156]!.representative < 5 ∧
      directData.mixedMaps[156]!.signs.size = directData.mixedMaps[156]!.pairNumbers.size ∧
      directData.mixedMaps[156]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 156).dimension := by
  apply mixed_shape_of_queries directData 156 3 18
    mixed_representative_code156 (by decide)
  · rw [mixed_signs_code156]
    decide
  · rw [mixed_numbers_code156]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
