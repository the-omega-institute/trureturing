/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code028Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code028 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code028Facts.holo_dimension_code028
   digest: Exact holo_dimension_code028 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers028 : Array Nat := #[127, 316, 377, 441, 500, 621, 842, 1934, 1856]
def holoSigns028 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code028 :
    (directData.holoMaps[28]!.representative,
      directData.holoMaps[28]!.pairNumbers,
      directData.holoMaps[28]!.signs) =
        (3,holoNumbers028,holoSigns028) := by
  exact projection_of_list_query directData.holoMaps 28
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers028,holoSigns028) (by decide +kernel)

theorem holo_representative_code028 : directData.holoMaps[28]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers028 holoSigns028 holo_map_data_code028

theorem holo_numbers_code028 : directData.holoMaps[28]!.pairNumbers = holoNumbers028 :=
  map_numbers_of_tuple _ 3 holoNumbers028 holoSigns028 holo_map_data_code028

theorem holo_signs_code028 : directData.holoMaps[28]!.signs = holoSigns028 :=
  map_signs_of_tuple _ 3 holoNumbers028 holoSigns028 holo_map_data_code028

theorem holo_dimension_code028 :
    ((holoCoordinates directData).gram 28).dimension = 9 :=
  holo_dimension_of_queries directData 28 3 9
    holo_representative_code028 holo_gram_dimension003

theorem holo_shape_code028 :
    directData.holoMaps[28]!.representative < 5 ∧
      directData.holoMaps[28]!.signs.size = directData.holoMaps[28]!.pairNumbers.size ∧
      directData.holoMaps[28]!.pairNumbers.size =
        ((holoCoordinates directData).gram 28).dimension := by
  apply holo_shape_of_queries directData 28 3 9
    holo_representative_code028 (by decide)
  · rw [holo_signs_code028]
    decide
  · rw [holo_numbers_code028]
    decide
  · exact holo_gram_dimension003

def mixedNumbers028 : Array Nat := #[128, 326, 392, 462, 528, 666, 933, 3824, 3890, 3960, 4026, 4088, 4167, 4230, 3257, 3455, 2597, 2795]
def mixedSigns028 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code028 :
    (directData.mixedMaps[28]!.representative,
      directData.mixedMaps[28]!.pairNumbers,
      directData.mixedMaps[28]!.signs) =
        (3,mixedNumbers028,mixedSigns028) := by
  exact projection_of_list_query directData.mixedMaps 28
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers028,mixedSigns028) (by decide +kernel)

theorem mixed_representative_code028 : directData.mixedMaps[28]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers028 mixedSigns028 mixed_map_data_code028

theorem mixed_numbers_code028 : directData.mixedMaps[28]!.pairNumbers = mixedNumbers028 :=
  map_numbers_of_tuple _ 3 mixedNumbers028 mixedSigns028 mixed_map_data_code028

theorem mixed_signs_code028 : directData.mixedMaps[28]!.signs = mixedSigns028 :=
  map_signs_of_tuple _ 3 mixedNumbers028 mixedSigns028 mixed_map_data_code028

theorem mixed_dimension_code028 :
    ((mixedCoordinates directData).gram 28).dimension = 18 :=
  mixed_dimension_of_queries directData 28 3 18
    mixed_representative_code028 mixed_gram_dimension003

theorem mixed_shape_code028 :
    directData.mixedMaps[28]!.representative < 5 ∧
      directData.mixedMaps[28]!.signs.size = directData.mixedMaps[28]!.pairNumbers.size ∧
      directData.mixedMaps[28]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 28).dimension := by
  apply mixed_shape_of_queries directData 28 3 18
    mixed_representative_code028 (by decide)
  · rw [mixed_signs_code028]
    decide
  · rw [mixed_numbers_code028]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
