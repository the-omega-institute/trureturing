/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code153Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code153 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code153Facts.holo_dimension_code153
   digest: Exact holo_dimension_code153 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers153 : Array Nat := #[49, 178, 432, 667, 886, 1089, 1405, 1672, 116, 243, 1835, 1890, 1865, 1918]
def holoSigns153 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code153 :
    (directData.holoMaps[153]!.representative,
      directData.holoMaps[153]!.pairNumbers,
      directData.holoMaps[153]!.signs) =
        (2,holoNumbers153,holoSigns153) := by
  exact projection_of_list_query directData.holoMaps 153
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers153,holoSigns153) (by decide +kernel)

theorem holo_representative_code153 : directData.holoMaps[153]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers153 holoSigns153 holo_map_data_code153

theorem holo_numbers_code153 : directData.holoMaps[153]!.pairNumbers = holoNumbers153 :=
  map_numbers_of_tuple _ 2 holoNumbers153 holoSigns153 holo_map_data_code153

theorem holo_signs_code153 : directData.holoMaps[153]!.signs = holoSigns153 :=
  map_signs_of_tuple _ 2 holoNumbers153 holoSigns153 holo_map_data_code153

theorem holo_dimension_code153 :
    ((holoCoordinates directData).gram 153).dimension = 14 :=
  holo_dimension_of_queries directData 153 2 14
    holo_representative_code153 holo_gram_dimension002

theorem holo_shape_code153 :
    directData.holoMaps[153]!.representative < 5 ∧
      directData.holoMaps[153]!.signs.size = directData.holoMaps[153]!.pairNumbers.size ∧
      directData.holoMaps[153]!.pairNumbers.size =
        ((holoCoordinates directData).gram 153).dimension := by
  apply holo_shape_of_queries directData 153 2 14
    holo_representative_code153 (by decide)
  · rw [holo_signs_code153]
    decide
  · rw [holo_numbers_code153]
    decide
  · exact holo_gram_dimension002

def mixedNumbers153 : Array Nat := #[49, 181, 453, 722, 991, 1260, 1730, 2200, 117, 249, 3151, 3423, 3494, 3565, 3636, 3710, 3784, 3283, 3219, 3351, 2538, 2670, 2606, 2738, 3858, 3990, 3926, 4058]
def mixedSigns153 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code153 :
    (directData.mixedMaps[153]!.representative,
      directData.mixedMaps[153]!.pairNumbers,
      directData.mixedMaps[153]!.signs) =
        (2,mixedNumbers153,mixedSigns153) := by
  exact projection_of_list_query directData.mixedMaps 153
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers153,mixedSigns153) (by decide +kernel)

theorem mixed_representative_code153 : directData.mixedMaps[153]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers153 mixedSigns153 mixed_map_data_code153

theorem mixed_numbers_code153 : directData.mixedMaps[153]!.pairNumbers = mixedNumbers153 :=
  map_numbers_of_tuple _ 2 mixedNumbers153 mixedSigns153 mixed_map_data_code153

theorem mixed_signs_code153 : directData.mixedMaps[153]!.signs = mixedSigns153 :=
  map_signs_of_tuple _ 2 mixedNumbers153 mixedSigns153 mixed_map_data_code153

theorem mixed_dimension_code153 :
    ((mixedCoordinates directData).gram 153).dimension = 28 :=
  mixed_dimension_of_queries directData 153 2 28
    mixed_representative_code153 mixed_gram_dimension002

theorem mixed_shape_code153 :
    directData.mixedMaps[153]!.representative < 5 ∧
      directData.mixedMaps[153]!.signs.size = directData.mixedMaps[153]!.pairNumbers.size ∧
      directData.mixedMaps[153]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 153).dimension := by
  apply mixed_shape_of_queries directData 153 2 28
    mixed_representative_code153 (by decide)
  · rw [mixed_signs_code153]
    decide
  · rw [mixed_numbers_code153]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
