/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code087Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code087 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code087Facts.holo_dimension_code087
   digest: Exact holo_dimension_code087 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers087 : Array Nat := #[554, 988, 1223, 1183, 1272, 1526, 1770, 1975, 2020]
def holoSigns087 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code087 :
    (directData.holoMaps[87]!.representative,
      directData.holoMaps[87]!.pairNumbers,
      directData.holoMaps[87]!.signs) =
        (3,holoNumbers087,holoSigns087) := by
  exact projection_of_list_query directData.holoMaps 87
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers087,holoSigns087) (by decide +kernel)

theorem holo_representative_code087 : directData.holoMaps[87]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers087 holoSigns087 holo_map_data_code087

theorem holo_numbers_code087 : directData.holoMaps[87]!.pairNumbers = holoNumbers087 :=
  map_numbers_of_tuple _ 3 holoNumbers087 holoSigns087 holo_map_data_code087

theorem holo_signs_code087 : directData.holoMaps[87]!.signs = holoSigns087 :=
  map_signs_of_tuple _ 3 holoNumbers087 holoSigns087 holo_map_data_code087

theorem holo_dimension_code087 :
    ((holoCoordinates directData).gram 87).dimension = 9 :=
  holo_dimension_of_queries directData 87 3 9
    holo_representative_code087 holo_gram_dimension003

theorem holo_shape_code087 :
    directData.holoMaps[87]!.representative < 5 ∧
      directData.holoMaps[87]!.signs.size = directData.holoMaps[87]!.pairNumbers.size ∧
      directData.holoMaps[87]!.pairNumbers.size =
        ((holoCoordinates directData).gram 87).dimension := by
  apply holo_shape_of_queries directData 87 3 9
    holo_representative_code087 (by decide)
  · rw [holo_signs_code087]
    decide
  · rw [holo_numbers_code087]
    decide
  · exact holo_gram_dimension003

def mixedNumbers087 : Array Nat := #[590, 1124, 1454, 1393, 1525, 1932, 2400, 3170, 3500, 3439, 3571, 3626, 3720, 3780, 2878, 3010, 4198, 4330]
def mixedSigns087 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code087 :
    (directData.mixedMaps[87]!.representative,
      directData.mixedMaps[87]!.pairNumbers,
      directData.mixedMaps[87]!.signs) =
        (3,mixedNumbers087,mixedSigns087) := by
  exact projection_of_list_query directData.mixedMaps 87
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers087,mixedSigns087) (by decide +kernel)

theorem mixed_representative_code087 : directData.mixedMaps[87]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers087 mixedSigns087 mixed_map_data_code087

theorem mixed_numbers_code087 : directData.mixedMaps[87]!.pairNumbers = mixedNumbers087 :=
  map_numbers_of_tuple _ 3 mixedNumbers087 mixedSigns087 mixed_map_data_code087

theorem mixed_signs_code087 : directData.mixedMaps[87]!.signs = mixedSigns087 :=
  map_signs_of_tuple _ 3 mixedNumbers087 mixedSigns087 mixed_map_data_code087

theorem mixed_dimension_code087 :
    ((mixedCoordinates directData).gram 87).dimension = 18 :=
  mixed_dimension_of_queries directData 87 3 18
    mixed_representative_code087 mixed_gram_dimension003

theorem mixed_shape_code087 :
    directData.mixedMaps[87]!.representative < 5 ∧
      directData.mixedMaps[87]!.signs.size = directData.mixedMaps[87]!.pairNumbers.size ∧
      directData.mixedMaps[87]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 87).dimension := by
  apply mixed_shape_of_queries directData 87 3 18
    mixed_representative_code087 (by decide)
  · rw [mixed_signs_code087]
    decide
  · rw [mixed_numbers_code087]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
