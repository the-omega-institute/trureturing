/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code030Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code030 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code030Facts.holo_dimension_code030
   digest: Exact holo_dimension_code030 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers030 : Array Nat := #[384, 1047, 1188]
def holoSigns030 : Array Int := #[1, 1, 1]

theorem holo_map_data_code030 :
    (directData.holoMaps[30]!.representative,
      directData.holoMaps[30]!.pairNumbers,
      directData.holoMaps[30]!.signs) =
        (4,holoNumbers030,holoSigns030) := by
  exact projection_of_list_query directData.holoMaps 30
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers030,holoSigns030) (by decide +kernel)

theorem holo_representative_code030 : directData.holoMaps[30]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers030 holoSigns030 holo_map_data_code030

theorem holo_numbers_code030 : directData.holoMaps[30]!.pairNumbers = holoNumbers030 :=
  map_numbers_of_tuple _ 4 holoNumbers030 holoSigns030 holo_map_data_code030

theorem holo_signs_code030 : directData.holoMaps[30]!.signs = holoSigns030 :=
  map_signs_of_tuple _ 4 holoNumbers030 holoSigns030 holo_map_data_code030

theorem holo_dimension_code030 :
    ((holoCoordinates directData).gram 30).dimension = 3 :=
  holo_dimension_of_queries directData 30 4 3
    holo_representative_code030 holo_gram_dimension004

theorem holo_shape_code030 :
    directData.holoMaps[30]!.representative < 5 ∧
      directData.holoMaps[30]!.signs.size = directData.holoMaps[30]!.pairNumbers.size ∧
      directData.holoMaps[30]!.pairNumbers.size =
        ((holoCoordinates directData).gram 30).dimension := by
  apply holo_shape_of_queries directData 30 4 3
    holo_representative_code030 (by decide)
  · rw [holo_signs_code030]
    decide
  · rw [holo_numbers_code030]
    decide
  · exact holo_gram_dimension004

def mixedNumbers030 : Array Nat := #[399, 1200, 1398, 3906, 4104, 4293]
def mixedSigns030 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code030 :
    (directData.mixedMaps[30]!.representative,
      directData.mixedMaps[30]!.pairNumbers,
      directData.mixedMaps[30]!.signs) =
        (4,mixedNumbers030,mixedSigns030) := by
  exact projection_of_list_query directData.mixedMaps 30
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers030,mixedSigns030) (by decide +kernel)

theorem mixed_representative_code030 : directData.mixedMaps[30]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers030 mixedSigns030 mixed_map_data_code030

theorem mixed_numbers_code030 : directData.mixedMaps[30]!.pairNumbers = mixedNumbers030 :=
  map_numbers_of_tuple _ 4 mixedNumbers030 mixedSigns030 mixed_map_data_code030

theorem mixed_signs_code030 : directData.mixedMaps[30]!.signs = mixedSigns030 :=
  map_signs_of_tuple _ 4 mixedNumbers030 mixedSigns030 mixed_map_data_code030

theorem mixed_dimension_code030 :
    ((mixedCoordinates directData).gram 30).dimension = 6 :=
  mixed_dimension_of_queries directData 30 4 6
    mixed_representative_code030 mixed_gram_dimension004

theorem mixed_shape_code030 :
    directData.mixedMaps[30]!.representative < 5 ∧
      directData.mixedMaps[30]!.signs.size = directData.mixedMaps[30]!.pairNumbers.size ∧
      directData.mixedMaps[30]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 30).dimension := by
  apply mixed_shape_of_queries directData 30 4 6
    mixed_representative_code030 (by decide)
  · rw [mixed_signs_code030]
    decide
  · rw [mixed_numbers_code030]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
