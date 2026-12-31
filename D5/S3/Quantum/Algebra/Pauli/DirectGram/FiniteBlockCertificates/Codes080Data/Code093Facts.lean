/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code093Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code093 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code093Facts.holo_dimension_code093
   digest: Exact holo_dimension_code093 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers093 : Array Nat := #[118, 548, 605, 665, 720, 373, 831, 1867, 1969]
def holoSigns093 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code093 :
    (directData.holoMaps[93]!.representative,
      directData.holoMaps[93]!.pairNumbers,
      directData.holoMaps[93]!.signs) =
        (3,holoNumbers093,holoSigns093) := by
  exact projection_of_list_query directData.holoMaps 93
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers093,holoSigns093) (by decide +kernel)

theorem holo_representative_code093 : directData.holoMaps[93]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers093 holoSigns093 holo_map_data_code093

theorem holo_numbers_code093 : directData.holoMaps[93]!.pairNumbers = holoNumbers093 :=
  map_numbers_of_tuple _ 3 holoNumbers093 holoSigns093 holo_map_data_code093

theorem holo_signs_code093 : directData.holoMaps[93]!.signs = holoSigns093 :=
  map_signs_of_tuple _ 3 holoNumbers093 holoSigns093 holo_map_data_code093

theorem holo_dimension_code093 :
    ((holoCoordinates directData).gram 93).dimension = 9 :=
  holo_dimension_of_queries directData 93 3 9
    holo_representative_code093 holo_gram_dimension003

theorem holo_shape_code093 :
    directData.holoMaps[93]!.representative < 5 ∧
      directData.holoMaps[93]!.signs.size = directData.holoMaps[93]!.pairNumbers.size ∧
      directData.holoMaps[93]!.pairNumbers.size =
        ((holoCoordinates directData).gram 93).dimension := by
  apply holo_shape_of_queries directData 93 3 9
    holo_representative_code093 (by decide)
  · rw [holo_signs_code093]
    decide
  · rw [holo_numbers_code093]
    decide
  · exact holo_gram_dimension003

def mixedNumbers093 : Array Nat := #[119, 584, 650, 720, 786, 388, 922, 3158, 3224, 3294, 3360, 3485, 3430, 3556, 2608, 2872, 3928, 4192]
def mixedSigns093 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code093 :
    (directData.mixedMaps[93]!.representative,
      directData.mixedMaps[93]!.pairNumbers,
      directData.mixedMaps[93]!.signs) =
        (3,mixedNumbers093,mixedSigns093) := by
  exact projection_of_list_query directData.mixedMaps 93
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers093,mixedSigns093) (by decide +kernel)

theorem mixed_representative_code093 : directData.mixedMaps[93]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers093 mixedSigns093 mixed_map_data_code093

theorem mixed_numbers_code093 : directData.mixedMaps[93]!.pairNumbers = mixedNumbers093 :=
  map_numbers_of_tuple _ 3 mixedNumbers093 mixedSigns093 mixed_map_data_code093

theorem mixed_signs_code093 : directData.mixedMaps[93]!.signs = mixedSigns093 :=
  map_signs_of_tuple _ 3 mixedNumbers093 mixedSigns093 mixed_map_data_code093

theorem mixed_dimension_code093 :
    ((mixedCoordinates directData).gram 93).dimension = 18 :=
  mixed_dimension_of_queries directData 93 3 18
    mixed_representative_code093 mixed_gram_dimension003

theorem mixed_shape_code093 :
    directData.mixedMaps[93]!.representative < 5 ∧
      directData.mixedMaps[93]!.signs.size = directData.mixedMaps[93]!.pairNumbers.size ∧
      directData.mixedMaps[93]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 93).dimension := by
  apply mixed_shape_of_queries directData 93 3 18
    mixed_representative_code093 (by decide)
  · rw [mixed_signs_code093]
    decide
  · rw [mixed_numbers_code093]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
