/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code044Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code044 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code044Facts.holo_dimension_code044
   digest: Exact holo_dimension_code044 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers044 : Array Nat := #[100, 289, 350, 414, 473, 594, 815, 1154, 1013]
def holoSigns044 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code044 :
    (directData.holoMaps[44]!.representative,
      directData.holoMaps[44]!.pairNumbers,
      directData.holoMaps[44]!.signs) =
        (3,holoNumbers044,holoSigns044) := by
  exact projection_of_list_query directData.holoMaps 44
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers044,holoSigns044) (by decide +kernel)

theorem holo_representative_code044 : directData.holoMaps[44]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers044 holoSigns044 holo_map_data_code044

theorem holo_numbers_code044 : directData.holoMaps[44]!.pairNumbers = holoNumbers044 :=
  map_numbers_of_tuple _ 3 holoNumbers044 holoSigns044 holo_map_data_code044

theorem holo_signs_code044 : directData.holoMaps[44]!.signs = holoSigns044 :=
  map_signs_of_tuple _ 3 holoNumbers044 holoSigns044 holo_map_data_code044

theorem holo_dimension_code044 :
    ((holoCoordinates directData).gram 44).dimension = 9 :=
  holo_dimension_of_queries directData 44 3 9
    holo_representative_code044 holo_gram_dimension003

theorem holo_shape_code044 :
    directData.holoMaps[44]!.representative < 5 ∧
      directData.holoMaps[44]!.signs.size = directData.holoMaps[44]!.pairNumbers.size ∧
      directData.holoMaps[44]!.pairNumbers.size =
        ((holoCoordinates directData).gram 44).dimension := by
  apply holo_shape_of_queries directData 44 3 9
    holo_representative_code044 (by decide)
  · rw [holo_signs_code044]
    decide
  · rw [holo_numbers_code044]
    decide
  · exact holo_gram_dimension003

def mixedNumbers044 : Array Nat := #[101, 299, 365, 435, 501, 639, 906, 2015, 2081, 2151, 2217, 2279, 2358, 2421, 1628, 1826, 1166, 1364]
def mixedSigns044 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code044 :
    (directData.mixedMaps[44]!.representative,
      directData.mixedMaps[44]!.pairNumbers,
      directData.mixedMaps[44]!.signs) =
        (3,mixedNumbers044,mixedSigns044) := by
  exact projection_of_list_query directData.mixedMaps 44
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers044,mixedSigns044) (by decide +kernel)

theorem mixed_representative_code044 : directData.mixedMaps[44]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers044 mixedSigns044 mixed_map_data_code044

theorem mixed_numbers_code044 : directData.mixedMaps[44]!.pairNumbers = mixedNumbers044 :=
  map_numbers_of_tuple _ 3 mixedNumbers044 mixedSigns044 mixed_map_data_code044

theorem mixed_signs_code044 : directData.mixedMaps[44]!.signs = mixedSigns044 :=
  map_signs_of_tuple _ 3 mixedNumbers044 mixedSigns044 mixed_map_data_code044

theorem mixed_dimension_code044 :
    ((mixedCoordinates directData).gram 44).dimension = 18 :=
  mixed_dimension_of_queries directData 44 3 18
    mixed_representative_code044 mixed_gram_dimension003

theorem mixed_shape_code044 :
    directData.mixedMaps[44]!.representative < 5 ∧
      directData.mixedMaps[44]!.signs.size = directData.mixedMaps[44]!.pairNumbers.size ∧
      directData.mixedMaps[44]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 44).dimension := by
  apply mixed_shape_of_queries directData 44 3 18
    mixed_representative_code044 (by decide)
  · rw [mixed_signs_code044]
    decide
  · rw [mixed_numbers_code044]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
