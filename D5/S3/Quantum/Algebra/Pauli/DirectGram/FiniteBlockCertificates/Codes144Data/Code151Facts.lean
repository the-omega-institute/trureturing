/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code151Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code151 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code151Facts.holo_dimension_code151
   digest: Exact holo_dimension_code151 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers151 : Array Nat := #[495, 1134, 1180]
def holoSigns151 : Array Int := #[1, 1, 1]

theorem holo_map_data_code151 :
    (directData.holoMaps[151]!.representative,
      directData.holoMaps[151]!.pairNumbers,
      directData.holoMaps[151]!.signs) =
        (4,holoNumbers151,holoSigns151) := by
  exact projection_of_list_query directData.holoMaps 151
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers151,holoSigns151) (by decide +kernel)

theorem holo_representative_code151 : directData.holoMaps[151]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers151 holoSigns151 holo_map_data_code151

theorem holo_numbers_code151 : directData.holoMaps[151]!.pairNumbers = holoNumbers151 :=
  map_numbers_of_tuple _ 4 holoNumbers151 holoSigns151 holo_map_data_code151

theorem holo_signs_code151 : directData.holoMaps[151]!.signs = holoSigns151 :=
  map_signs_of_tuple _ 4 holoNumbers151 holoSigns151 holo_map_data_code151

theorem holo_dimension_code151 :
    ((holoCoordinates directData).gram 151).dimension = 3 :=
  holo_dimension_of_queries directData 151 4 3
    holo_representative_code151 holo_gram_dimension004

theorem holo_shape_code151 :
    directData.holoMaps[151]!.representative < 5 ∧
      directData.holoMaps[151]!.signs.size = directData.holoMaps[151]!.pairNumbers.size ∧
      directData.holoMaps[151]!.pairNumbers.size =
        ((holoCoordinates directData).gram 151).dimension := by
  apply holo_shape_of_queries directData 151 4 3
    holo_representative_code151 (by decide)
  · rw [holo_signs_code151]
    decide
  · rw [holo_numbers_code151]
    decide
  · exact holo_gram_dimension004

def mixedNumbers151 : Array Nat := #[523, 1324, 1390, 3370, 3436, 3625]
def mixedSigns151 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code151 :
    (directData.mixedMaps[151]!.representative,
      directData.mixedMaps[151]!.pairNumbers,
      directData.mixedMaps[151]!.signs) =
        (4,mixedNumbers151,mixedSigns151) := by
  exact projection_of_list_query directData.mixedMaps 151
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers151,mixedSigns151) (by decide +kernel)

theorem mixed_representative_code151 : directData.mixedMaps[151]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers151 mixedSigns151 mixed_map_data_code151

theorem mixed_numbers_code151 : directData.mixedMaps[151]!.pairNumbers = mixedNumbers151 :=
  map_numbers_of_tuple _ 4 mixedNumbers151 mixedSigns151 mixed_map_data_code151

theorem mixed_signs_code151 : directData.mixedMaps[151]!.signs = mixedSigns151 :=
  map_signs_of_tuple _ 4 mixedNumbers151 mixedSigns151 mixed_map_data_code151

theorem mixed_dimension_code151 :
    ((mixedCoordinates directData).gram 151).dimension = 6 :=
  mixed_dimension_of_queries directData 151 4 6
    mixed_representative_code151 mixed_gram_dimension004

theorem mixed_shape_code151 :
    directData.mixedMaps[151]!.representative < 5 ∧
      directData.mixedMaps[151]!.signs.size = directData.mixedMaps[151]!.pairNumbers.size ∧
      directData.mixedMaps[151]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 151).dimension := by
  apply mixed_shape_of_queries directData 151 4 6
    mixed_representative_code151 (by decide)
  · rw [mixed_signs_code151]
    decide
  · rw [mixed_numbers_code151]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
