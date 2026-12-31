/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code026Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code026 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code026Facts.holo_dimension_code026
   digest: Exact holo_dimension_code026 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers026 : Array Nat := #[130, 994, 1043, 1095, 1142, 1374, 1646, 2006, 1859]
def holoSigns026 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code026 :
    (directData.holoMaps[26]!.representative,
      directData.holoMaps[26]!.pairNumbers,
      directData.holoMaps[26]!.signs) =
        (3,holoNumbers026,holoSigns026) := by
  exact projection_of_list_query directData.holoMaps 26
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers026,holoSigns026) (by decide +kernel)

theorem holo_representative_code026 : directData.holoMaps[26]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers026 holoSigns026 holo_map_data_code026

theorem holo_numbers_code026 : directData.holoMaps[26]!.pairNumbers = holoNumbers026 :=
  map_numbers_of_tuple _ 3 holoNumbers026 holoSigns026 holo_map_data_code026

theorem holo_signs_code026 : directData.holoMaps[26]!.signs = holoSigns026 :=
  map_signs_of_tuple _ 3 holoNumbers026 holoSigns026 holo_map_data_code026

theorem holo_dimension_code026 :
    ((holoCoordinates directData).gram 26).dimension = 9 :=
  holo_dimension_of_queries directData 26 3 9
    holo_representative_code026 holo_gram_dimension003

theorem holo_shape_code026 :
    directData.holoMaps[26]!.representative < 5 ∧
      directData.holoMaps[26]!.signs.size = directData.holoMaps[26]!.pairNumbers.size ∧
      directData.holoMaps[26]!.pairNumbers.size =
        ((holoCoordinates directData).gram 26).dimension := by
  apply holo_shape_of_queries directData 26 3 9
    holo_representative_code026 (by decide)
  · rw [holo_signs_code026]
    decide
  · rw [holo_numbers_code026]
    decide
  · exact holo_gram_dimension003

def mixedNumbers026 : Array Nat := #[131, 1130, 1196, 1266, 1332, 1674, 2142, 3836, 3902, 3972, 4038, 4289, 4386, 4446, 3260, 3656, 2600, 2996]
def mixedSigns026 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code026 :
    (directData.mixedMaps[26]!.representative,
      directData.mixedMaps[26]!.pairNumbers,
      directData.mixedMaps[26]!.signs) =
        (3,mixedNumbers026,mixedSigns026) := by
  exact projection_of_list_query directData.mixedMaps 26
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers026,mixedSigns026) (by decide +kernel)

theorem mixed_representative_code026 : directData.mixedMaps[26]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers026 mixedSigns026 mixed_map_data_code026

theorem mixed_numbers_code026 : directData.mixedMaps[26]!.pairNumbers = mixedNumbers026 :=
  map_numbers_of_tuple _ 3 mixedNumbers026 mixedSigns026 mixed_map_data_code026

theorem mixed_signs_code026 : directData.mixedMaps[26]!.signs = mixedSigns026 :=
  map_signs_of_tuple _ 3 mixedNumbers026 mixedSigns026 mixed_map_data_code026

theorem mixed_dimension_code026 :
    ((mixedCoordinates directData).gram 26).dimension = 18 :=
  mixed_dimension_of_queries directData 26 3 18
    mixed_representative_code026 mixed_gram_dimension003

theorem mixed_shape_code026 :
    directData.mixedMaps[26]!.representative < 5 ∧
      directData.mixedMaps[26]!.signs.size = directData.mixedMaps[26]!.pairNumbers.size ∧
      directData.mixedMaps[26]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 26).dimension := by
  apply mixed_shape_of_queries directData 26 3 18
    mixed_representative_code026 (by decide)
  · rw [mixed_signs_code026]
    decide
  · rw [mixed_numbers_code026]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
