/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code068Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code068 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code068Facts.holo_dimension_code068
   digest: Exact holo_dimension_code068 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers068 : Array Nat := #[8, 75, 141, 206, 957, 1293, 1580, 1818, 2073, 2228, 270, 333, 395, 456, 1152, 1460, 1719, 1929, 2144, 2259]
def holoSigns068 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code068 :
    (directData.holoMaps[68]!.representative,
      directData.holoMaps[68]!.pairNumbers,
      directData.holoMaps[68]!.signs) =
        (1,holoNumbers068,holoSigns068) := by
  exact projection_of_list_query directData.holoMaps 68
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers068,holoSigns068) (by decide +kernel)

theorem holo_representative_code068 : directData.holoMaps[68]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers068 holoSigns068 holo_map_data_code068

theorem holo_numbers_code068 : directData.holoMaps[68]!.pairNumbers = holoNumbers068 :=
  map_numbers_of_tuple _ 1 holoNumbers068 holoSigns068 holo_map_data_code068

theorem holo_signs_code068 : directData.holoMaps[68]!.signs = holoSigns068 :=
  map_signs_of_tuple _ 1 holoNumbers068 holoSigns068 holo_map_data_code068

theorem holo_dimension_code068 :
    ((holoCoordinates directData).gram 68).dimension = 20 :=
  holo_dimension_of_queries directData 68 1 20
    holo_representative_code068 holo_gram_dimension001

theorem holo_shape_code068 :
    directData.holoMaps[68]!.representative < 5 ∧
      directData.holoMaps[68]!.signs.size = directData.holoMaps[68]!.pairNumbers.size ∧
      directData.holoMaps[68]!.pairNumbers.size =
        ((holoCoordinates directData).gram 68).dimension := by
  apply holo_shape_of_queries directData 68 1 20
    holo_representative_code068 (by decide)
  · rw [holo_signs_code068]
    decide
  · rw [holo_numbers_code068]
    decide
  · exact holo_gram_dimension001

def mixedNumbers068 : Array Nat := #[8, 76, 144, 212, 1093, 1569, 2045, 2521, 3201, 3881, 536, 604, 672, 740, 1423, 1899, 2375, 2851, 3531, 4211, 280, 348, 416, 484, 1362, 1838, 2314, 2790, 3470, 4150, 808, 876, 944, 1012, 1494, 1970, 2446, 2922, 3602, 4282]
def mixedSigns068 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code068 :
    (directData.mixedMaps[68]!.representative,
      directData.mixedMaps[68]!.pairNumbers,
      directData.mixedMaps[68]!.signs) =
        (1,mixedNumbers068,mixedSigns068) := by
  exact projection_of_list_query directData.mixedMaps 68
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers068,mixedSigns068) (by decide +kernel)

theorem mixed_representative_code068 : directData.mixedMaps[68]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers068 mixedSigns068 mixed_map_data_code068

theorem mixed_numbers_code068 : directData.mixedMaps[68]!.pairNumbers = mixedNumbers068 :=
  map_numbers_of_tuple _ 1 mixedNumbers068 mixedSigns068 mixed_map_data_code068

theorem mixed_signs_code068 : directData.mixedMaps[68]!.signs = mixedSigns068 :=
  map_signs_of_tuple _ 1 mixedNumbers068 mixedSigns068 mixed_map_data_code068

theorem mixed_dimension_code068 :
    ((mixedCoordinates directData).gram 68).dimension = 40 :=
  mixed_dimension_of_queries directData 68 1 40
    mixed_representative_code068 mixed_gram_dimension001

theorem mixed_shape_code068 :
    directData.mixedMaps[68]!.representative < 5 ∧
      directData.mixedMaps[68]!.signs.size = directData.mixedMaps[68]!.pairNumbers.size ∧
      directData.mixedMaps[68]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 68).dimension := by
  apply mixed_shape_of_queries directData 68 1 40
    mixed_representative_code068 (by decide)
  · rw [mixed_signs_code068]
    decide
  · rw [mixed_numbers_code068]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
