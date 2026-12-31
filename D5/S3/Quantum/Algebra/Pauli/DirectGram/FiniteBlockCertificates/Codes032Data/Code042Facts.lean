/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code042Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code042 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code042Facts.holo_dimension_code042
   digest: Exact holo_dimension_code042 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers042 : Array Nat := #[24, 89, 347, 586, 809, 1850, 2095, 2240, 157, 220, 967, 1016, 1068, 1115]
def holoSigns042 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code042 :
    (directData.holoMaps[42]!.representative,
      directData.holoMaps[42]!.pairNumbers,
      directData.holoMaps[42]!.signs) =
        (2,holoNumbers042,holoSigns042) := by
  exact projection_of_list_query directData.holoMaps 42
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers042,holoSigns042) (by decide +kernel)

theorem holo_representative_code042 : directData.holoMaps[42]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers042 holoSigns042 holo_map_data_code042

theorem holo_numbers_code042 : directData.holoMaps[42]!.pairNumbers = holoNumbers042 :=
  map_numbers_of_tuple _ 2 holoNumbers042 holoSigns042 holo_map_data_code042

theorem holo_signs_code042 : directData.holoMaps[42]!.signs = holoSigns042 :=
  map_signs_of_tuple _ 2 holoNumbers042 holoSigns042 holo_map_data_code042

theorem holo_dimension_code042 :
    ((holoCoordinates directData).gram 42).dimension = 14 :=
  holo_dimension_of_queries directData 42 2 14
    holo_representative_code042 holo_gram_dimension002

theorem holo_shape_code042 :
    directData.holoMaps[42]!.representative < 5 ∧
      directData.holoMaps[42]!.signs.size = directData.holoMaps[42]!.pairNumbers.size ∧
      directData.holoMaps[42]!.pairNumbers.size =
        ((holoCoordinates directData).gram 42).dimension := by
  apply holo_shape_of_queries directData 42 2 14
    holo_representative_code042 (by decide)
  · rw [holo_signs_code042]
    decide
  · rw [holo_numbers_code042]
    decide
  · exact holo_gram_dimension002

def mixedNumbers042 : Array Nat := #[24, 90, 362, 631, 900, 2591, 3271, 3951, 160, 226, 1542, 1814, 1885, 1956, 3053, 3733, 4413, 1608, 1678, 1744, 1103, 1169, 1239, 1305, 2027, 2093, 2163, 2229]
def mixedSigns042 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code042 :
    (directData.mixedMaps[42]!.representative,
      directData.mixedMaps[42]!.pairNumbers,
      directData.mixedMaps[42]!.signs) =
        (2,mixedNumbers042,mixedSigns042) := by
  exact projection_of_list_query directData.mixedMaps 42
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers042,mixedSigns042) (by decide +kernel)

theorem mixed_representative_code042 : directData.mixedMaps[42]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers042 mixedSigns042 mixed_map_data_code042

theorem mixed_numbers_code042 : directData.mixedMaps[42]!.pairNumbers = mixedNumbers042 :=
  map_numbers_of_tuple _ 2 mixedNumbers042 mixedSigns042 mixed_map_data_code042

theorem mixed_signs_code042 : directData.mixedMaps[42]!.signs = mixedSigns042 :=
  map_signs_of_tuple _ 2 mixedNumbers042 mixedSigns042 mixed_map_data_code042

theorem mixed_dimension_code042 :
    ((mixedCoordinates directData).gram 42).dimension = 28 :=
  mixed_dimension_of_queries directData 42 2 28
    mixed_representative_code042 mixed_gram_dimension002

theorem mixed_shape_code042 :
    directData.mixedMaps[42]!.representative < 5 ∧
      directData.mixedMaps[42]!.signs.size = directData.mixedMaps[42]!.pairNumbers.size ∧
      directData.mixedMaps[42]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 42).dimension := by
  apply mixed_shape_of_queries directData 42 2 28
    mixed_representative_code042 (by decide)
  · rw [mixed_signs_code042]
    decide
  · rw [mixed_numbers_code042]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
