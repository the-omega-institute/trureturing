/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code041Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code041 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code041Facts.holo_dimension_code041
   digest: Exact holo_dimension_code041 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers041 : Array Nat := #[112, 1583, 1618, 1656, 1689, 1352, 1031, 2106, 2214]
def holoSigns041 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code041 :
    (directData.holoMaps[41]!.representative,
      directData.holoMaps[41]!.pairNumbers,
      directData.holoMaps[41]!.signs) =
        (3,holoNumbers041,holoSigns041) := by
  exact projection_of_list_query directData.holoMaps 41
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers041,holoSigns041) (by decide +kernel)

theorem holo_representative_code041 : directData.holoMaps[41]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers041 holoSigns041 holo_map_data_code041

theorem holo_numbers_code041 : directData.holoMaps[41]!.pairNumbers = holoNumbers041 :=
  map_numbers_of_tuple _ 3 holoNumbers041 holoSigns041 holo_map_data_code041

theorem holo_signs_code041 : directData.holoMaps[41]!.signs = holoSigns041 :=
  map_signs_of_tuple _ 3 holoNumbers041 holoSigns041 holo_map_data_code041

theorem holo_dimension_code041 :
    ((holoCoordinates directData).gram 41).dimension = 9 :=
  holo_dimension_of_queries directData 41 3 9
    holo_representative_code041 holo_gram_dimension003

theorem holo_shape_code041 :
    directData.holoMaps[41]!.representative < 5 ∧
      directData.holoMaps[41]!.signs.size = directData.holoMaps[41]!.pairNumbers.size ∧
      directData.holoMaps[41]!.pairNumbers.size =
        ((holoCoordinates directData).gram 41).dimension := by
  apply holo_shape_of_queries directData 41 3 9
    holo_representative_code041 (by decide)
  · rw [holo_signs_code041]
    decide
  · rw [holo_numbers_code041]
    decide
  · exact holo_gram_dimension003

def mixedNumbers041 : Array Nat := #[113, 2048, 2114, 2184, 2250, 1652, 1184, 2510, 2576, 2646, 2712, 3083, 3032, 2972, 3282, 3810, 3942, 4470]
def mixedSigns041 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code041 :
    (directData.mixedMaps[41]!.representative,
      directData.mixedMaps[41]!.pairNumbers,
      directData.mixedMaps[41]!.signs) =
        (3,mixedNumbers041,mixedSigns041) := by
  exact projection_of_list_query directData.mixedMaps 41
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers041,mixedSigns041) (by decide +kernel)

theorem mixed_representative_code041 : directData.mixedMaps[41]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers041 mixedSigns041 mixed_map_data_code041

theorem mixed_numbers_code041 : directData.mixedMaps[41]!.pairNumbers = mixedNumbers041 :=
  map_numbers_of_tuple _ 3 mixedNumbers041 mixedSigns041 mixed_map_data_code041

theorem mixed_signs_code041 : directData.mixedMaps[41]!.signs = mixedSigns041 :=
  map_signs_of_tuple _ 3 mixedNumbers041 mixedSigns041 mixed_map_data_code041

theorem mixed_dimension_code041 :
    ((mixedCoordinates directData).gram 41).dimension = 18 :=
  mixed_dimension_of_queries directData 41 3 18
    mixed_representative_code041 mixed_gram_dimension003

theorem mixed_shape_code041 :
    directData.mixedMaps[41]!.representative < 5 ∧
      directData.mixedMaps[41]!.signs.size = directData.mixedMaps[41]!.pairNumbers.size ∧
      directData.mixedMaps[41]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 41).dimension := by
  apply mixed_shape_of_queries directData 41 3 18
    mixed_representative_code041 (by decide)
  · rw [mixed_signs_code041]
    decide
  · rw [mixed_numbers_code041]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
