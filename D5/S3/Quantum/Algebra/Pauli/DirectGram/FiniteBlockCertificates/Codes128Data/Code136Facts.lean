/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code136Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code136 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code136Facts.holo_dimension_code136
   digest: Exact holo_dimension_code136 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers136 : Array Nat := #[2, 264, 510, 740, 954, 1290, 1577, 1815, 2070, 2225, 69, 327, 569, 795, 1005, 1334, 1614, 1845, 2090, 2235]
def holoSigns136 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code136 :
    (directData.holoMaps[136]!.representative,
      directData.holoMaps[136]!.pairNumbers,
      directData.holoMaps[136]!.signs) =
        (1,holoNumbers136,holoSigns136) := by
  exact projection_of_list_query directData.holoMaps 136
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers136,holoSigns136) (by decide +kernel)

theorem holo_representative_code136 : directData.holoMaps[136]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers136 holoSigns136 holo_map_data_code136

theorem holo_numbers_code136 : directData.holoMaps[136]!.pairNumbers = holoNumbers136 :=
  map_numbers_of_tuple _ 1 holoNumbers136 holoSigns136 holo_map_data_code136

theorem holo_signs_code136 : directData.holoMaps[136]!.signs = holoSigns136 :=
  map_signs_of_tuple _ 1 holoNumbers136 holoSigns136 holo_map_data_code136

theorem holo_dimension_code136 :
    ((holoCoordinates directData).gram 136).dimension = 20 :=
  holo_dimension_of_queries directData 136 1 20
    holo_representative_code136 holo_gram_dimension001

theorem holo_shape_code136 :
    directData.holoMaps[136]!.representative < 5 ∧
      directData.holoMaps[136]!.signs.size = directData.holoMaps[136]!.pairNumbers.size ∧
      directData.holoMaps[136]!.pairNumbers.size =
        ((holoCoordinates directData).gram 136).dimension := by
  apply holo_shape_of_queries directData 136 1 20
    holo_representative_code136 (by decide)
  · rw [holo_signs_code136]
    decide
  · rw [holo_numbers_code136]
    decide
  · exact holo_gram_dimension001

def mixedNumbers136 : Array Nat := #[2, 274, 546, 818, 1090, 1566, 2042, 2518, 3198, 3878, 134, 406, 678, 950, 1222, 1698, 2174, 2650, 3330, 4010, 70, 342, 614, 886, 1158, 1634, 2110, 2586, 3266, 3946, 202, 474, 746, 1018, 1290, 1766, 2242, 2718, 3398, 4078]
def mixedSigns136 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code136 :
    (directData.mixedMaps[136]!.representative,
      directData.mixedMaps[136]!.pairNumbers,
      directData.mixedMaps[136]!.signs) =
        (1,mixedNumbers136,mixedSigns136) := by
  exact projection_of_list_query directData.mixedMaps 136
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers136,mixedSigns136) (by decide +kernel)

theorem mixed_representative_code136 : directData.mixedMaps[136]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers136 mixedSigns136 mixed_map_data_code136

theorem mixed_numbers_code136 : directData.mixedMaps[136]!.pairNumbers = mixedNumbers136 :=
  map_numbers_of_tuple _ 1 mixedNumbers136 mixedSigns136 mixed_map_data_code136

theorem mixed_signs_code136 : directData.mixedMaps[136]!.signs = mixedSigns136 :=
  map_signs_of_tuple _ 1 mixedNumbers136 mixedSigns136 mixed_map_data_code136

theorem mixed_dimension_code136 :
    ((mixedCoordinates directData).gram 136).dimension = 40 :=
  mixed_dimension_of_queries directData 136 1 40
    mixed_representative_code136 mixed_gram_dimension001

theorem mixed_shape_code136 :
    directData.mixedMaps[136]!.representative < 5 ∧
      directData.mixedMaps[136]!.signs.size = directData.mixedMaps[136]!.pairNumbers.size ∧
      directData.mixedMaps[136]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 136).dimension := by
  apply mixed_shape_of_queries directData 136 1 40
    mixed_representative_code136 (by decide)
  · rw [mixed_signs_code136]
    decide
  · rw [mixed_numbers_code136]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
