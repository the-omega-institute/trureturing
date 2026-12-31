/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code102Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code102 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code102Facts.holo_dimension_code102
   digest: Exact holo_dimension_code102 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers102 : Array Nat := #[28, 523, 582, 640, 697, 1956, 2161, 2266, 287, 753, 971, 1206, 1166, 1255]
def holoSigns102 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code102 :
    (directData.holoMaps[102]!.representative,
      directData.holoMaps[102]!.pairNumbers,
      directData.holoMaps[102]!.signs) =
        (2,holoNumbers102,holoSigns102) := by
  exact projection_of_list_query directData.holoMaps 102
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers102,holoSigns102) (by decide +kernel)

theorem holo_representative_code102 : directData.holoMaps[102]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers102 holoSigns102 holo_map_data_code102

theorem holo_numbers_code102 : directData.holoMaps[102]!.pairNumbers = holoNumbers102 :=
  map_numbers_of_tuple _ 2 holoNumbers102 holoSigns102 holo_map_data_code102

theorem holo_signs_code102 : directData.holoMaps[102]!.signs = holoSigns102 :=
  map_signs_of_tuple _ 2 holoNumbers102 holoSigns102 holo_map_data_code102

theorem holo_dimension_code102 :
    ((holoCoordinates directData).gram 102).dimension = 14 :=
  holo_dimension_of_queries directData 102 2 14
    holo_representative_code102 holo_gram_dimension002

theorem holo_shape_code102 :
    directData.holoMaps[102]!.representative < 5 ∧
      directData.holoMaps[102]!.signs.size = directData.holoMaps[102]!.pairNumbers.size ∧
      directData.holoMaps[102]!.pairNumbers.size =
        ((holoCoordinates directData).gram 102).dimension := by
  apply holo_shape_of_queries directData 102 2 14
    holo_representative_code102 (by decide)
  · rw [holo_signs_code102]
    decide
  · rw [holo_numbers_code102]
    decide
  · exact holo_gram_dimension002

def mixedNumbers102 : Array Nat := #[28, 559, 627, 695, 763, 2859, 3539, 4219, 297, 831, 1549, 1617, 1685, 1753, 3057, 3737, 4417, 1876, 1821, 1947, 1107, 1437, 1376, 1508, 2031, 2361, 2300, 2432]
def mixedSigns102 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code102 :
    (directData.mixedMaps[102]!.representative,
      directData.mixedMaps[102]!.pairNumbers,
      directData.mixedMaps[102]!.signs) =
        (2,mixedNumbers102,mixedSigns102) := by
  exact projection_of_list_query directData.mixedMaps 102
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers102,mixedSigns102) (by decide +kernel)

theorem mixed_representative_code102 : directData.mixedMaps[102]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers102 mixedSigns102 mixed_map_data_code102

theorem mixed_numbers_code102 : directData.mixedMaps[102]!.pairNumbers = mixedNumbers102 :=
  map_numbers_of_tuple _ 2 mixedNumbers102 mixedSigns102 mixed_map_data_code102

theorem mixed_signs_code102 : directData.mixedMaps[102]!.signs = mixedSigns102 :=
  map_signs_of_tuple _ 2 mixedNumbers102 mixedSigns102 mixed_map_data_code102

theorem mixed_dimension_code102 :
    ((mixedCoordinates directData).gram 102).dimension = 28 :=
  mixed_dimension_of_queries directData 102 2 28
    mixed_representative_code102 mixed_gram_dimension002

theorem mixed_shape_code102 :
    directData.mixedMaps[102]!.representative < 5 ∧
      directData.mixedMaps[102]!.signs.size = directData.mixedMaps[102]!.pairNumbers.size ∧
      directData.mixedMaps[102]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 102).dimension := by
  apply mixed_shape_of_queries directData 102 2 28
    mixed_representative_code102 (by decide)
  · rw [mixed_signs_code102]
    decide
  · rw [mixed_numbers_code102]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
