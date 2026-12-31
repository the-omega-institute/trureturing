/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code103Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code103 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code103Facts.holo_dimension_code103
   digest: Exact holo_dimension_code103 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers103 : Array Nat := #[545, 1307, 1507, 1474, 1549, 1222, 1759, 2171, 2207]
def holoSigns103 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code103 :
    (directData.holoMaps[103]!.representative,
      directData.holoMaps[103]!.pairNumbers,
      directData.holoMaps[103]!.signs) =
        (3,holoNumbers103,holoSigns103) := by
  exact projection_of_list_query directData.holoMaps 103
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers103,holoSigns103) (by decide +kernel)

theorem holo_representative_code103 : directData.holoMaps[103]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers103 holoSigns103 holo_map_data_code103

theorem holo_numbers_code103 : directData.holoMaps[103]!.pairNumbers = holoNumbers103 :=
  map_numbers_of_tuple _ 3 holoNumbers103 holoSigns103 holo_map_data_code103

theorem holo_signs_code103 : directData.holoMaps[103]!.signs = holoSigns103 :=
  map_signs_of_tuple _ 3 holoNumbers103 holoSigns103 holo_map_data_code103

theorem holo_dimension_code103 :
    ((holoCoordinates directData).gram 103).dimension = 9 :=
  holo_dimension_of_queries directData 103 3 9
    holo_representative_code103 holo_gram_dimension003

theorem holo_shape_code103 :
    directData.holoMaps[103]!.representative < 5 ∧
      directData.holoMaps[103]!.signs.size = directData.holoMaps[103]!.pairNumbers.size ∧
      directData.holoMaps[103]!.pairNumbers.size =
        ((holoCoordinates directData).gram 103).dimension := by
  apply holo_shape_of_queries directData 103 3 9
    holo_representative_code103 (by decide)
  · rw [holo_signs_code103]
    decide
  · rw [holo_numbers_code103]
    decide
  · exact holo_gram_dimension003

def mixedNumbers103 : Array Nat := #[581, 1583, 1913, 1852, 1984, 1453, 2389, 2507, 2837, 2776, 2908, 3023, 2983, 3103, 3549, 3747, 4209, 4407]
def mixedSigns103 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code103 :
    (directData.mixedMaps[103]!.representative,
      directData.mixedMaps[103]!.pairNumbers,
      directData.mixedMaps[103]!.signs) =
        (3,mixedNumbers103,mixedSigns103) := by
  exact projection_of_list_query directData.mixedMaps 103
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers103,mixedSigns103) (by decide +kernel)

theorem mixed_representative_code103 : directData.mixedMaps[103]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers103 mixedSigns103 mixed_map_data_code103

theorem mixed_numbers_code103 : directData.mixedMaps[103]!.pairNumbers = mixedNumbers103 :=
  map_numbers_of_tuple _ 3 mixedNumbers103 mixedSigns103 mixed_map_data_code103

theorem mixed_signs_code103 : directData.mixedMaps[103]!.signs = mixedSigns103 :=
  map_signs_of_tuple _ 3 mixedNumbers103 mixedSigns103 mixed_map_data_code103

theorem mixed_dimension_code103 :
    ((mixedCoordinates directData).gram 103).dimension = 18 :=
  mixed_dimension_of_queries directData 103 3 18
    mixed_representative_code103 mixed_gram_dimension003

theorem mixed_shape_code103 :
    directData.mixedMaps[103]!.representative < 5 ∧
      directData.mixedMaps[103]!.signs.size = directData.mixedMaps[103]!.pairNumbers.size ∧
      directData.mixedMaps[103]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 103).dimension := by
  apply mixed_shape_of_queries directData 103 3 18
    mixed_representative_code103 (by decide)
  · rw [mixed_signs_code103]
    decide
  · rw [mixed_numbers_code103]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
