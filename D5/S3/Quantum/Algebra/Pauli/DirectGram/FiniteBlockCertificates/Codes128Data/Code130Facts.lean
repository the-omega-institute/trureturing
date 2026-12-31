/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code130Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code130 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code130Facts.holo_dimension_code130
   digest: Exact holo_dimension_code130 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers130 : Array Nat := #[19, 211, 461, 692, 907, 1904, 2129, 2254, 148, 84, 1298, 1421, 1381, 1340]
def holoSigns130 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code130 :
    (directData.holoMaps[130]!.representative,
      directData.holoMaps[130]!.pairNumbers,
      directData.holoMaps[130]!.signs) =
        (2,holoNumbers130,holoSigns130) := by
  exact projection_of_list_query directData.holoMaps 130
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers130,holoSigns130) (by decide +kernel)

theorem holo_representative_code130 : directData.holoMaps[130]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers130 holoSigns130 holo_map_data_code130

theorem holo_numbers_code130 : directData.holoMaps[130]!.pairNumbers = holoNumbers130 :=
  map_numbers_of_tuple _ 2 holoNumbers130 holoSigns130 holo_map_data_code130

theorem holo_signs_code130 : directData.holoMaps[130]!.signs = holoSigns130 :=
  map_signs_of_tuple _ 2 holoNumbers130 holoSigns130 holo_map_data_code130

theorem holo_dimension_code130 :
    ((holoCoordinates directData).gram 130).dimension = 14 :=
  holo_dimension_of_queries directData 130 2 14
    holo_representative_code130 holo_gram_dimension002

theorem holo_shape_code130 :
    directData.holoMaps[130]!.representative < 5 ∧
      directData.holoMaps[130]!.signs.size = directData.holoMaps[130]!.pairNumbers.size ∧
      directData.holoMaps[130]!.pairNumbers.size =
        ((holoCoordinates directData).gram 130).dimension := by
  apply holo_shape_of_queries directData 130 2 14
    holo_representative_code130 (by decide)
  · rw [holo_signs_code130]
    decide
  · rw [holo_numbers_code130]
    decide
  · exact holo_gram_dimension002

def mixedNumbers130 : Array Nat := #[19, 217, 489, 758, 1027, 2724, 3404, 4084, 151, 85, 1075, 1347, 1418, 1489, 2988, 3668, 4348, 1273, 1207, 1141, 1574, 1772, 1706, 1640, 2036, 2234, 2168, 2102]
def mixedSigns130 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code130 :
    (directData.mixedMaps[130]!.representative,
      directData.mixedMaps[130]!.pairNumbers,
      directData.mixedMaps[130]!.signs) =
        (2,mixedNumbers130,mixedSigns130) := by
  exact projection_of_list_query directData.mixedMaps 130
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers130,mixedSigns130) (by decide +kernel)

theorem mixed_representative_code130 : directData.mixedMaps[130]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers130 mixedSigns130 mixed_map_data_code130

theorem mixed_numbers_code130 : directData.mixedMaps[130]!.pairNumbers = mixedNumbers130 :=
  map_numbers_of_tuple _ 2 mixedNumbers130 mixedSigns130 mixed_map_data_code130

theorem mixed_signs_code130 : directData.mixedMaps[130]!.signs = mixedSigns130 :=
  map_signs_of_tuple _ 2 mixedNumbers130 mixedSigns130 mixed_map_data_code130

theorem mixed_dimension_code130 :
    ((mixedCoordinates directData).gram 130).dimension = 28 :=
  mixed_dimension_of_queries directData 130 2 28
    mixed_representative_code130 mixed_gram_dimension002

theorem mixed_shape_code130 :
    directData.mixedMaps[130]!.representative < 5 ∧
      directData.mixedMaps[130]!.signs.size = directData.mixedMaps[130]!.pairNumbers.size ∧
      directData.mixedMaps[130]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 130).dimension := by
  apply mixed_shape_of_queries directData 130 2 28
    mixed_representative_code130 (by decide)
  · rw [mixed_signs_code130]
    decide
  · rw [mixed_numbers_code130]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
