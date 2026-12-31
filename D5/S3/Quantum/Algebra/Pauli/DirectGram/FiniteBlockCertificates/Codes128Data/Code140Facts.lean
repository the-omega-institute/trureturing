/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code140Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code140 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code140Facts.holo_dimension_code140
   digest: Exact holo_dimension_code140 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers140 : Array Nat := #[6, 135, 1055, 1377, 1650, 1874, 2109, 2244, 73, 200, 514, 627, 573, 684]
def holoSigns140 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code140 :
    (directData.holoMaps[140]!.representative,
      directData.holoMaps[140]!.pairNumbers,
      directData.holoMaps[140]!.signs) =
        (2,holoNumbers140,holoSigns140) := by
  exact projection_of_list_query directData.holoMaps 140
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers140,holoSigns140) (by decide +kernel)

theorem holo_representative_code140 : directData.holoMaps[140]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers140 holoSigns140 holo_map_data_code140

theorem holo_numbers_code140 : directData.holoMaps[140]!.pairNumbers = holoNumbers140 :=
  map_numbers_of_tuple _ 2 holoNumbers140 holoSigns140 holo_map_data_code140

theorem holo_signs_code140 : directData.holoMaps[140]!.signs = holoSigns140 :=
  map_signs_of_tuple _ 2 holoNumbers140 holoSigns140 holo_map_data_code140

theorem holo_dimension_code140 :
    ((holoCoordinates directData).gram 140).dimension = 14 :=
  holo_dimension_of_queries directData 140 2 14
    holo_representative_code140 holo_gram_dimension002

theorem holo_shape_code140 :
    directData.holoMaps[140]!.representative < 5 ∧
      directData.holoMaps[140]!.signs.size = directData.holoMaps[140]!.pairNumbers.size ∧
      directData.holoMaps[140]!.pairNumbers.size =
        ((holoCoordinates directData).gram 140).dimension := by
  apply holo_shape_of_queries directData 140 2 14
    holo_representative_code140 (by decide)
  · rw [holo_signs_code140]
    decide
  · rw [holo_numbers_code140]
    decide
  · exact holo_gram_dimension002

def mixedNumbers140 : Array Nat := #[6, 138, 1226, 1702, 2178, 2654, 3334, 4014, 74, 206, 270, 1358, 1834, 2310, 2786, 3466, 4146, 402, 338, 470, 550, 682, 618, 750, 814, 946, 882, 1014]
def mixedSigns140 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code140 :
    (directData.mixedMaps[140]!.representative,
      directData.mixedMaps[140]!.pairNumbers,
      directData.mixedMaps[140]!.signs) =
        (2,mixedNumbers140,mixedSigns140) := by
  exact projection_of_list_query directData.mixedMaps 140
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers140,mixedSigns140) (by decide +kernel)

theorem mixed_representative_code140 : directData.mixedMaps[140]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers140 mixedSigns140 mixed_map_data_code140

theorem mixed_numbers_code140 : directData.mixedMaps[140]!.pairNumbers = mixedNumbers140 :=
  map_numbers_of_tuple _ 2 mixedNumbers140 mixedSigns140 mixed_map_data_code140

theorem mixed_signs_code140 : directData.mixedMaps[140]!.signs = mixedSigns140 :=
  map_signs_of_tuple _ 2 mixedNumbers140 mixedSigns140 mixed_map_data_code140

theorem mixed_dimension_code140 :
    ((mixedCoordinates directData).gram 140).dimension = 28 :=
  mixed_dimension_of_queries directData 140 2 28
    mixed_representative_code140 mixed_gram_dimension002

theorem mixed_shape_code140 :
    directData.mixedMaps[140]!.representative < 5 ∧
      directData.mixedMaps[140]!.signs.size = directData.mixedMaps[140]!.pairNumbers.size ∧
      directData.mixedMaps[140]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 140).dimension := by
  apply mixed_shape_of_queries directData 140 2 28
    mixed_representative_code140 (by decide)
  · rw [mixed_signs_code140]
    decide
  · rw [mixed_numbers_code140]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
