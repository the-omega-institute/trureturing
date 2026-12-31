/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code104Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code104 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code104Facts.holo_dimension_code104
   digest: Exact holo_dimension_code104 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers104 : Array Nat := #[102, 757, 810, 866, 917, 592, 355, 1245, 1015]
def holoSigns104 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code104 :
    (directData.holoMaps[104]!.representative,
      directData.holoMaps[104]!.pairNumbers,
      directData.holoMaps[104]!.signs) =
        (3,holoNumbers104,holoSigns104) := by
  exact projection_of_list_query directData.holoMaps 104
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers104,holoSigns104) (by decide +kernel)

theorem holo_representative_code104 : directData.holoMaps[104]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers104 holoSigns104 holo_map_data_code104

theorem holo_numbers_code104 : directData.holoMaps[104]!.pairNumbers = holoNumbers104 :=
  map_numbers_of_tuple _ 3 holoNumbers104 holoSigns104 holo_map_data_code104

theorem holo_signs_code104 : directData.holoMaps[104]!.signs = holoSigns104 :=
  map_signs_of_tuple _ 3 holoNumbers104 holoSigns104 holo_map_data_code104

theorem holo_dimension_code104 :
    ((holoCoordinates directData).gram 104).dimension = 9 :=
  holo_dimension_of_queries directData 104 3 9
    holo_representative_code104 holo_gram_dimension003

theorem holo_shape_code104 :
    directData.holoMaps[104]!.representative < 5 ∧
      directData.holoMaps[104]!.signs.size = directData.holoMaps[104]!.pairNumbers.size ∧
      directData.holoMaps[104]!.pairNumbers.size =
        ((holoCoordinates directData).gram 104).dimension := by
  apply holo_shape_of_queries directData 104 3 9
    holo_representative_code104 (by decide)
  · rw [holo_signs_code104]
    decide
  · rw [holo_numbers_code104]
    decide
  · exact holo_gram_dimension003

def mixedNumbers104 : Array Nat := #[103, 835, 901, 971, 1037, 637, 370, 2023, 2089, 2159, 2225, 2413, 2350, 2287, 1630, 1960, 1168, 1498]
def mixedSigns104 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code104 :
    (directData.mixedMaps[104]!.representative,
      directData.mixedMaps[104]!.pairNumbers,
      directData.mixedMaps[104]!.signs) =
        (3,mixedNumbers104,mixedSigns104) := by
  exact projection_of_list_query directData.mixedMaps 104
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers104,mixedSigns104) (by decide +kernel)

theorem mixed_representative_code104 : directData.mixedMaps[104]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers104 mixedSigns104 mixed_map_data_code104

theorem mixed_numbers_code104 : directData.mixedMaps[104]!.pairNumbers = mixedNumbers104 :=
  map_numbers_of_tuple _ 3 mixedNumbers104 mixedSigns104 mixed_map_data_code104

theorem mixed_signs_code104 : directData.mixedMaps[104]!.signs = mixedSigns104 :=
  map_signs_of_tuple _ 3 mixedNumbers104 mixedSigns104 mixed_map_data_code104

theorem mixed_dimension_code104 :
    ((mixedCoordinates directData).gram 104).dimension = 18 :=
  mixed_dimension_of_queries directData 104 3 18
    mixed_representative_code104 mixed_gram_dimension003

theorem mixed_shape_code104 :
    directData.mixedMaps[104]!.representative < 5 ∧
      directData.mixedMaps[104]!.signs.size = directData.mixedMaps[104]!.pairNumbers.size ∧
      directData.mixedMaps[104]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 104).dimension := by
  apply mixed_shape_of_queries directData 104 3 18
    mixed_representative_code104 (by decide)
  · rw [mixed_signs_code104]
    decide
  · rw [mixed_numbers_code104]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
