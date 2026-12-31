/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code088Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code088 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code088Facts.holo_dimension_code088
   digest: Exact holo_dimension_code088 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers088 : Array Nat := #[129, 784, 837, 893, 944, 619, 382, 1983, 1858]
def holoSigns088 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code088 :
    (directData.holoMaps[88]!.representative,
      directData.holoMaps[88]!.pairNumbers,
      directData.holoMaps[88]!.signs) =
        (3,holoNumbers088,holoSigns088) := by
  exact projection_of_list_query directData.holoMaps 88
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers088,holoSigns088) (by decide +kernel)

theorem holo_representative_code088 : directData.holoMaps[88]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers088 holoSigns088 holo_map_data_code088

theorem holo_numbers_code088 : directData.holoMaps[88]!.pairNumbers = holoNumbers088 :=
  map_numbers_of_tuple _ 3 holoNumbers088 holoSigns088 holo_map_data_code088

theorem holo_signs_code088 : directData.holoMaps[88]!.signs = holoSigns088 :=
  map_signs_of_tuple _ 3 holoNumbers088 holoSigns088 holo_map_data_code088

theorem holo_dimension_code088 :
    ((holoCoordinates directData).gram 88).dimension = 9 :=
  holo_dimension_of_queries directData 88 3 9
    holo_representative_code088 holo_gram_dimension003

theorem holo_shape_code088 :
    directData.holoMaps[88]!.representative < 5 ∧
      directData.holoMaps[88]!.signs.size = directData.holoMaps[88]!.pairNumbers.size ∧
      directData.holoMaps[88]!.pairNumbers.size =
        ((holoCoordinates directData).gram 88).dimension := by
  apply holo_shape_of_queries directData 88 3 9
    holo_representative_code088 (by decide)
  · rw [holo_signs_code088]
    decide
  · rw [holo_numbers_code088]
    decide
  · exact holo_gram_dimension003

def mixedNumbers088 : Array Nat := #[130, 862, 928, 998, 1064, 664, 397, 3832, 3898, 3968, 4034, 4222, 4159, 4096, 3259, 3589, 2599, 2929]
def mixedSigns088 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code088 :
    (directData.mixedMaps[88]!.representative,
      directData.mixedMaps[88]!.pairNumbers,
      directData.mixedMaps[88]!.signs) =
        (3,mixedNumbers088,mixedSigns088) := by
  exact projection_of_list_query directData.mixedMaps 88
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers088,mixedSigns088) (by decide +kernel)

theorem mixed_representative_code088 : directData.mixedMaps[88]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers088 mixedSigns088 mixed_map_data_code088

theorem mixed_numbers_code088 : directData.mixedMaps[88]!.pairNumbers = mixedNumbers088 :=
  map_numbers_of_tuple _ 3 mixedNumbers088 mixedSigns088 mixed_map_data_code088

theorem mixed_signs_code088 : directData.mixedMaps[88]!.signs = mixedSigns088 :=
  map_signs_of_tuple _ 3 mixedNumbers088 mixedSigns088 mixed_map_data_code088

theorem mixed_dimension_code088 :
    ((mixedCoordinates directData).gram 88).dimension = 18 :=
  mixed_dimension_of_queries directData 88 3 18
    mixed_representative_code088 mixed_gram_dimension003

theorem mixed_shape_code088 :
    directData.mixedMaps[88]!.representative < 5 ∧
      directData.mixedMaps[88]!.signs.size = directData.mixedMaps[88]!.pairNumbers.size ∧
      directData.mixedMaps[88]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 88).dimension := by
  apply mixed_shape_of_queries directData 88 3 18
    mixed_representative_code088 (by decide)
  · rw [mixed_signs_code088]
    decide
  · rw [mixed_numbers_code088]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
