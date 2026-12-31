/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code024Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code024 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code024Facts.holo_dimension_code024
   digest: Exact holo_dimension_code024 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers024 : Array Nat := #[58, 123, 381, 620, 843, 1050, 1373, 1647, 191, 254, 1852, 1824, 1909, 1883]
def holoSigns024 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code024 :
    (directData.holoMaps[24]!.representative,
      directData.holoMaps[24]!.pairNumbers,
      directData.holoMaps[24]!.signs) =
        (2,holoNumbers024,holoSigns024) := by
  exact projection_of_list_query directData.holoMaps 24
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers024,holoSigns024) (by decide +kernel)

theorem holo_representative_code024 : directData.holoMaps[24]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers024 holoSigns024 holo_map_data_code024

theorem holo_numbers_code024 : directData.holoMaps[24]!.pairNumbers = holoNumbers024 :=
  map_numbers_of_tuple _ 2 holoNumbers024 holoSigns024 holo_map_data_code024

theorem holo_signs_code024 : directData.holoMaps[24]!.signs = holoSigns024 :=
  map_signs_of_tuple _ 2 holoNumbers024 holoSigns024 holo_map_data_code024

theorem holo_dimension_code024 :
    ((holoCoordinates directData).gram 24).dimension = 14 :=
  holo_dimension_of_queries directData 24 2 14
    holo_representative_code024 holo_gram_dimension002

theorem holo_shape_code024 :
    directData.holoMaps[24]!.representative < 5 ∧
      directData.holoMaps[24]!.signs.size = directData.holoMaps[24]!.pairNumbers.size ∧
      directData.holoMaps[24]!.pairNumbers.size =
        ((holoCoordinates directData).gram 24).dimension := by
  apply holo_shape_of_queries directData 24 2 14
    holo_representative_code024 (by decide)
  · rw [holo_signs_code024]
    decide
  · rw [holo_numbers_code024]
    decide
  · exact holo_gram_dimension002

def mixedNumbers024 : Array Nat := #[58, 124, 396, 665, 934, 1203, 1673, 2143, 194, 260, 3820, 4092, 4163, 4234, 4305, 4379, 4453, 3886, 3956, 4022, 3187, 3253, 3323, 3389, 2527, 2593, 2663, 2729]
def mixedSigns024 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code024 :
    (directData.mixedMaps[24]!.representative,
      directData.mixedMaps[24]!.pairNumbers,
      directData.mixedMaps[24]!.signs) =
        (2,mixedNumbers024,mixedSigns024) := by
  exact projection_of_list_query directData.mixedMaps 24
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers024,mixedSigns024) (by decide +kernel)

theorem mixed_representative_code024 : directData.mixedMaps[24]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers024 mixedSigns024 mixed_map_data_code024

theorem mixed_numbers_code024 : directData.mixedMaps[24]!.pairNumbers = mixedNumbers024 :=
  map_numbers_of_tuple _ 2 mixedNumbers024 mixedSigns024 mixed_map_data_code024

theorem mixed_signs_code024 : directData.mixedMaps[24]!.signs = mixedSigns024 :=
  map_signs_of_tuple _ 2 mixedNumbers024 mixedSigns024 mixed_map_data_code024

theorem mixed_dimension_code024 :
    ((mixedCoordinates directData).gram 24).dimension = 28 :=
  mixed_dimension_of_queries directData 24 2 28
    mixed_representative_code024 mixed_gram_dimension002

theorem mixed_shape_code024 :
    directData.mixedMaps[24]!.representative < 5 ∧
      directData.mixedMaps[24]!.signs.size = directData.mixedMaps[24]!.pairNumbers.size ∧
      directData.mixedMaps[24]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 24).dimension := by
  apply mixed_shape_of_queries directData 24 2 28
    mixed_representative_code024 (by decide)
  · rw [mixed_signs_code024]
    decide
  · rw [mixed_numbers_code024]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
