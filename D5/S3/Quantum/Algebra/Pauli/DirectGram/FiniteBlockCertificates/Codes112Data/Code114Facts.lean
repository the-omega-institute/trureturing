/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code114Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code114 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code114Facts.holo_dimension_code114
   digest: Exact holo_dimension_code114 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers114 : Array Nat := #[791, 1328, 1565, 1531, 1493, 1287, 1810, 2033, 1990]
def holoSigns114 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code114 :
    (directData.holoMaps[114]!.representative,
      directData.holoMaps[114]!.pairNumbers,
      directData.holoMaps[114]!.signs) =
        (3,holoNumbers114,holoSigns114) := by
  exact projection_of_list_query directData.holoMaps 114
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers114,holoSigns114) (by decide +kernel)

theorem holo_representative_code114 : directData.holoMaps[114]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers114 holoSigns114 holo_map_data_code114

theorem holo_numbers_code114 : directData.holoMaps[114]!.pairNumbers = holoNumbers114 :=
  map_numbers_of_tuple _ 3 holoNumbers114 holoSigns114 holo_map_data_code114

theorem holo_signs_code114 : directData.holoMaps[114]!.signs = holoSigns114 :=
  map_signs_of_tuple _ 3 holoNumbers114 holoSigns114 holo_map_data_code114

theorem holo_dimension_code114 :
    ((holoCoordinates directData).gram 114).dimension = 9 :=
  holo_dimension_of_queries directData 114 3 9
    holo_representative_code114 holo_gram_dimension003

theorem holo_shape_code114 :
    directData.holoMaps[114]!.representative < 5 ∧
      directData.holoMaps[114]!.signs.size = directData.holoMaps[114]!.pairNumbers.size ∧
      directData.holoMaps[114]!.pairNumbers.size =
        ((holoCoordinates directData).gram 114).dimension := by
  apply holo_shape_of_queries directData 114 3 9
    holo_representative_code114 (by decide)
  · rw [holo_signs_code114]
    decide
  · rw [holo_numbers_code114]
    decide
  · exact holo_gram_dimension003

def mixedNumbers114 : Array Nat := #[869, 1604, 2000, 1937, 1871, 1540, 2476, 3848, 4244, 4181, 4115, 4367, 4324, 4444, 3596, 3728, 2936, 3068]
def mixedSigns114 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code114 :
    (directData.mixedMaps[114]!.representative,
      directData.mixedMaps[114]!.pairNumbers,
      directData.mixedMaps[114]!.signs) =
        (3,mixedNumbers114,mixedSigns114) := by
  exact projection_of_list_query directData.mixedMaps 114
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers114,mixedSigns114) (by decide +kernel)

theorem mixed_representative_code114 : directData.mixedMaps[114]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers114 mixedSigns114 mixed_map_data_code114

theorem mixed_numbers_code114 : directData.mixedMaps[114]!.pairNumbers = mixedNumbers114 :=
  map_numbers_of_tuple _ 3 mixedNumbers114 mixedSigns114 mixed_map_data_code114

theorem mixed_signs_code114 : directData.mixedMaps[114]!.signs = mixedSigns114 :=
  map_signs_of_tuple _ 3 mixedNumbers114 mixedSigns114 mixed_map_data_code114

theorem mixed_dimension_code114 :
    ((mixedCoordinates directData).gram 114).dimension = 18 :=
  mixed_dimension_of_queries directData 114 3 18
    mixed_representative_code114 mixed_gram_dimension003

theorem mixed_shape_code114 :
    directData.mixedMaps[114]!.representative < 5 ∧
      directData.mixedMaps[114]!.signs.size = directData.mixedMaps[114]!.pairNumbers.size ∧
      directData.mixedMaps[114]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 114).dimension := by
  apply mixed_shape_of_queries directData 114 3 18
    mixed_representative_code114 (by decide)
  · rw [mixed_signs_code114]
    decide
  · rw [mixed_numbers_code114]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
