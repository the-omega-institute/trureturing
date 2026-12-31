/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code142Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code142 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code142Facts.holo_dimension_code142
   digest: Exact holo_dimension_code142 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers142 : Array Nat := #[151, 276, 397, 339, 458, 637, 854, 1384, 1463]
def holoSigns142 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code142 :
    (directData.holoMaps[142]!.representative,
      directData.holoMaps[142]!.pairNumbers,
      directData.holoMaps[142]!.signs) =
        (3,holoNumbers142,holoSigns142) := by
  exact projection_of_list_query directData.holoMaps 142
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers142,holoSigns142) (by decide +kernel)

theorem holo_representative_code142 : directData.holoMaps[142]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers142 holoSigns142 holo_map_data_code142

theorem holo_numbers_code142 : directData.holoMaps[142]!.pairNumbers = holoNumbers142 :=
  map_numbers_of_tuple _ 3 holoNumbers142 holoSigns142 holo_map_data_code142

theorem holo_signs_code142 : directData.holoMaps[142]!.signs = holoSigns142 :=
  map_signs_of_tuple _ 3 holoNumbers142 holoSigns142 holo_map_data_code142

theorem holo_dimension_code142 :
    ((holoCoordinates directData).gram 142).dimension = 9 :=
  holo_dimension_of_queries directData 142 3 9
    holo_representative_code142 holo_gram_dimension003

theorem holo_shape_code142 :
    directData.holoMaps[142]!.representative < 5 ∧
      directData.holoMaps[142]!.signs.size = directData.holoMaps[142]!.pairNumbers.size ∧
      directData.holoMaps[142]!.pairNumbers.size =
        ((holoCoordinates directData).gram 142).dimension := by
  apply holo_shape_of_queries directData 142 3 9
    holo_representative_code142 (by decide)
  · rw [holo_signs_code142]
    decide
  · rw [holo_numbers_code142]
    decide
  · exact holo_gram_dimension003

def mixedNumbers142 : Array Nat := #[154, 286, 418, 354, 486, 692, 959, 1078, 1210, 1146, 1278, 1342, 1421, 1484, 1709, 1841, 2171, 2303]
def mixedSigns142 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code142 :
    (directData.mixedMaps[142]!.representative,
      directData.mixedMaps[142]!.pairNumbers,
      directData.mixedMaps[142]!.signs) =
        (3,mixedNumbers142,mixedSigns142) := by
  exact projection_of_list_query directData.mixedMaps 142
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers142,mixedSigns142) (by decide +kernel)

theorem mixed_representative_code142 : directData.mixedMaps[142]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers142 mixedSigns142 mixed_map_data_code142

theorem mixed_numbers_code142 : directData.mixedMaps[142]!.pairNumbers = mixedNumbers142 :=
  map_numbers_of_tuple _ 3 mixedNumbers142 mixedSigns142 mixed_map_data_code142

theorem mixed_signs_code142 : directData.mixedMaps[142]!.signs = mixedSigns142 :=
  map_signs_of_tuple _ 3 mixedNumbers142 mixedSigns142 mixed_map_data_code142

theorem mixed_dimension_code142 :
    ((mixedCoordinates directData).gram 142).dimension = 18 :=
  mixed_dimension_of_queries directData 142 3 18
    mixed_representative_code142 mixed_gram_dimension003

theorem mixed_shape_code142 :
    directData.mixedMaps[142]!.representative < 5 ∧
      directData.mixedMaps[142]!.signs.size = directData.mixedMaps[142]!.pairNumbers.size ∧
      directData.mixedMaps[142]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 142).dimension := by
  apply mixed_shape_of_queries directData 142 3 18
    mixed_representative_code142 (by decide)
  · rw [mixed_signs_code142]
    decide
  · rw [mixed_numbers_code142]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
