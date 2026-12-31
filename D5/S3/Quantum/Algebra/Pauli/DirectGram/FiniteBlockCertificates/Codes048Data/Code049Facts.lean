/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code049Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code049 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code049Facts.holo_dimension_code049
   digest: Exact holo_dimension_code049 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers049 : Array Nat := #[56, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1319, 991, 1842, 2058, 2044, 2023]
def holoSigns049 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code049 :
    (directData.holoMaps[49]!.representative,
      directData.holoMaps[49]!.pairNumbers,
      directData.holoMaps[49]!.signs) =
        (2,holoNumbers049,holoSigns049) := by
  exact projection_of_list_query directData.holoMaps 49
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers049,holoSigns049) (by decide +kernel)

theorem holo_representative_code049 : directData.holoMaps[49]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers049 holoSigns049 holo_map_data_code049

theorem holo_numbers_code049 : directData.holoMaps[49]!.pairNumbers = holoNumbers049 :=
  map_numbers_of_tuple _ 2 holoNumbers049 holoSigns049 holo_map_data_code049

theorem holo_signs_code049 : directData.holoMaps[49]!.signs = holoSigns049 :=
  map_signs_of_tuple _ 2 holoNumbers049 holoSigns049 holo_map_data_code049

theorem holo_dimension_code049 :
    ((holoCoordinates directData).gram 49).dimension = 14 :=
  holo_dimension_of_queries directData 49 2 14
    holo_representative_code049 holo_gram_dimension002

theorem holo_shape_code049 :
    directData.holoMaps[49]!.representative < 5 ∧
      directData.holoMaps[49]!.signs.size = directData.holoMaps[49]!.pairNumbers.size ∧
      directData.holoMaps[49]!.pairNumbers.size =
        ((holoCoordinates directData).gram 49).dimension := by
  apply holo_shape_of_queries directData 49 2 14
    holo_representative_code049 (by decide)
  · rw [holo_signs_code049]
    decide
  · rw [holo_numbers_code049]
    decide
  · exact holo_gram_dimension002

def mixedNumbers049 : Array Nat := #[56, 2057, 2125, 2193, 2261, 2329, 2397, 2465, 1595, 1127, 3179, 3247, 3315, 3383, 3451, 3519, 3587, 3752, 3701, 3641, 2545, 3139, 3079, 3013, 3865, 4459, 4399, 4333]
def mixedSigns049 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code049 :
    (directData.mixedMaps[49]!.representative,
      directData.mixedMaps[49]!.pairNumbers,
      directData.mixedMaps[49]!.signs) =
        (2,mixedNumbers049,mixedSigns049) := by
  exact projection_of_list_query directData.mixedMaps 49
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers049,mixedSigns049) (by decide +kernel)

theorem mixed_representative_code049 : directData.mixedMaps[49]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers049 mixedSigns049 mixed_map_data_code049

theorem mixed_numbers_code049 : directData.mixedMaps[49]!.pairNumbers = mixedNumbers049 :=
  map_numbers_of_tuple _ 2 mixedNumbers049 mixedSigns049 mixed_map_data_code049

theorem mixed_signs_code049 : directData.mixedMaps[49]!.signs = mixedSigns049 :=
  map_signs_of_tuple _ 2 mixedNumbers049 mixedSigns049 mixed_map_data_code049

theorem mixed_dimension_code049 :
    ((mixedCoordinates directData).gram 49).dimension = 28 :=
  mixed_dimension_of_queries directData 49 2 28
    mixed_representative_code049 mixed_gram_dimension002

theorem mixed_shape_code049 :
    directData.mixedMaps[49]!.representative < 5 ∧
      directData.mixedMaps[49]!.signs.size = directData.mixedMaps[49]!.pairNumbers.size ∧
      directData.mixedMaps[49]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 49).dimension := by
  apply mixed_shape_of_queries directData 49 2 28
    mixed_representative_code049 (by decide)
  · rw [mixed_signs_code049]
    decide
  · rw [mixed_numbers_code049]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
