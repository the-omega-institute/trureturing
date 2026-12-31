/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code035Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code035 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code035Facts.holo_dimension_code035
   digest: Exact holo_dimension_code035 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers035 : Array Nat := #[45, 1302, 1346, 1389, 1431, 1472, 1512, 1551, 982, 1589, 2086, 2202, 2199, 2220]
def holoSigns035 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code035 :
    (directData.holoMaps[35]!.representative,
      directData.holoMaps[35]!.pairNumbers,
      directData.holoMaps[35]!.signs) =
        (2,holoNumbers035,holoSigns035) := by
  exact projection_of_list_query directData.holoMaps 35
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers035,holoSigns035) (by decide +kernel)

theorem holo_representative_code035 : directData.holoMaps[35]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers035 holoSigns035 holo_map_data_code035

theorem holo_numbers_code035 : directData.holoMaps[35]!.pairNumbers = holoNumbers035 :=
  map_numbers_of_tuple _ 2 holoNumbers035 holoSigns035 holo_map_data_code035

theorem holo_signs_code035 : directData.holoMaps[35]!.signs = holoSigns035 :=
  map_signs_of_tuple _ 2 holoNumbers035 holoSigns035 holo_map_data_code035

theorem holo_dimension_code035 :
    ((holoCoordinates directData).gram 35).dimension = 14 :=
  holo_dimension_of_queries directData 35 2 14
    holo_representative_code035 holo_gram_dimension002

theorem holo_shape_code035 :
    directData.holoMaps[35]!.representative < 5 ∧
      directData.holoMaps[35]!.signs.size = directData.holoMaps[35]!.pairNumbers.size ∧
      directData.holoMaps[35]!.pairNumbers.size =
        ((holoCoordinates directData).gram 35).dimension := by
  apply holo_shape_of_queries directData 35 2 14
    holo_representative_code035 (by decide)
  · rw [holo_signs_code035]
    decide
  · rw [holo_numbers_code035]
    decide
  · exact holo_gram_dimension002

def mixedNumbers035 : Array Nat := #[45, 1578, 1646, 1714, 1782, 1850, 1918, 1986, 1118, 2054, 2502, 2570, 2638, 2706, 2774, 2842, 2910, 3015, 2978, 3098, 3214, 3742, 3684, 3816, 3874, 4402, 4344, 4476]
def mixedSigns035 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code035 :
    (directData.mixedMaps[35]!.representative,
      directData.mixedMaps[35]!.pairNumbers,
      directData.mixedMaps[35]!.signs) =
        (2,mixedNumbers035,mixedSigns035) := by
  exact projection_of_list_query directData.mixedMaps 35
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers035,mixedSigns035) (by decide +kernel)

theorem mixed_representative_code035 : directData.mixedMaps[35]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers035 mixedSigns035 mixed_map_data_code035

theorem mixed_numbers_code035 : directData.mixedMaps[35]!.pairNumbers = mixedNumbers035 :=
  map_numbers_of_tuple _ 2 mixedNumbers035 mixedSigns035 mixed_map_data_code035

theorem mixed_signs_code035 : directData.mixedMaps[35]!.signs = mixedSigns035 :=
  map_signs_of_tuple _ 2 mixedNumbers035 mixedSigns035 mixed_map_data_code035

theorem mixed_dimension_code035 :
    ((mixedCoordinates directData).gram 35).dimension = 28 :=
  mixed_dimension_of_queries directData 35 2 28
    mixed_representative_code035 mixed_gram_dimension002

theorem mixed_shape_code035 :
    directData.mixedMaps[35]!.representative < 5 ∧
      directData.mixedMaps[35]!.signs.size = directData.mixedMaps[35]!.pairNumbers.size ∧
      directData.mixedMaps[35]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 35).dimension := by
  apply mixed_shape_of_queries directData 35 2 28
    mixed_representative_code035 (by decide)
  · rw [mixed_signs_code035]
    decide
  · rw [mixed_numbers_code035]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
