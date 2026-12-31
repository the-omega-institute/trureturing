/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code070Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code070 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code070Facts.holo_dimension_code070
   digest: Exact holo_dimension_code070 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers070 : Array Nat := #[21, 516, 575, 633, 690, 1955, 2160, 2265, 280, 746, 1300, 1500, 1467, 1542]
def holoSigns070 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code070 :
    (directData.holoMaps[70]!.representative,
      directData.holoMaps[70]!.pairNumbers,
      directData.holoMaps[70]!.signs) =
        (2,holoNumbers070,holoSigns070) := by
  exact projection_of_list_query directData.holoMaps 70
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers070,holoSigns070) (by decide +kernel)

theorem holo_representative_code070 : directData.holoMaps[70]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers070 holoSigns070 holo_map_data_code070

theorem holo_numbers_code070 : directData.holoMaps[70]!.pairNumbers = holoNumbers070 :=
  map_numbers_of_tuple _ 2 holoNumbers070 holoSigns070 holo_map_data_code070

theorem holo_signs_code070 : directData.holoMaps[70]!.signs = holoSigns070 :=
  map_signs_of_tuple _ 2 holoNumbers070 holoSigns070 holo_map_data_code070

theorem holo_dimension_code070 :
    ((holoCoordinates directData).gram 70).dimension = 14 :=
  holo_dimension_of_queries directData 70 2 14
    holo_representative_code070 holo_gram_dimension002

theorem holo_shape_code070 :
    directData.holoMaps[70]!.representative < 5 ∧
      directData.holoMaps[70]!.signs.size = directData.holoMaps[70]!.pairNumbers.size ∧
      directData.holoMaps[70]!.pairNumbers.size =
        ((holoCoordinates directData).gram 70).dimension := by
  apply holo_shape_of_queries directData 70 2 14
    holo_representative_code070 (by decide)
  · rw [holo_signs_code070]
    decide
  · rw [holo_numbers_code070]
    decide
  · exact holo_gram_dimension002

def mixedNumbers070 : Array Nat := #[21, 552, 620, 688, 756, 2858, 3538, 4218, 290, 824, 1080, 1148, 1216, 1284, 2990, 3670, 4350, 1407, 1352, 1478, 1576, 1906, 1845, 1977, 2038, 2368, 2307, 2439]
def mixedSigns070 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code070 :
    (directData.mixedMaps[70]!.representative,
      directData.mixedMaps[70]!.pairNumbers,
      directData.mixedMaps[70]!.signs) =
        (2,mixedNumbers070,mixedSigns070) := by
  exact projection_of_list_query directData.mixedMaps 70
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers070,mixedSigns070) (by decide +kernel)

theorem mixed_representative_code070 : directData.mixedMaps[70]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers070 mixedSigns070 mixed_map_data_code070

theorem mixed_numbers_code070 : directData.mixedMaps[70]!.pairNumbers = mixedNumbers070 :=
  map_numbers_of_tuple _ 2 mixedNumbers070 mixedSigns070 mixed_map_data_code070

theorem mixed_signs_code070 : directData.mixedMaps[70]!.signs = mixedSigns070 :=
  map_signs_of_tuple _ 2 mixedNumbers070 mixedSigns070 mixed_map_data_code070

theorem mixed_dimension_code070 :
    ((mixedCoordinates directData).gram 70).dimension = 28 :=
  mixed_dimension_of_queries directData 70 2 28
    mixed_representative_code070 mixed_gram_dimension002

theorem mixed_shape_code070 :
    directData.mixedMaps[70]!.representative < 5 ∧
      directData.mixedMaps[70]!.signs.size = directData.mixedMaps[70]!.pairNumbers.size ∧
      directData.mixedMaps[70]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 70).dimension := by
  apply mixed_shape_of_queries directData 70 2 28
    mixed_representative_code070 (by decide)
  · rw [mixed_signs_code070]
    decide
  · rw [mixed_numbers_code070]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
