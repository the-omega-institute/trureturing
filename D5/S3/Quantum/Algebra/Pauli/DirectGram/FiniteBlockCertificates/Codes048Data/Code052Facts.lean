/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code052Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code052 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code052Facts.holo_dimension_code052
   digest: Exact holo_dimension_code052 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers052 : Array Nat := #[324, 1606, 1740, 1778, 1808, 1495, 1195, 2052, 1942]
def holoSigns052 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code052 :
    (directData.holoMaps[52]!.representative,
      directData.holoMaps[52]!.pairNumbers,
      directData.holoMaps[52]!.signs) =
        (3,holoNumbers052,holoSigns052) := by
  exact projection_of_list_query directData.holoMaps 52
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers052,holoSigns052) (by decide +kernel)

theorem holo_representative_code052 : directData.holoMaps[52]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers052 holoSigns052 holo_map_data_code052

theorem holo_numbers_code052 : directData.holoMaps[52]!.pairNumbers = holoNumbers052 :=
  map_numbers_of_tuple _ 3 holoNumbers052 holoSigns052 holo_map_data_code052

theorem holo_signs_code052 : directData.holoMaps[52]!.signs = holoSigns052 :=
  map_signs_of_tuple _ 3 holoNumbers052 holoSigns052 holo_map_data_code052

theorem holo_dimension_code052 :
    ((holoCoordinates directData).gram 52).dimension = 9 :=
  holo_dimension_of_queries directData 52 3 9
    holo_representative_code052 holo_gram_dimension003

theorem holo_shape_code052 :
    directData.holoMaps[52]!.representative < 5 ∧
      directData.holoMaps[52]!.signs.size = directData.holoMaps[52]!.pairNumbers.size ∧
      directData.holoMaps[52]!.pairNumbers.size =
        ((holoCoordinates directData).gram 52).dimension := by
  apply holo_shape_of_queries directData 52 3 9
    holo_representative_code052 (by decide)
  · rw [holo_signs_code052]
    decide
  · rw [holo_numbers_code052]
    decide
  · exact holo_gram_dimension003

def mixedNumbers052 : Array Nat := #[334, 2071, 2335, 2408, 2474, 1873, 1405, 3853, 4117, 4190, 4256, 4426, 4375, 4315, 3463, 3793, 2803, 3133]
def mixedSigns052 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code052 :
    (directData.mixedMaps[52]!.representative,
      directData.mixedMaps[52]!.pairNumbers,
      directData.mixedMaps[52]!.signs) =
        (3,mixedNumbers052,mixedSigns052) := by
  exact projection_of_list_query directData.mixedMaps 52
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers052,mixedSigns052) (by decide +kernel)

theorem mixed_representative_code052 : directData.mixedMaps[52]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers052 mixedSigns052 mixed_map_data_code052

theorem mixed_numbers_code052 : directData.mixedMaps[52]!.pairNumbers = mixedNumbers052 :=
  map_numbers_of_tuple _ 3 mixedNumbers052 mixedSigns052 mixed_map_data_code052

theorem mixed_signs_code052 : directData.mixedMaps[52]!.signs = mixedSigns052 :=
  map_signs_of_tuple _ 3 mixedNumbers052 mixedSigns052 mixed_map_data_code052

theorem mixed_dimension_code052 :
    ((mixedCoordinates directData).gram 52).dimension = 18 :=
  mixed_dimension_of_queries directData 52 3 18
    mixed_representative_code052 mixed_gram_dimension003

theorem mixed_shape_code052 :
    directData.mixedMaps[52]!.representative < 5 ∧
      directData.mixedMaps[52]!.signs.size = directData.mixedMaps[52]!.pairNumbers.size ∧
      directData.mixedMaps[52]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 52).dimension := by
  apply mixed_shape_of_queries directData 52 3 18
    mixed_representative_code052 (by decide)
  · rw [mixed_signs_code052]
    decide
  · rw [mixed_numbers_code052]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
