/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code040Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code040 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code040Facts.holo_dimension_code040
   digest: Exact holo_dimension_code040 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers040 : Array Nat := #[31, 96, 354, 593, 816, 1851, 2096, 2241, 164, 227, 1009, 960, 1108, 1061]
def holoSigns040 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code040 :
    (directData.holoMaps[40]!.representative,
      directData.holoMaps[40]!.pairNumbers,
      directData.holoMaps[40]!.signs) =
        (2,holoNumbers040,holoSigns040) := by
  exact projection_of_list_query directData.holoMaps 40
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers040,holoSigns040) (by decide +kernel)

theorem holo_representative_code040 : directData.holoMaps[40]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers040 holoSigns040 holo_map_data_code040

theorem holo_numbers_code040 : directData.holoMaps[40]!.pairNumbers = holoNumbers040 :=
  map_numbers_of_tuple _ 2 holoNumbers040 holoSigns040 holo_map_data_code040

theorem holo_signs_code040 : directData.holoMaps[40]!.signs = holoSigns040 :=
  map_signs_of_tuple _ 2 holoNumbers040 holoSigns040 holo_map_data_code040

theorem holo_dimension_code040 :
    ((holoCoordinates directData).gram 40).dimension = 14 :=
  holo_dimension_of_queries directData 40 2 14
    holo_representative_code040 holo_gram_dimension002

theorem holo_shape_code040 :
    directData.holoMaps[40]!.representative < 5 ∧
      directData.holoMaps[40]!.signs.size = directData.holoMaps[40]!.pairNumbers.size ∧
      directData.holoMaps[40]!.pairNumbers.size =
        ((holoCoordinates directData).gram 40).dimension := by
  apply holo_shape_of_queries directData 40 2 14
    holo_representative_code040 (by decide)
  · rw [holo_signs_code040]
    decide
  · rw [holo_numbers_code040]
    decide
  · exact holo_gram_dimension002

def mixedNumbers040 : Array Nat := #[31, 97, 369, 638, 907, 2592, 3272, 3952, 167, 233, 2011, 2283, 2354, 2425, 3120, 3800, 4480, 2077, 2147, 2213, 1558, 1624, 1694, 1760, 1096, 1162, 1232, 1298]
def mixedSigns040 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code040 :
    (directData.mixedMaps[40]!.representative,
      directData.mixedMaps[40]!.pairNumbers,
      directData.mixedMaps[40]!.signs) =
        (2,mixedNumbers040,mixedSigns040) := by
  exact projection_of_list_query directData.mixedMaps 40
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers040,mixedSigns040) (by decide +kernel)

theorem mixed_representative_code040 : directData.mixedMaps[40]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers040 mixedSigns040 mixed_map_data_code040

theorem mixed_numbers_code040 : directData.mixedMaps[40]!.pairNumbers = mixedNumbers040 :=
  map_numbers_of_tuple _ 2 mixedNumbers040 mixedSigns040 mixed_map_data_code040

theorem mixed_signs_code040 : directData.mixedMaps[40]!.signs = mixedSigns040 :=
  map_signs_of_tuple _ 2 mixedNumbers040 mixedSigns040 mixed_map_data_code040

theorem mixed_dimension_code040 :
    ((mixedCoordinates directData).gram 40).dimension = 28 :=
  mixed_dimension_of_queries directData 40 2 28
    mixed_representative_code040 mixed_gram_dimension002

theorem mixed_shape_code040 :
    directData.mixedMaps[40]!.representative < 5 ∧
      directData.mixedMaps[40]!.signs.size = directData.mixedMaps[40]!.pairNumbers.size ∧
      directData.mixedMaps[40]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 40).dimension := by
  apply mixed_shape_of_queries directData 40 2 28
    mixed_representative_code040 (by decide)
  · rw [mixed_signs_code040]
    decide
  · rw [mixed_numbers_code040]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
