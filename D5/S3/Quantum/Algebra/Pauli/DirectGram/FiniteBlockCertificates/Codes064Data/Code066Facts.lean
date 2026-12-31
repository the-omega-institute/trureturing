/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code066Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code066 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code066Facts.holo_dimension_code066
   digest: Exact holo_dimension_code066 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers066 : Array Nat := #[22, 742, 797, 851, 904, 1979, 2174, 2269, 520, 279, 1301, 1538, 1504, 1466]
def holoSigns066 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code066 :
    (directData.holoMaps[66]!.representative,
      directData.holoMaps[66]!.pairNumbers,
      directData.holoMaps[66]!.signs) =
        (2,holoNumbers066,holoSigns066) := by
  exact projection_of_list_query directData.holoMaps 66
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers066,holoSigns066) (by decide +kernel)

theorem holo_representative_code066 : directData.holoMaps[66]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers066 holoSigns066 holo_map_data_code066

theorem holo_numbers_code066 : directData.holoMaps[66]!.pairNumbers = holoNumbers066 :=
  map_numbers_of_tuple _ 2 holoNumbers066 holoSigns066 holo_map_data_code066

theorem holo_signs_code066 : directData.holoMaps[66]!.signs = holoSigns066 :=
  map_signs_of_tuple _ 2 holoNumbers066 holoSigns066 holo_map_data_code066

theorem holo_dimension_code066 :
    ((holoCoordinates directData).gram 66).dimension = 14 :=
  holo_dimension_of_queries directData 66 2 14
    holo_representative_code066 holo_gram_dimension002

theorem holo_shape_code066 :
    directData.holoMaps[66]!.representative < 5 ∧
      directData.holoMaps[66]!.signs.size = directData.holoMaps[66]!.pairNumbers.size ∧
      directData.holoMaps[66]!.pairNumbers.size =
        ((holoCoordinates directData).gram 66).dimension := by
  apply holo_shape_of_queries directData 66 2 14
    holo_representative_code066 (by decide)
  · rw [holo_signs_code066]
    decide
  · rw [holo_numbers_code066]
    decide
  · exact holo_gram_dimension002

def mixedNumbers066 : Array Nat := #[22, 820, 888, 956, 1024, 2925, 3605, 4285, 556, 289, 1084, 1152, 1220, 1288, 2991, 3671, 4351, 1474, 1411, 1348, 1577, 1973, 1910, 1844, 2039, 2435, 2372, 2306]
def mixedSigns066 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code066 :
    (directData.mixedMaps[66]!.representative,
      directData.mixedMaps[66]!.pairNumbers,
      directData.mixedMaps[66]!.signs) =
        (2,mixedNumbers066,mixedSigns066) := by
  exact projection_of_list_query directData.mixedMaps 66
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers066,mixedSigns066) (by decide +kernel)

theorem mixed_representative_code066 : directData.mixedMaps[66]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers066 mixedSigns066 mixed_map_data_code066

theorem mixed_numbers_code066 : directData.mixedMaps[66]!.pairNumbers = mixedNumbers066 :=
  map_numbers_of_tuple _ 2 mixedNumbers066 mixedSigns066 mixed_map_data_code066

theorem mixed_signs_code066 : directData.mixedMaps[66]!.signs = mixedSigns066 :=
  map_signs_of_tuple _ 2 mixedNumbers066 mixedSigns066 mixed_map_data_code066

theorem mixed_dimension_code066 :
    ((mixedCoordinates directData).gram 66).dimension = 28 :=
  mixed_dimension_of_queries directData 66 2 28
    mixed_representative_code066 mixed_gram_dimension002

theorem mixed_shape_code066 :
    directData.mixedMaps[66]!.representative < 5 ∧
      directData.mixedMaps[66]!.signs.size = directData.mixedMaps[66]!.pairNumbers.size ∧
      directData.mixedMaps[66]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 66).dimension := by
  apply mixed_shape_of_queries directData 66 2 28
    mixed_representative_code066 (by decide)
  · rw [mixed_signs_code066]
    decide
  · rw [mixed_numbers_code066]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
