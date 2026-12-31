/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code226Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code226 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code226Facts.holo_dimension_code226
   digest: Exact holo_dimension_code226 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers226 : Array Nat := #[224, 752, 908, 857, 805, 698, 469, 1119, 1254]
def holoSigns226 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code226 :
    (directData.holoMaps[226]!.representative,
      directData.holoMaps[226]!.pairNumbers,
      directData.holoMaps[226]!.signs) =
        (3,holoNumbers226,holoSigns226) := by
  exact projection_of_list_query directData.holoMaps 226
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers226,holoSigns226) (by decide +kernel)

theorem holo_representative_code226 : directData.holoMaps[226]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers226 holoSigns226 holo_map_data_code226

theorem holo_numbers_code226 : directData.holoMaps[226]!.pairNumbers = holoNumbers226 :=
  map_numbers_of_tuple _ 3 holoNumbers226 holoSigns226 holo_map_data_code226

theorem holo_signs_code226 : directData.holoMaps[226]!.signs = holoSigns226 :=
  map_signs_of_tuple _ 3 holoNumbers226 holoSigns226 holo_map_data_code226

theorem holo_dimension_code226 :
    ((holoCoordinates directData).gram 226).dimension = 9 :=
  holo_dimension_of_queries directData 226 3 9
    holo_representative_code226 holo_gram_dimension003

theorem holo_shape_code226 :
    directData.holoMaps[226]!.representative < 5 ∧
      directData.holoMaps[226]!.signs.size = directData.holoMaps[226]!.pairNumbers.size ∧
      directData.holoMaps[226]!.pairNumbers.size =
        ((holoCoordinates directData).gram 226).dimension := by
  apply holo_shape_of_queries directData 226 3 9
    holo_representative_code226 (by decide)
  · rw [holo_signs_code226]
    decide
  · rw [holo_numbers_code226]
    decide
  · exact holo_gram_dimension003

def mixedNumbers226 : Array Nat := #[230, 830, 1028, 962, 896, 764, 497, 1556, 1754, 1688, 1622, 1946, 1883, 1820, 1309, 1507, 2233, 2431]
def mixedSigns226 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code226 :
    (directData.mixedMaps[226]!.representative,
      directData.mixedMaps[226]!.pairNumbers,
      directData.mixedMaps[226]!.signs) =
        (3,mixedNumbers226,mixedSigns226) := by
  exact projection_of_list_query directData.mixedMaps 226
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers226,mixedSigns226) (by decide +kernel)

theorem mixed_representative_code226 : directData.mixedMaps[226]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers226 mixedSigns226 mixed_map_data_code226

theorem mixed_numbers_code226 : directData.mixedMaps[226]!.pairNumbers = mixedNumbers226 :=
  map_numbers_of_tuple _ 3 mixedNumbers226 mixedSigns226 mixed_map_data_code226

theorem mixed_signs_code226 : directData.mixedMaps[226]!.signs = mixedSigns226 :=
  map_signs_of_tuple _ 3 mixedNumbers226 mixedSigns226 mixed_map_data_code226

theorem mixed_dimension_code226 :
    ((mixedCoordinates directData).gram 226).dimension = 18 :=
  mixed_dimension_of_queries directData 226 3 18
    mixed_representative_code226 mixed_gram_dimension003

theorem mixed_shape_code226 :
    directData.mixedMaps[226]!.representative < 5 ∧
      directData.mixedMaps[226]!.signs.size = directData.mixedMaps[226]!.pairNumbers.size ∧
      directData.mixedMaps[226]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 226).dimension := by
  apply mixed_shape_of_queries directData 226 3 18
    mixed_representative_code226 (by decide)
  · rw [mixed_signs_code226]
    decide
  · rw [mixed_numbers_code226]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
