/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code067Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code067 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code067Facts.holo_dimension_code067
   digest: Exact holo_dimension_code067 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers067 : Array Nat := #[770, 979, 1258, 1217, 1172, 1554, 1791, 2184, 2196]
def holoSigns067 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code067 :
    (directData.holoMaps[67]!.representative,
      directData.holoMaps[67]!.pairNumbers,
      directData.holoMaps[67]!.signs) =
        (3,holoNumbers067,holoSigns067) := by
  exact projection_of_list_query directData.holoMaps 67
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers067,holoSigns067) (by decide +kernel)

theorem holo_representative_code067 : directData.holoMaps[67]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers067 holoSigns067 holo_map_data_code067

theorem holo_numbers_code067 : directData.holoMaps[67]!.pairNumbers = holoNumbers067 :=
  map_numbers_of_tuple _ 3 holoNumbers067 holoSigns067 holo_map_data_code067

theorem holo_signs_code067 : directData.holoMaps[67]!.signs = holoSigns067 :=
  map_signs_of_tuple _ 3 holoNumbers067 holoSigns067 holo_map_data_code067

theorem holo_dimension_code067 :
    ((holoCoordinates directData).gram 67).dimension = 9 :=
  holo_dimension_of_queries directData 67 3 9
    holo_representative_code067 holo_gram_dimension003

theorem holo_shape_code067 :
    directData.holoMaps[67]!.representative < 5 ∧
      directData.holoMaps[67]!.signs.size = directData.holoMaps[67]!.pairNumbers.size ∧
      directData.holoMaps[67]!.pairNumbers.size =
        ((holoCoordinates directData).gram 67).dimension := by
  apply holo_shape_of_queries directData 67 3 9
    holo_representative_code067 (by decide)
  · rw [holo_signs_code067]
    decide
  · rw [holo_numbers_code067]
    decide
  · exact holo_gram_dimension003

def mixedNumbers067 : Array Nat := #[848, 1115, 1511, 1448, 1382, 1989, 2457, 2501, 2897, 2834, 2768, 2960, 3051, 3111, 3615, 3681, 4275, 4341]
def mixedSigns067 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code067 :
    (directData.mixedMaps[67]!.representative,
      directData.mixedMaps[67]!.pairNumbers,
      directData.mixedMaps[67]!.signs) =
        (3,mixedNumbers067,mixedSigns067) := by
  exact projection_of_list_query directData.mixedMaps 67
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers067,mixedSigns067) (by decide +kernel)

theorem mixed_representative_code067 : directData.mixedMaps[67]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers067 mixedSigns067 mixed_map_data_code067

theorem mixed_numbers_code067 : directData.mixedMaps[67]!.pairNumbers = mixedNumbers067 :=
  map_numbers_of_tuple _ 3 mixedNumbers067 mixedSigns067 mixed_map_data_code067

theorem mixed_signs_code067 : directData.mixedMaps[67]!.signs = mixedSigns067 :=
  map_signs_of_tuple _ 3 mixedNumbers067 mixedSigns067 mixed_map_data_code067

theorem mixed_dimension_code067 :
    ((mixedCoordinates directData).gram 67).dimension = 18 :=
  mixed_dimension_of_queries directData 67 3 18
    mixed_representative_code067 mixed_gram_dimension003

theorem mixed_shape_code067 :
    directData.mixedMaps[67]!.representative < 5 ∧
      directData.mixedMaps[67]!.signs.size = directData.mixedMaps[67]!.pairNumbers.size ∧
      directData.mixedMaps[67]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 67).dimension := by
  apply mixed_shape_of_queries directData 67 3 18
    mixed_representative_code067 (by decide)
  · rw [mixed_signs_code067]
    decide
  · rw [mixed_numbers_code067]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
