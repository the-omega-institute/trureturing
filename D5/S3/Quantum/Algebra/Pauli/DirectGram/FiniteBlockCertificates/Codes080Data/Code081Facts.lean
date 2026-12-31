/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code081Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code081 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code081Facts.holo_dimension_code081
   digest: Exact holo_dimension_code081 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers081 : Array Nat := #[53, 773, 828, 882, 935, 1275, 1563, 1802, 551, 310, 1839, 1992, 1972, 1948]
def holoSigns081 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code081 :
    (directData.holoMaps[81]!.representative,
      directData.holoMaps[81]!.pairNumbers,
      directData.holoMaps[81]!.signs) =
        (2,holoNumbers081,holoSigns081) := by
  exact projection_of_list_query directData.holoMaps 81
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers081,holoSigns081) (by decide +kernel)

theorem holo_representative_code081 : directData.holoMaps[81]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers081 holoSigns081 holo_map_data_code081

theorem holo_numbers_code081 : directData.holoMaps[81]!.pairNumbers = holoNumbers081 :=
  map_numbers_of_tuple _ 2 holoNumbers081 holoSigns081 holo_map_data_code081

theorem holo_signs_code081 : directData.holoMaps[81]!.signs = holoSigns081 :=
  map_signs_of_tuple _ 2 holoNumbers081 holoSigns081 holo_map_data_code081

theorem holo_dimension_code081 :
    ((holoCoordinates directData).gram 81).dimension = 14 :=
  holo_dimension_of_queries directData 81 2 14
    holo_representative_code081 holo_gram_dimension002

theorem holo_shape_code081 :
    directData.holoMaps[81]!.representative < 5 ∧
      directData.holoMaps[81]!.signs.size = directData.holoMaps[81]!.pairNumbers.size ∧
      directData.holoMaps[81]!.pairNumbers.size =
        ((holoCoordinates directData).gram 81).dimension := by
  apply holo_shape_of_queries directData 81 2 14
    holo_representative_code081 (by decide)
  · rw [holo_signs_code081]
    decide
  · rw [holo_numbers_code081]
    decide
  · exact holo_gram_dimension002

def mixedNumbers081 : Array Nat := #[53, 851, 919, 987, 1055, 1528, 1998, 2468, 587, 320, 3161, 3229, 3297, 3365, 3640, 3714, 3788, 3551, 3488, 3425, 2542, 2938, 2875, 2809, 3862, 4258, 4195, 4129]
def mixedSigns081 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code081 :
    (directData.mixedMaps[81]!.representative,
      directData.mixedMaps[81]!.pairNumbers,
      directData.mixedMaps[81]!.signs) =
        (2,mixedNumbers081,mixedSigns081) := by
  exact projection_of_list_query directData.mixedMaps 81
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers081,mixedSigns081) (by decide +kernel)

theorem mixed_representative_code081 : directData.mixedMaps[81]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers081 mixedSigns081 mixed_map_data_code081

theorem mixed_numbers_code081 : directData.mixedMaps[81]!.pairNumbers = mixedNumbers081 :=
  map_numbers_of_tuple _ 2 mixedNumbers081 mixedSigns081 mixed_map_data_code081

theorem mixed_signs_code081 : directData.mixedMaps[81]!.signs = mixedSigns081 :=
  map_signs_of_tuple _ 2 mixedNumbers081 mixedSigns081 mixed_map_data_code081

theorem mixed_dimension_code081 :
    ((mixedCoordinates directData).gram 81).dimension = 28 :=
  mixed_dimension_of_queries directData 81 2 28
    mixed_representative_code081 mixed_gram_dimension002

theorem mixed_shape_code081 :
    directData.mixedMaps[81]!.representative < 5 ∧
      directData.mixedMaps[81]!.signs.size = directData.mixedMaps[81]!.pairNumbers.size ∧
      directData.mixedMaps[81]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 81).dimension := by
  apply mixed_shape_of_queries directData 81 2 28
    mixed_representative_code081 (by decide)
  · rw [mixed_signs_code081]
    decide
  · rw [mixed_numbers_code081]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
