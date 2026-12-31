/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code074Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code074 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code074Facts.holo_dimension_code074
   digest: Exact holo_dimension_code074 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers074 : Array Nat := #[88, 743, 796, 852, 903, 578, 341, 1344, 1539]
def holoSigns074 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code074 :
    (directData.holoMaps[74]!.representative,
      directData.holoMaps[74]!.pairNumbers,
      directData.holoMaps[74]!.signs) =
        (3,holoNumbers074,holoSigns074) := by
  exact projection_of_list_query directData.holoMaps 74
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers074,holoSigns074) (by decide +kernel)

theorem holo_representative_code074 : directData.holoMaps[74]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers074 holoSigns074 holo_map_data_code074

theorem holo_numbers_code074 : directData.holoMaps[74]!.pairNumbers = holoNumbers074 :=
  map_numbers_of_tuple _ 3 holoNumbers074 holoSigns074 holo_map_data_code074

theorem holo_signs_code074 : directData.holoMaps[74]!.signs = holoSigns074 :=
  map_signs_of_tuple _ 3 holoNumbers074 holoSigns074 holo_map_data_code074

theorem holo_dimension_code074 :
    ((holoCoordinates directData).gram 74).dimension = 9 :=
  holo_dimension_of_queries directData 74 3 9
    holo_representative_code074 holo_gram_dimension003

theorem holo_shape_code074 :
    directData.holoMaps[74]!.representative < 5 ∧
      directData.holoMaps[74]!.signs.size = directData.holoMaps[74]!.pairNumbers.size ∧
      directData.holoMaps[74]!.pairNumbers.size =
        ((holoCoordinates directData).gram 74).dimension := by
  apply holo_shape_of_queries directData 74 3 9
    holo_representative_code074 (by decide)
  · rw [holo_signs_code074]
    decide
  · rw [holo_numbers_code074]
    decide
  · exact holo_gram_dimension003

def mixedNumbers074 : Array Nat := #[89, 821, 887, 957, 1023, 623, 356, 1085, 1151, 1221, 1287, 1475, 1412, 1349, 1644, 1974, 2106, 2436]
def mixedSigns074 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code074 :
    (directData.mixedMaps[74]!.representative,
      directData.mixedMaps[74]!.pairNumbers,
      directData.mixedMaps[74]!.signs) =
        (3,mixedNumbers074,mixedSigns074) := by
  exact projection_of_list_query directData.mixedMaps 74
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers074,mixedSigns074) (by decide +kernel)

theorem mixed_representative_code074 : directData.mixedMaps[74]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers074 mixedSigns074 mixed_map_data_code074

theorem mixed_numbers_code074 : directData.mixedMaps[74]!.pairNumbers = mixedNumbers074 :=
  map_numbers_of_tuple _ 3 mixedNumbers074 mixedSigns074 mixed_map_data_code074

theorem mixed_signs_code074 : directData.mixedMaps[74]!.signs = mixedSigns074 :=
  map_signs_of_tuple _ 3 mixedNumbers074 mixedSigns074 mixed_map_data_code074

theorem mixed_dimension_code074 :
    ((mixedCoordinates directData).gram 74).dimension = 18 :=
  mixed_dimension_of_queries directData 74 3 18
    mixed_representative_code074 mixed_gram_dimension003

theorem mixed_shape_code074 :
    directData.mixedMaps[74]!.representative < 5 ∧
      directData.mixedMaps[74]!.signs.size = directData.mixedMaps[74]!.pairNumbers.size ∧
      directData.mixedMaps[74]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 74).dimension := by
  apply mixed_shape_of_queries directData 74 3 18
    mixed_representative_code074 (by decide)
  · rw [mixed_signs_code074]
    decide
  · rw [mixed_numbers_code074]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
