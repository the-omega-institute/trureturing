/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code118Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code118 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code118Facts.holo_dimension_code118
   digest: Exact holo_dimension_code118 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers118 : Array Nat := #[565, 1327, 1527, 1494, 1569, 1242, 1779, 2032, 1966]
def holoSigns118 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code118 :
    (directData.holoMaps[118]!.representative,
      directData.holoMaps[118]!.pairNumbers,
      directData.holoMaps[118]!.signs) =
        (3,holoNumbers118,holoSigns118) := by
  exact projection_of_list_query directData.holoMaps 118
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers118,holoSigns118) (by decide +kernel)

theorem holo_representative_code118 : directData.holoMaps[118]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers118 holoSigns118 holo_map_data_code118

theorem holo_numbers_code118 : directData.holoMaps[118]!.pairNumbers = holoNumbers118 :=
  map_numbers_of_tuple _ 3 holoNumbers118 holoSigns118 holo_map_data_code118

theorem holo_signs_code118 : directData.holoMaps[118]!.signs = holoSigns118 :=
  map_signs_of_tuple _ 3 holoNumbers118 holoSigns118 holo_map_data_code118

theorem holo_dimension_code118 :
    ((holoCoordinates directData).gram 118).dimension = 9 :=
  holo_dimension_of_queries directData 118 3 9
    holo_representative_code118 holo_gram_dimension003

theorem holo_shape_code118 :
    directData.holoMaps[118]!.representative < 5 ∧
      directData.holoMaps[118]!.signs.size = directData.holoMaps[118]!.pairNumbers.size ∧
      directData.holoMaps[118]!.pairNumbers.size =
        ((holoCoordinates directData).gram 118).dimension := by
  apply holo_shape_of_queries directData 118 3 9
    holo_representative_code118 (by decide)
  · rw [holo_signs_code118]
    decide
  · rw [holo_numbers_code118]
    decide
  · exact holo_gram_dimension003

def mixedNumbers118 : Array Nat := #[601, 1603, 1933, 1872, 2004, 1473, 2409, 3847, 4177, 4116, 4248, 4363, 4323, 4443, 3529, 3727, 2869, 3067]
def mixedSigns118 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code118 :
    (directData.mixedMaps[118]!.representative,
      directData.mixedMaps[118]!.pairNumbers,
      directData.mixedMaps[118]!.signs) =
        (3,mixedNumbers118,mixedSigns118) := by
  exact projection_of_list_query directData.mixedMaps 118
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers118,mixedSigns118) (by decide +kernel)

theorem mixed_representative_code118 : directData.mixedMaps[118]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers118 mixedSigns118 mixed_map_data_code118

theorem mixed_numbers_code118 : directData.mixedMaps[118]!.pairNumbers = mixedNumbers118 :=
  map_numbers_of_tuple _ 3 mixedNumbers118 mixedSigns118 mixed_map_data_code118

theorem mixed_signs_code118 : directData.mixedMaps[118]!.signs = mixedSigns118 :=
  map_signs_of_tuple _ 3 mixedNumbers118 mixedSigns118 mixed_map_data_code118

theorem mixed_dimension_code118 :
    ((mixedCoordinates directData).gram 118).dimension = 18 :=
  mixed_dimension_of_queries directData 118 3 18
    mixed_representative_code118 mixed_gram_dimension003

theorem mixed_shape_code118 :
    directData.mixedMaps[118]!.representative < 5 ∧
      directData.mixedMaps[118]!.signs.size = directData.mixedMaps[118]!.pairNumbers.size ∧
      directData.mixedMaps[118]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 118).dimension := by
  apply mixed_shape_of_queries directData 118 3 18
    mixed_representative_code118 (by decide)
  · rw [mixed_signs_code118]
    decide
  · rw [mixed_numbers_code118]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
