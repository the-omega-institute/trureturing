/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code222Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code222 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code222Facts.holo_dimension_code222
   digest: Exact holo_dimension_code222 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers222 : Array Nat := #[679, 1097, 1235]
def holoSigns222 : Array Int := #[1, 1, 1]

theorem holo_map_data_code222 :
    (directData.holoMaps[222]!.representative,
      directData.holoMaps[222]!.pairNumbers,
      directData.holoMaps[222]!.signs) =
        (4,holoNumbers222,holoSigns222) := by
  exact projection_of_list_query directData.holoMaps 222
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers222,holoSigns222) (by decide +kernel)

theorem holo_representative_code222 : directData.holoMaps[222]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers222 holoSigns222 holo_map_data_code222

theorem holo_numbers_code222 : directData.holoMaps[222]!.pairNumbers = holoNumbers222 :=
  map_numbers_of_tuple _ 4 holoNumbers222 holoSigns222 holo_map_data_code222

theorem holo_signs_code222 : directData.holoMaps[222]!.signs = holoSigns222 :=
  map_signs_of_tuple _ 4 holoNumbers222 holoSigns222 holo_map_data_code222

theorem holo_dimension_code222 :
    ((holoCoordinates directData).gram 222).dimension = 3 :=
  holo_dimension_of_queries directData 222 4 3
    holo_representative_code222 holo_gram_dimension004

theorem holo_shape_code222 :
    directData.holoMaps[222]!.representative < 5 ∧
      directData.holoMaps[222]!.signs.size = directData.holoMaps[222]!.pairNumbers.size ∧
      directData.holoMaps[222]!.pairNumbers.size =
        ((holoCoordinates directData).gram 222).dimension := by
  apply holo_shape_of_queries directData 222 4 3
    holo_representative_code222 (by decide)
  · rw [holo_signs_code222]
    decide
  · rw [holo_numbers_code222]
    decide
  · exact holo_gram_dimension004

def mixedNumbers222 : Array Nat := #[734, 1268, 1466, 3974, 4172, 4298]
def mixedSigns222 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code222 :
    (directData.mixedMaps[222]!.representative,
      directData.mixedMaps[222]!.pairNumbers,
      directData.mixedMaps[222]!.signs) =
        (4,mixedNumbers222,mixedSigns222) := by
  exact projection_of_list_query directData.mixedMaps 222
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers222,mixedSigns222) (by decide +kernel)

theorem mixed_representative_code222 : directData.mixedMaps[222]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers222 mixedSigns222 mixed_map_data_code222

theorem mixed_numbers_code222 : directData.mixedMaps[222]!.pairNumbers = mixedNumbers222 :=
  map_numbers_of_tuple _ 4 mixedNumbers222 mixedSigns222 mixed_map_data_code222

theorem mixed_signs_code222 : directData.mixedMaps[222]!.signs = mixedSigns222 :=
  map_signs_of_tuple _ 4 mixedNumbers222 mixedSigns222 mixed_map_data_code222

theorem mixed_dimension_code222 :
    ((mixedCoordinates directData).gram 222).dimension = 6 :=
  mixed_dimension_of_queries directData 222 4 6
    mixed_representative_code222 mixed_gram_dimension004

theorem mixed_shape_code222 :
    directData.mixedMaps[222]!.representative < 5 ∧
      directData.mixedMaps[222]!.signs.size = directData.mixedMaps[222]!.pairNumbers.size ∧
      directData.mixedMaps[222]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 222).dimension := by
  apply mixed_shape_of_queries directData 222 4 6
    mixed_representative_code222 (by decide)
  · rw [mixed_signs_code222]
    decide
  · rw [mixed_numbers_code222]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
