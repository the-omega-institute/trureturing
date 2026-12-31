/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code047Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code047 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code047Facts.holo_dimension_code047
   digest: Exact holo_dimension_code047 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers047 : Array Nat := #[365, 1349, 1469]
def holoSigns047 : Array Int := #[1, 1, 1]

theorem holo_map_data_code047 :
    (directData.holoMaps[47]!.representative,
      directData.holoMaps[47]!.pairNumbers,
      directData.holoMaps[47]!.signs) =
        (4,holoNumbers047,holoSigns047) := by
  exact projection_of_list_query directData.holoMaps 47
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers047,holoSigns047) (by decide +kernel)

theorem holo_representative_code047 : directData.holoMaps[47]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers047 holoSigns047 holo_map_data_code047

theorem holo_numbers_code047 : directData.holoMaps[47]!.pairNumbers = holoNumbers047 :=
  map_numbers_of_tuple _ 4 holoNumbers047 holoSigns047 holo_map_data_code047

theorem holo_signs_code047 : directData.holoMaps[47]!.signs = holoSigns047 :=
  map_signs_of_tuple _ 4 holoNumbers047 holoSigns047 holo_map_data_code047

theorem holo_dimension_code047 :
    ((holoCoordinates directData).gram 47).dimension = 3 :=
  holo_dimension_of_queries directData 47 4 3
    holo_representative_code047 holo_gram_dimension004

theorem holo_shape_code047 :
    directData.holoMaps[47]!.representative < 5 ∧
      directData.holoMaps[47]!.signs.size = directData.holoMaps[47]!.pairNumbers.size ∧
      directData.holoMaps[47]!.pairNumbers.size =
        ((holoCoordinates directData).gram 47).dimension := by
  apply holo_shape_of_queries directData 47 4 3
    holo_representative_code047 (by decide)
  · rw [holo_signs_code047]
    decide
  · rw [holo_numbers_code047]
    decide
  · exact holo_gram_dimension004

def mixedNumbers047 : Array Nat := #[380, 1649, 1847, 2573, 2771, 3020]
def mixedSigns047 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code047 :
    (directData.mixedMaps[47]!.representative,
      directData.mixedMaps[47]!.pairNumbers,
      directData.mixedMaps[47]!.signs) =
        (4,mixedNumbers047,mixedSigns047) := by
  exact projection_of_list_query directData.mixedMaps 47
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers047,mixedSigns047) (by decide +kernel)

theorem mixed_representative_code047 : directData.mixedMaps[47]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers047 mixedSigns047 mixed_map_data_code047

theorem mixed_numbers_code047 : directData.mixedMaps[47]!.pairNumbers = mixedNumbers047 :=
  map_numbers_of_tuple _ 4 mixedNumbers047 mixedSigns047 mixed_map_data_code047

theorem mixed_signs_code047 : directData.mixedMaps[47]!.signs = mixedSigns047 :=
  map_signs_of_tuple _ 4 mixedNumbers047 mixedSigns047 mixed_map_data_code047

theorem mixed_dimension_code047 :
    ((mixedCoordinates directData).gram 47).dimension = 6 :=
  mixed_dimension_of_queries directData 47 4 6
    mixed_representative_code047 mixed_gram_dimension004

theorem mixed_shape_code047 :
    directData.mixedMaps[47]!.representative < 5 ∧
      directData.mixedMaps[47]!.signs.size = directData.mixedMaps[47]!.pairNumbers.size ∧
      directData.mixedMaps[47]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 47).dimension := by
  apply mixed_shape_of_queries directData 47 4 6
    mixed_representative_code047 (by decide)
  · rw [mixed_signs_code047]
    decide
  · rw [mixed_numbers_code047]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
