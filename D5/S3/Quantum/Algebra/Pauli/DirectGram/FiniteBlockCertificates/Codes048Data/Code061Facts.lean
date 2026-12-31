/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code061Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code061 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code061Facts.holo_dimension_code061
   digest: Exact holo_dimension_code061 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers061 : Array Nat := #[376, 1632, 1731]
def holoSigns061 : Array Int := #[1, 1, 1]

theorem holo_map_data_code061 :
    (directData.holoMaps[61]!.representative,
      directData.holoMaps[61]!.pairNumbers,
      directData.holoMaps[61]!.signs) =
        (4,holoNumbers061,holoSigns061) := by
  exact projection_of_list_query directData.holoMaps 61
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers061,holoSigns061) (by decide +kernel)

theorem holo_representative_code061 : directData.holoMaps[61]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers061 holoSigns061 holo_map_data_code061

theorem holo_numbers_code061 : directData.holoMaps[61]!.pairNumbers = holoNumbers061 :=
  map_numbers_of_tuple _ 4 holoNumbers061 holoSigns061 holo_map_data_code061

theorem holo_signs_code061 : directData.holoMaps[61]!.signs = holoSigns061 :=
  map_signs_of_tuple _ 4 holoNumbers061 holoSigns061 holo_map_data_code061

theorem holo_dimension_code061 :
    ((holoCoordinates directData).gram 61).dimension = 3 :=
  holo_dimension_of_queries directData 61 4 3
    holo_representative_code061 holo_gram_dimension004

theorem holo_shape_code061 :
    directData.holoMaps[61]!.representative < 5 ∧
      directData.holoMaps[61]!.signs.size = directData.holoMaps[61]!.pairNumbers.size ∧
      directData.holoMaps[61]!.pairNumbers.size =
        ((holoCoordinates directData).gram 61).dimension := by
  apply holo_shape_of_queries directData 61 4 3
    holo_representative_code061 (by decide)
  · rw [holo_signs_code061]
    decide
  · rw [holo_numbers_code061]
    decide
  · exact holo_gram_dimension004

def mixedNumbers061 : Array Nat := #[391, 2128, 2326, 3250, 3448, 3757]
def mixedSigns061 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code061 :
    (directData.mixedMaps[61]!.representative,
      directData.mixedMaps[61]!.pairNumbers,
      directData.mixedMaps[61]!.signs) =
        (4,mixedNumbers061,mixedSigns061) := by
  exact projection_of_list_query directData.mixedMaps 61
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers061,mixedSigns061) (by decide +kernel)

theorem mixed_representative_code061 : directData.mixedMaps[61]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers061 mixedSigns061 mixed_map_data_code061

theorem mixed_numbers_code061 : directData.mixedMaps[61]!.pairNumbers = mixedNumbers061 :=
  map_numbers_of_tuple _ 4 mixedNumbers061 mixedSigns061 mixed_map_data_code061

theorem mixed_signs_code061 : directData.mixedMaps[61]!.signs = mixedSigns061 :=
  map_signs_of_tuple _ 4 mixedNumbers061 mixedSigns061 mixed_map_data_code061

theorem mixed_dimension_code061 :
    ((mixedCoordinates directData).gram 61).dimension = 6 :=
  mixed_dimension_of_queries directData 61 4 6
    mixed_representative_code061 mixed_gram_dimension004

theorem mixed_shape_code061 :
    directData.mixedMaps[61]!.representative < 5 ∧
      directData.mixedMaps[61]!.signs.size = directData.mixedMaps[61]!.pairNumbers.size ∧
      directData.mixedMaps[61]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 61).dimension := by
  apply mixed_shape_of_queries directData 61 4 6
    mixed_representative_code061 (by decide)
  · rw [mixed_signs_code061]
    decide
  · rw [mixed_numbers_code061]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
