/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code143Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code143 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code143Facts.holo_dimension_code143
   digest: Exact holo_dimension_code143 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers143 : Array Nat := #[425, 1076, 1169]
def holoSigns143 : Array Int := #[1, 1, 1]

theorem holo_map_data_code143 :
    (directData.holoMaps[143]!.representative,
      directData.holoMaps[143]!.pairNumbers,
      directData.holoMaps[143]!.signs) =
        (4,holoNumbers143,holoSigns143) := by
  exact projection_of_list_query directData.holoMaps 143
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers143,holoSigns143) (by decide +kernel)

theorem holo_representative_code143 : directData.holoMaps[143]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers143 holoSigns143 holo_map_data_code143

theorem holo_numbers_code143 : directData.holoMaps[143]!.pairNumbers = holoNumbers143 :=
  map_numbers_of_tuple _ 4 holoNumbers143 holoSigns143 holo_map_data_code143

theorem holo_signs_code143 : directData.holoMaps[143]!.signs = holoSigns143 :=
  map_signs_of_tuple _ 4 holoNumbers143 holoSigns143 holo_map_data_code143

theorem holo_dimension_code143 :
    ((holoCoordinates directData).gram 143).dimension = 3 :=
  holo_dimension_of_queries directData 143 4 3
    holo_representative_code143 holo_gram_dimension004

theorem holo_shape_code143 :
    directData.holoMaps[143]!.representative < 5 ∧
      directData.holoMaps[143]!.signs.size = directData.holoMaps[143]!.pairNumbers.size ∧
      directData.holoMaps[143]!.pairNumbers.size =
        ((holoCoordinates directData).gram 143).dimension := by
  apply holo_shape_of_queries directData 143 4 3
    holo_representative_code143 (by decide)
  · rw [holo_signs_code143]
    decide
  · rw [holo_numbers_code143]
    decide
  · exact holo_gram_dimension004

def mixedNumbers143 : Array Nat := #[446, 1247, 1379, 2633, 2765, 2954]
def mixedSigns143 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code143 :
    (directData.mixedMaps[143]!.representative,
      directData.mixedMaps[143]!.pairNumbers,
      directData.mixedMaps[143]!.signs) =
        (4,mixedNumbers143,mixedSigns143) := by
  exact projection_of_list_query directData.mixedMaps 143
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers143,mixedSigns143) (by decide +kernel)

theorem mixed_representative_code143 : directData.mixedMaps[143]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers143 mixedSigns143 mixed_map_data_code143

theorem mixed_numbers_code143 : directData.mixedMaps[143]!.pairNumbers = mixedNumbers143 :=
  map_numbers_of_tuple _ 4 mixedNumbers143 mixedSigns143 mixed_map_data_code143

theorem mixed_signs_code143 : directData.mixedMaps[143]!.signs = mixedSigns143 :=
  map_signs_of_tuple _ 4 mixedNumbers143 mixedSigns143 mixed_map_data_code143

theorem mixed_dimension_code143 :
    ((mixedCoordinates directData).gram 143).dimension = 6 :=
  mixed_dimension_of_queries directData 143 4 6
    mixed_representative_code143 mixed_gram_dimension004

theorem mixed_shape_code143 :
    directData.mixedMaps[143]!.representative < 5 ∧
      directData.mixedMaps[143]!.signs.size = directData.mixedMaps[143]!.pairNumbers.size ∧
      directData.mixedMaps[143]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 143).dimension := by
  apply mixed_shape_of_queries directData 143 4 6
    mixed_representative_code143 (by decide)
  · rw [mixed_signs_code143]
    decide
  · rw [mixed_numbers_code143]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
