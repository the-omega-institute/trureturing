/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code117Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code117 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code117Facts.holo_dimension_code117
   digest: Exact holo_dimension_code117 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers117 : Array Nat := #[556, 1597, 1762, 1736, 1797, 1524, 1231, 1977, 2063]
def holoSigns117 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code117 :
    (directData.holoMaps[117]!.representative,
      directData.holoMaps[117]!.pairNumbers,
      directData.holoMaps[117]!.signs) =
        (3,holoNumbers117,holoSigns117) := by
  exact projection_of_list_query directData.holoMaps 117
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers117,holoSigns117) (by decide +kernel)

theorem holo_representative_code117 : directData.holoMaps[117]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers117 holoSigns117 holo_map_data_code117

theorem holo_numbers_code117 : directData.holoMaps[117]!.pairNumbers = holoNumbers117 :=
  map_numbers_of_tuple _ 3 holoNumbers117 holoSigns117 holo_map_data_code117

theorem holo_signs_code117 : directData.holoMaps[117]!.signs = holoSigns117 :=
  map_signs_of_tuple _ 3 holoNumbers117 holoSigns117 holo_map_data_code117

theorem holo_dimension_code117 :
    ((holoCoordinates directData).gram 117).dimension = 9 :=
  holo_dimension_of_queries directData 117 3 9
    holo_representative_code117 holo_gram_dimension003

theorem holo_shape_code117 :
    directData.holoMaps[117]!.representative < 5 ∧
      directData.holoMaps[117]!.signs.size = directData.holoMaps[117]!.pairNumbers.size ∧
      directData.holoMaps[117]!.pairNumbers.size =
        ((holoCoordinates directData).gram 117).dimension := by
  apply holo_shape_of_queries directData 117 3 9
    holo_representative_code117 (by decide)
  · rw [holo_signs_code117]
    decide
  · rw [holo_numbers_code117]
    decide
  · exact holo_gram_dimension003

def mixedNumbers117 : Array Nat := #[592, 2062, 2392, 2331, 2463, 1930, 1462, 3184, 3514, 3453, 3585, 3760, 3706, 3646, 2880, 3144, 4200, 4464]
def mixedSigns117 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code117 :
    (directData.mixedMaps[117]!.representative,
      directData.mixedMaps[117]!.pairNumbers,
      directData.mixedMaps[117]!.signs) =
        (3,mixedNumbers117,mixedSigns117) := by
  exact projection_of_list_query directData.mixedMaps 117
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers117,mixedSigns117) (by decide +kernel)

theorem mixed_representative_code117 : directData.mixedMaps[117]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers117 mixedSigns117 mixed_map_data_code117

theorem mixed_numbers_code117 : directData.mixedMaps[117]!.pairNumbers = mixedNumbers117 :=
  map_numbers_of_tuple _ 3 mixedNumbers117 mixedSigns117 mixed_map_data_code117

theorem mixed_signs_code117 : directData.mixedMaps[117]!.signs = mixedSigns117 :=
  map_signs_of_tuple _ 3 mixedNumbers117 mixedSigns117 mixed_map_data_code117

theorem mixed_dimension_code117 :
    ((mixedCoordinates directData).gram 117).dimension = 18 :=
  mixed_dimension_of_queries directData 117 3 18
    mixed_representative_code117 mixed_gram_dimension003

theorem mixed_shape_code117 :
    directData.mixedMaps[117]!.representative < 5 ∧
      directData.mixedMaps[117]!.signs.size = directData.mixedMaps[117]!.pairNumbers.size ∧
      directData.mixedMaps[117]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 117).dimension := by
  apply mixed_shape_of_queries directData 117 3 18
    mixed_representative_code117 (by decide)
  · rw [mixed_signs_code117]
    decide
  · rw [mixed_numbers_code117]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
