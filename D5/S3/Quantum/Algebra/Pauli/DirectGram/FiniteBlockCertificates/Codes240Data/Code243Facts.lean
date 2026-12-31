/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code243Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code243 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code243Facts.holo_dimension_code243
   digest: Exact holo_dimension_code243 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers243 : Array Nat := #[940, 1444, 1558]
def holoSigns243 : Array Int := #[1, 1, 1]

theorem holo_map_data_code243 :
    (directData.holoMaps[243]!.representative,
      directData.holoMaps[243]!.pairNumbers,
      directData.holoMaps[243]!.signs) =
        (4,holoNumbers243,holoSigns243) := by
  exact projection_of_list_query directData.holoMaps 243
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers243,holoSigns243) (by decide +kernel)

theorem holo_representative_code243 : directData.holoMaps[243]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers243 holoSigns243 holo_map_data_code243

theorem holo_numbers_code243 : directData.holoMaps[243]!.pairNumbers = holoNumbers243 :=
  map_numbers_of_tuple _ 4 holoNumbers243 holoSigns243 holo_map_data_code243

theorem holo_signs_code243 : directData.holoMaps[243]!.signs = holoSigns243 :=
  map_signs_of_tuple _ 4 holoNumbers243 holoSigns243 holo_map_data_code243

theorem holo_dimension_code243 :
    ((holoCoordinates directData).gram 243).dimension = 3 :=
  holo_dimension_of_queries directData 243 4 3
    holo_representative_code243 holo_gram_dimension004

theorem holo_shape_code243 :
    directData.holoMaps[243]!.representative < 5 ∧
      directData.holoMaps[243]!.signs.size = directData.holoMaps[243]!.pairNumbers.size ∧
      directData.holoMaps[243]!.pairNumbers.size =
        ((holoCoordinates directData).gram 243).dimension := by
  apply holo_shape_of_queries directData 243 4 3
    holo_representative_code243 (by decide)
  · rw [holo_signs_code243]
    decide
  · rw [holo_numbers_code243]
    decide
  · exact holo_gram_dimension004

def mixedNumbers243 : Array Nat := #[1060, 1795, 1993, 3379, 3577, 3700]
def mixedSigns243 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code243 :
    (directData.mixedMaps[243]!.representative,
      directData.mixedMaps[243]!.pairNumbers,
      directData.mixedMaps[243]!.signs) =
        (4,mixedNumbers243,mixedSigns243) := by
  exact projection_of_list_query directData.mixedMaps 243
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers243,mixedSigns243) (by decide +kernel)

theorem mixed_representative_code243 : directData.mixedMaps[243]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers243 mixedSigns243 mixed_map_data_code243

theorem mixed_numbers_code243 : directData.mixedMaps[243]!.pairNumbers = mixedNumbers243 :=
  map_numbers_of_tuple _ 4 mixedNumbers243 mixedSigns243 mixed_map_data_code243

theorem mixed_signs_code243 : directData.mixedMaps[243]!.signs = mixedSigns243 :=
  map_signs_of_tuple _ 4 mixedNumbers243 mixedSigns243 mixed_map_data_code243

theorem mixed_dimension_code243 :
    ((mixedCoordinates directData).gram 243).dimension = 6 :=
  mixed_dimension_of_queries directData 243 4 6
    mixed_representative_code243 mixed_gram_dimension004

theorem mixed_shape_code243 :
    directData.mixedMaps[243]!.representative < 5 ∧
      directData.mixedMaps[243]!.signs.size = directData.mixedMaps[243]!.pairNumbers.size ∧
      directData.mixedMaps[243]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 243).dimension := by
  apply mixed_shape_of_queries directData 243 4 6
    mixed_representative_code243 (by decide)
  · rw [mixed_signs_code243]
    decide
  · rw [mixed_numbers_code243]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
