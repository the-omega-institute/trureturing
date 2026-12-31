/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code240Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code240 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code240Facts.holo_dimension_code240
   digest: Exact holo_dimension_code240 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers240 : Array Nat := #[951, 1713, 1806]
def holoSigns240 : Array Int := #[1, 1, 1]

theorem holo_map_data_code240 :
    (directData.holoMaps[240]!.representative,
      directData.holoMaps[240]!.pairNumbers,
      directData.holoMaps[240]!.signs) =
        (4,holoNumbers240,holoSigns240) := by
  exact projection_of_list_query directData.holoMaps 240
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers240,holoSigns240) (by decide +kernel)

theorem holo_representative_code240 : directData.holoMaps[240]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers240 holoSigns240 holo_map_data_code240

theorem holo_numbers_code240 : directData.holoMaps[240]!.pairNumbers = holoNumbers240 :=
  map_numbers_of_tuple _ 4 holoNumbers240 holoSigns240 holo_map_data_code240

theorem holo_signs_code240 : directData.holoMaps[240]!.signs = holoSigns240 :=
  map_signs_of_tuple _ 4 holoNumbers240 holoSigns240 holo_map_data_code240

theorem holo_dimension_code240 :
    ((holoCoordinates directData).gram 240).dimension = 3 :=
  holo_dimension_of_queries directData 240 4 3
    holo_representative_code240 holo_gram_dimension004

theorem holo_shape_code240 :
    directData.holoMaps[240]!.representative < 5 ∧
      directData.holoMaps[240]!.signs.size = directData.holoMaps[240]!.pairNumbers.size ∧
      directData.holoMaps[240]!.pairNumbers.size =
        ((holoCoordinates directData).gram 240).dimension := by
  apply holo_shape_of_queries directData 240 4 3
    holo_representative_code240 (by decide)
  · rw [holo_signs_code240]
    decide
  · rw [holo_numbers_code240]
    decide
  · exact holo_gram_dimension004

def mixedNumbers240 : Array Nat := #[1071, 2274, 2472, 4056, 4254, 4437]
def mixedSigns240 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code240 :
    (directData.mixedMaps[240]!.representative,
      directData.mixedMaps[240]!.pairNumbers,
      directData.mixedMaps[240]!.signs) =
        (4,mixedNumbers240,mixedSigns240) := by
  exact projection_of_list_query directData.mixedMaps 240
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers240,mixedSigns240) (by decide +kernel)

theorem mixed_representative_code240 : directData.mixedMaps[240]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers240 mixedSigns240 mixed_map_data_code240

theorem mixed_numbers_code240 : directData.mixedMaps[240]!.pairNumbers = mixedNumbers240 :=
  map_numbers_of_tuple _ 4 mixedNumbers240 mixedSigns240 mixed_map_data_code240

theorem mixed_signs_code240 : directData.mixedMaps[240]!.signs = mixedSigns240 :=
  map_signs_of_tuple _ 4 mixedNumbers240 mixedSigns240 mixed_map_data_code240

theorem mixed_dimension_code240 :
    ((mixedCoordinates directData).gram 240).dimension = 6 :=
  mixed_dimension_of_queries directData 240 4 6
    mixed_representative_code240 mixed_gram_dimension004

theorem mixed_shape_code240 :
    directData.mixedMaps[240]!.representative < 5 ∧
      directData.mixedMaps[240]!.signs.size = directData.mixedMaps[240]!.pairNumbers.size ∧
      directData.mixedMaps[240]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 240).dimension := by
  apply mixed_shape_of_queries directData 240 4 6
    mixed_representative_code240 (by decide)
  · rw [mixed_signs_code240]
    decide
  · rw [mixed_numbers_code240]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
