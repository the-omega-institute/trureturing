/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code248Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code248 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code248Facts.holo_dimension_code248
   digest: Exact holo_dimension_code248 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers248 : Array Nat := #[899, 1679, 1805]
def holoSigns248 : Array Int := #[1, 1, 1]

theorem holo_map_data_code248 :
    (directData.holoMaps[248]!.representative,
      directData.holoMaps[248]!.pairNumbers,
      directData.holoMaps[248]!.signs) =
        (4,holoNumbers248,holoSigns248) := by
  exact projection_of_list_query directData.holoMaps 248
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers248,holoSigns248) (by decide +kernel)

theorem holo_representative_code248 : directData.holoMaps[248]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers248 holoSigns248 holo_map_data_code248

theorem holo_numbers_code248 : directData.holoMaps[248]!.pairNumbers = holoNumbers248 :=
  map_numbers_of_tuple _ 4 holoNumbers248 holoSigns248 holo_map_data_code248

theorem holo_signs_code248 : directData.holoMaps[248]!.signs = holoSigns248 :=
  map_signs_of_tuple _ 4 holoNumbers248 holoSigns248 holo_map_data_code248

theorem holo_dimension_code248 :
    ((holoCoordinates directData).gram 248).dimension = 3 :=
  holo_dimension_of_queries directData 248 4 3
    holo_representative_code248 holo_gram_dimension004

theorem holo_shape_code248 :
    directData.holoMaps[248]!.representative < 5 ∧
      directData.holoMaps[248]!.signs.size = directData.holoMaps[248]!.pairNumbers.size ∧
      directData.holoMaps[248]!.pairNumbers.size =
        ((holoCoordinates directData).gram 248).dimension := by
  apply holo_shape_of_queries directData 248 4 3
    holo_representative_code248 (by decide)
  · rw [holo_signs_code248]
    decide
  · rw [holo_numbers_code248]
    decide
  · exact holo_gram_dimension004

def mixedNumbers248 : Array Nat := #[1004, 2207, 2471, 3989, 4253, 4436]
def mixedSigns248 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code248 :
    (directData.mixedMaps[248]!.representative,
      directData.mixedMaps[248]!.pairNumbers,
      directData.mixedMaps[248]!.signs) =
        (4,mixedNumbers248,mixedSigns248) := by
  exact projection_of_list_query directData.mixedMaps 248
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers248,mixedSigns248) (by decide +kernel)

theorem mixed_representative_code248 : directData.mixedMaps[248]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers248 mixedSigns248 mixed_map_data_code248

theorem mixed_numbers_code248 : directData.mixedMaps[248]!.pairNumbers = mixedNumbers248 :=
  map_numbers_of_tuple _ 4 mixedNumbers248 mixedSigns248 mixed_map_data_code248

theorem mixed_signs_code248 : directData.mixedMaps[248]!.signs = mixedSigns248 :=
  map_signs_of_tuple _ 4 mixedNumbers248 mixedSigns248 mixed_map_data_code248

theorem mixed_dimension_code248 :
    ((mixedCoordinates directData).gram 248).dimension = 6 :=
  mixed_dimension_of_queries directData 248 4 6
    mixed_representative_code248 mixed_gram_dimension004

theorem mixed_shape_code248 :
    directData.mixedMaps[248]!.representative < 5 ∧
      directData.mixedMaps[248]!.signs.size = directData.mixedMaps[248]!.pairNumbers.size ∧
      directData.mixedMaps[248]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 248).dimension := by
  apply mixed_shape_of_queries directData 248 4 6
    mixed_representative_code248 (by decide)
  · rw [mixed_signs_code248]
    decide
  · rw [mixed_numbers_code248]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
