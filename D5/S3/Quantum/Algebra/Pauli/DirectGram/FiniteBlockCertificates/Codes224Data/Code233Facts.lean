/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code233Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code233 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code233Facts.holo_dimension_code233
   digest: Exact holo_dimension_code233 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers233 : Array Nat := #[879, 1659, 1785]
def holoSigns233 : Array Int := #[1, 1, 1]

theorem holo_map_data_code233 :
    (directData.holoMaps[233]!.representative,
      directData.holoMaps[233]!.pairNumbers,
      directData.holoMaps[233]!.signs) =
        (4,holoNumbers233,holoSigns233) := by
  exact projection_of_list_query directData.holoMaps 233
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers233,holoSigns233) (by decide +kernel)

theorem holo_representative_code233 : directData.holoMaps[233]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers233 holoSigns233 holo_map_data_code233

theorem holo_numbers_code233 : directData.holoMaps[233]!.pairNumbers = holoNumbers233 :=
  map_numbers_of_tuple _ 4 holoNumbers233 holoSigns233 holo_map_data_code233

theorem holo_signs_code233 : directData.holoMaps[233]!.signs = holoSigns233 :=
  map_signs_of_tuple _ 4 holoNumbers233 holoSigns233 holo_map_data_code233

theorem holo_dimension_code233 :
    ((holoCoordinates directData).gram 233).dimension = 3 :=
  holo_dimension_of_queries directData 233 4 3
    holo_representative_code233 holo_gram_dimension004

theorem holo_shape_code233 :
    directData.holoMaps[233]!.representative < 5 ∧
      directData.holoMaps[233]!.signs.size = directData.holoMaps[233]!.pairNumbers.size ∧
      directData.holoMaps[233]!.pairNumbers.size =
        ((holoCoordinates directData).gram 233).dimension := by
  apply holo_shape_of_queries directData 233 4 3
    holo_representative_code233 (by decide)
  · rw [holo_signs_code233]
    decide
  · rw [holo_numbers_code233]
    decide
  · exact holo_gram_dimension004

def mixedNumbers233 : Array Nat := #[984, 2187, 2451, 2649, 2913, 3096]
def mixedSigns233 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code233 :
    (directData.mixedMaps[233]!.representative,
      directData.mixedMaps[233]!.pairNumbers,
      directData.mixedMaps[233]!.signs) =
        (4,mixedNumbers233,mixedSigns233) := by
  exact projection_of_list_query directData.mixedMaps 233
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers233,mixedSigns233) (by decide +kernel)

theorem mixed_representative_code233 : directData.mixedMaps[233]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers233 mixedSigns233 mixed_map_data_code233

theorem mixed_numbers_code233 : directData.mixedMaps[233]!.pairNumbers = mixedNumbers233 :=
  map_numbers_of_tuple _ 4 mixedNumbers233 mixedSigns233 mixed_map_data_code233

theorem mixed_signs_code233 : directData.mixedMaps[233]!.signs = mixedSigns233 :=
  map_signs_of_tuple _ 4 mixedNumbers233 mixedSigns233 mixed_map_data_code233

theorem mixed_dimension_code233 :
    ((mixedCoordinates directData).gram 233).dimension = 6 :=
  mixed_dimension_of_queries directData 233 4 6
    mixed_representative_code233 mixed_gram_dimension004

theorem mixed_shape_code233 :
    directData.mixedMaps[233]!.representative < 5 ∧
      directData.mixedMaps[233]!.signs.size = directData.mixedMaps[233]!.pairNumbers.size ∧
      directData.mixedMaps[233]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 233).dimension := by
  apply mixed_shape_of_queries directData 233 4 6
    mixed_representative_code233 (by decide)
  · rw [mixed_signs_code233]
    decide
  · rw [mixed_numbers_code233]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
