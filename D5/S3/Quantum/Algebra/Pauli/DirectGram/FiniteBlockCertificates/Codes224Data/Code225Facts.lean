/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code225Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code225 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code225Facts.holo_dimension_code225
   digest: Exact holo_dimension_code225 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers225 : Array Nat := #[931, 1693, 1786]
def holoSigns225 : Array Int := #[1, 1, 1]

theorem holo_map_data_code225 :
    (directData.holoMaps[225]!.representative,
      directData.holoMaps[225]!.pairNumbers,
      directData.holoMaps[225]!.signs) =
        (4,holoNumbers225,holoSigns225) := by
  exact projection_of_list_query directData.holoMaps 225
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers225,holoSigns225) (by decide +kernel)

theorem holo_representative_code225 : directData.holoMaps[225]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers225 holoSigns225 holo_map_data_code225

theorem holo_numbers_code225 : directData.holoMaps[225]!.pairNumbers = holoNumbers225 :=
  map_numbers_of_tuple _ 4 holoNumbers225 holoSigns225 holo_map_data_code225

theorem holo_signs_code225 : directData.holoMaps[225]!.signs = holoSigns225 :=
  map_signs_of_tuple _ 4 holoNumbers225 holoSigns225 holo_map_data_code225

theorem holo_dimension_code225 :
    ((holoCoordinates directData).gram 225).dimension = 3 :=
  holo_dimension_of_queries directData 225 4 3
    holo_representative_code225 holo_gram_dimension004

theorem holo_shape_code225 :
    directData.holoMaps[225]!.representative < 5 ∧
      directData.holoMaps[225]!.signs.size = directData.holoMaps[225]!.pairNumbers.size ∧
      directData.holoMaps[225]!.pairNumbers.size =
        ((holoCoordinates directData).gram 225).dimension := by
  apply holo_shape_of_queries directData 225 4 3
    holo_representative_code225 (by decide)
  · rw [holo_signs_code225]
    decide
  · rw [holo_numbers_code225]
    decide
  · exact holo_gram_dimension004

def mixedNumbers225 : Array Nat := #[1051, 2254, 2452, 2716, 2914, 3097]
def mixedSigns225 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code225 :
    (directData.mixedMaps[225]!.representative,
      directData.mixedMaps[225]!.pairNumbers,
      directData.mixedMaps[225]!.signs) =
        (4,mixedNumbers225,mixedSigns225) := by
  exact projection_of_list_query directData.mixedMaps 225
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers225,mixedSigns225) (by decide +kernel)

theorem mixed_representative_code225 : directData.mixedMaps[225]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers225 mixedSigns225 mixed_map_data_code225

theorem mixed_numbers_code225 : directData.mixedMaps[225]!.pairNumbers = mixedNumbers225 :=
  map_numbers_of_tuple _ 4 mixedNumbers225 mixedSigns225 mixed_map_data_code225

theorem mixed_signs_code225 : directData.mixedMaps[225]!.signs = mixedSigns225 :=
  map_signs_of_tuple _ 4 mixedNumbers225 mixedSigns225 mixed_map_data_code225

theorem mixed_dimension_code225 :
    ((mixedCoordinates directData).gram 225).dimension = 6 :=
  mixed_dimension_of_queries directData 225 4 6
    mixed_representative_code225 mixed_gram_dimension004

theorem mixed_shape_code225 :
    directData.mixedMaps[225]!.representative < 5 ∧
      directData.mixedMaps[225]!.signs.size = directData.mixedMaps[225]!.pairNumbers.size ∧
      directData.mixedMaps[225]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 225).dimension := by
  apply mixed_shape_of_queries directData 225 4 6
    mixed_representative_code225 (by decide)
  · rw [mixed_signs_code225]
    decide
  · rw [mixed_numbers_code225]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
