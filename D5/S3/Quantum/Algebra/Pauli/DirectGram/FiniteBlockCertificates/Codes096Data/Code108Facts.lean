/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code108Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code108 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code108Facts.holo_dimension_code108
   digest: Exact holo_dimension_code108 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers108 : Array Nat := #[101, 531, 588, 648, 703, 356, 814, 1200, 1014]
def holoSigns108 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code108 :
    (directData.holoMaps[108]!.representative,
      directData.holoMaps[108]!.pairNumbers,
      directData.holoMaps[108]!.signs) =
        (3,holoNumbers108,holoSigns108) := by
  exact projection_of_list_query directData.holoMaps 108
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers108,holoSigns108) (by decide +kernel)

theorem holo_representative_code108 : directData.holoMaps[108]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers108 holoSigns108 holo_map_data_code108

theorem holo_numbers_code108 : directData.holoMaps[108]!.pairNumbers = holoNumbers108 :=
  map_numbers_of_tuple _ 3 holoNumbers108 holoSigns108 holo_map_data_code108

theorem holo_signs_code108 : directData.holoMaps[108]!.signs = holoSigns108 :=
  map_signs_of_tuple _ 3 holoNumbers108 holoSigns108 holo_map_data_code108

theorem holo_dimension_code108 :
    ((holoCoordinates directData).gram 108).dimension = 9 :=
  holo_dimension_of_queries directData 108 3 9
    holo_representative_code108 holo_gram_dimension003

theorem holo_shape_code108 :
    directData.holoMaps[108]!.representative < 5 ∧
      directData.holoMaps[108]!.signs.size = directData.holoMaps[108]!.pairNumbers.size ∧
      directData.holoMaps[108]!.pairNumbers.size =
        ((holoCoordinates directData).gram 108).dimension := by
  apply holo_shape_of_queries directData 108 3 9
    holo_representative_code108 (by decide)
  · rw [holo_signs_code108]
    decide
  · rw [holo_numbers_code108]
    decide
  · exact holo_gram_dimension003

def mixedNumbers108 : Array Nat := #[102, 567, 633, 703, 769, 371, 905, 2019, 2085, 2155, 2221, 2346, 2291, 2417, 1629, 1893, 1167, 1431]
def mixedSigns108 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code108 :
    (directData.mixedMaps[108]!.representative,
      directData.mixedMaps[108]!.pairNumbers,
      directData.mixedMaps[108]!.signs) =
        (3,mixedNumbers108,mixedSigns108) := by
  exact projection_of_list_query directData.mixedMaps 108
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers108,mixedSigns108) (by decide +kernel)

theorem mixed_representative_code108 : directData.mixedMaps[108]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers108 mixedSigns108 mixed_map_data_code108

theorem mixed_numbers_code108 : directData.mixedMaps[108]!.pairNumbers = mixedNumbers108 :=
  map_numbers_of_tuple _ 3 mixedNumbers108 mixedSigns108 mixed_map_data_code108

theorem mixed_signs_code108 : directData.mixedMaps[108]!.signs = mixedSigns108 :=
  map_signs_of_tuple _ 3 mixedNumbers108 mixedSigns108 mixed_map_data_code108

theorem mixed_dimension_code108 :
    ((mixedCoordinates directData).gram 108).dimension = 18 :=
  mixed_dimension_of_queries directData 108 3 18
    mixed_representative_code108 mixed_gram_dimension003

theorem mixed_shape_code108 :
    directData.mixedMaps[108]!.representative < 5 ∧
      directData.mixedMaps[108]!.signs.size = directData.mixedMaps[108]!.pairNumbers.size ∧
      directData.mixedMaps[108]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 108).dimension := by
  apply mixed_shape_of_queries directData 108 3 18
    mixed_representative_code108 (by decide)
  · rw [mixed_signs_code108]
    decide
  · rw [mixed_numbers_code108]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
