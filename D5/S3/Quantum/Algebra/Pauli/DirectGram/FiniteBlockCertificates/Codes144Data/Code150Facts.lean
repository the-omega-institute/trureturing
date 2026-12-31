/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code150Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code150 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code150Facts.holo_dimension_code150
   digest: Exact holo_dimension_code150 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers150 : Array Nat := #[505, 1144, 1190]
def holoSigns150 : Array Int := #[1, 1, 1]

theorem holo_map_data_code150 :
    (directData.holoMaps[150]!.representative,
      directData.holoMaps[150]!.pairNumbers,
      directData.holoMaps[150]!.signs) =
        (4,holoNumbers150,holoSigns150) := by
  exact projection_of_list_query directData.holoMaps 150
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers150,holoSigns150) (by decide +kernel)

theorem holo_representative_code150 : directData.holoMaps[150]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers150 holoSigns150 holo_map_data_code150

theorem holo_numbers_code150 : directData.holoMaps[150]!.pairNumbers = holoNumbers150 :=
  map_numbers_of_tuple _ 4 holoNumbers150 holoSigns150 holo_map_data_code150

theorem holo_signs_code150 : directData.holoMaps[150]!.signs = holoSigns150 :=
  map_signs_of_tuple _ 4 holoNumbers150 holoSigns150 holo_map_data_code150

theorem holo_dimension_code150 :
    ((holoCoordinates directData).gram 150).dimension = 3 :=
  holo_dimension_of_queries directData 150 4 3
    holo_representative_code150 holo_gram_dimension004

theorem holo_shape_code150 :
    directData.holoMaps[150]!.representative < 5 ∧
      directData.holoMaps[150]!.signs.size = directData.holoMaps[150]!.pairNumbers.size ∧
      directData.holoMaps[150]!.pairNumbers.size =
        ((holoCoordinates directData).gram 150).dimension := by
  apply holo_shape_of_queries directData 150 4 3
    holo_representative_code150 (by decide)
  · rw [holo_signs_code150]
    decide
  · rw [holo_numbers_code150]
    decide
  · exact holo_gram_dimension004

def mixedNumbers150 : Array Nat := #[533, 1334, 1400, 4040, 4106, 4295]
def mixedSigns150 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code150 :
    (directData.mixedMaps[150]!.representative,
      directData.mixedMaps[150]!.pairNumbers,
      directData.mixedMaps[150]!.signs) =
        (4,mixedNumbers150,mixedSigns150) := by
  exact projection_of_list_query directData.mixedMaps 150
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers150,mixedSigns150) (by decide +kernel)

theorem mixed_representative_code150 : directData.mixedMaps[150]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers150 mixedSigns150 mixed_map_data_code150

theorem mixed_numbers_code150 : directData.mixedMaps[150]!.pairNumbers = mixedNumbers150 :=
  map_numbers_of_tuple _ 4 mixedNumbers150 mixedSigns150 mixed_map_data_code150

theorem mixed_signs_code150 : directData.mixedMaps[150]!.signs = mixedSigns150 :=
  map_signs_of_tuple _ 4 mixedNumbers150 mixedSigns150 mixed_map_data_code150

theorem mixed_dimension_code150 :
    ((mixedCoordinates directData).gram 150).dimension = 6 :=
  mixed_dimension_of_queries directData 150 4 6
    mixed_representative_code150 mixed_gram_dimension004

theorem mixed_shape_code150 :
    directData.mixedMaps[150]!.representative < 5 ∧
      directData.mixedMaps[150]!.signs.size = directData.mixedMaps[150]!.pairNumbers.size ∧
      directData.mixedMaps[150]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 150).dimension := by
  apply mixed_shape_of_queries directData 150 4 6
    mixed_representative_code150 (by decide)
  · rw [mixed_signs_code150]
    decide
  · rw [mixed_numbers_code150]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
