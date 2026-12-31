/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code199Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code199 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code199Facts.holo_dimension_code199
   digest: Exact holo_dimension_code199 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers199 : Array Nat := #[715, 1125, 1216]
def holoSigns199 : Array Int := #[1, 1, 1]

theorem holo_map_data_code199 :
    (directData.holoMaps[199]!.representative,
      directData.holoMaps[199]!.pairNumbers,
      directData.holoMaps[199]!.signs) =
        (4,holoNumbers199,holoSigns199) := by
  exact projection_of_list_query directData.holoMaps 199
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers199,holoSigns199) (by decide +kernel)

theorem holo_representative_code199 : directData.holoMaps[199]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers199 holoSigns199 holo_map_data_code199

theorem holo_numbers_code199 : directData.holoMaps[199]!.pairNumbers = holoNumbers199 :=
  map_numbers_of_tuple _ 4 holoNumbers199 holoSigns199 holo_map_data_code199

theorem holo_signs_code199 : directData.holoMaps[199]!.signs = holoSigns199 :=
  map_signs_of_tuple _ 4 holoNumbers199 holoSigns199 holo_map_data_code199

theorem holo_dimension_code199 :
    ((holoCoordinates directData).gram 199).dimension = 3 :=
  holo_dimension_of_queries directData 199 4 3
    holo_representative_code199 holo_gram_dimension004

theorem holo_shape_code199 :
    directData.holoMaps[199]!.representative < 5 ∧
      directData.holoMaps[199]!.signs.size = directData.holoMaps[199]!.pairNumbers.size ∧
      directData.holoMaps[199]!.pairNumbers.size =
        ((holoCoordinates directData).gram 199).dimension := by
  apply holo_shape_of_queries directData 199 4 3
    holo_representative_code199 (by decide)
  · rw [holo_signs_code199]
    decide
  · rw [holo_numbers_code199]
    decide
  · exact holo_gram_dimension004

def mixedNumbers199 : Array Nat := #[781, 1315, 1447, 2701, 2833, 2959]
def mixedSigns199 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code199 :
    (directData.mixedMaps[199]!.representative,
      directData.mixedMaps[199]!.pairNumbers,
      directData.mixedMaps[199]!.signs) =
        (4,mixedNumbers199,mixedSigns199) := by
  exact projection_of_list_query directData.mixedMaps 199
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers199,mixedSigns199) (by decide +kernel)

theorem mixed_representative_code199 : directData.mixedMaps[199]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers199 mixedSigns199 mixed_map_data_code199

theorem mixed_numbers_code199 : directData.mixedMaps[199]!.pairNumbers = mixedNumbers199 :=
  map_numbers_of_tuple _ 4 mixedNumbers199 mixedSigns199 mixed_map_data_code199

theorem mixed_signs_code199 : directData.mixedMaps[199]!.signs = mixedSigns199 :=
  map_signs_of_tuple _ 4 mixedNumbers199 mixedSigns199 mixed_map_data_code199

theorem mixed_dimension_code199 :
    ((mixedCoordinates directData).gram 199).dimension = 6 :=
  mixed_dimension_of_queries directData 199 4 6
    mixed_representative_code199 mixed_gram_dimension004

theorem mixed_shape_code199 :
    directData.mixedMaps[199]!.representative < 5 ∧
      directData.mixedMaps[199]!.signs.size = directData.mixedMaps[199]!.pairNumbers.size ∧
      directData.mixedMaps[199]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 199).dimension := by
  apply mixed_shape_of_queries directData 199 4 6
    mixed_representative_code199 (by decide)
  · rw [mixed_signs_code199]
    decide
  · rw [mixed_numbers_code199]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
