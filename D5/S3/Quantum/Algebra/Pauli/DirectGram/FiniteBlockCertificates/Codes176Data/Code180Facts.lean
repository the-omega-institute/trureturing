/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code180Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code180 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code180Facts.holo_dimension_code180
   digest: Exact holo_dimension_code180 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers180 : Array Nat := #[507, 1711, 1743]
def holoSigns180 : Array Int := #[1, 1, 1]

theorem holo_map_data_code180 :
    (directData.holoMaps[180]!.representative,
      directData.holoMaps[180]!.pairNumbers,
      directData.holoMaps[180]!.signs) =
        (4,holoNumbers180,holoSigns180) := by
  exact projection_of_list_query directData.holoMaps 180
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers180,holoSigns180) (by decide +kernel)

theorem holo_representative_code180 : directData.holoMaps[180]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers180 holoSigns180 holo_map_data_code180

theorem holo_numbers_code180 : directData.holoMaps[180]!.pairNumbers = holoNumbers180 :=
  map_numbers_of_tuple _ 4 holoNumbers180 holoSigns180 holo_map_data_code180

theorem holo_signs_code180 : directData.holoMaps[180]!.signs = holoSigns180 :=
  map_signs_of_tuple _ 4 holoNumbers180 holoSigns180 holo_map_data_code180

theorem holo_dimension_code180 :
    ((holoCoordinates directData).gram 180).dimension = 3 :=
  holo_dimension_of_queries directData 180 4 3
    holo_representative_code180 holo_gram_dimension004

theorem holo_shape_code180 :
    directData.holoMaps[180]!.representative < 5 ∧
      directData.holoMaps[180]!.signs.size = directData.holoMaps[180]!.pairNumbers.size ∧
      directData.holoMaps[180]!.pairNumbers.size =
        ((holoCoordinates directData).gram 180).dimension := by
  apply holo_shape_of_queries directData 180 4 3
    holo_representative_code180 (by decide)
  · rw [holo_signs_code180]
    decide
  · rw [holo_numbers_code180]
    decide
  · exact holo_gram_dimension004

def mixedNumbers180 : Array Nat := #[535, 2272, 2338, 4054, 4120, 4429]
def mixedSigns180 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code180 :
    (directData.mixedMaps[180]!.representative,
      directData.mixedMaps[180]!.pairNumbers,
      directData.mixedMaps[180]!.signs) =
        (4,mixedNumbers180,mixedSigns180) := by
  exact projection_of_list_query directData.mixedMaps 180
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers180,mixedSigns180) (by decide +kernel)

theorem mixed_representative_code180 : directData.mixedMaps[180]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers180 mixedSigns180 mixed_map_data_code180

theorem mixed_numbers_code180 : directData.mixedMaps[180]!.pairNumbers = mixedNumbers180 :=
  map_numbers_of_tuple _ 4 mixedNumbers180 mixedSigns180 mixed_map_data_code180

theorem mixed_signs_code180 : directData.mixedMaps[180]!.signs = mixedSigns180 :=
  map_signs_of_tuple _ 4 mixedNumbers180 mixedSigns180 mixed_map_data_code180

theorem mixed_dimension_code180 :
    ((mixedCoordinates directData).gram 180).dimension = 6 :=
  mixed_dimension_of_queries directData 180 4 6
    mixed_representative_code180 mixed_gram_dimension004

theorem mixed_shape_code180 :
    directData.mixedMaps[180]!.representative < 5 ∧
      directData.mixedMaps[180]!.signs.size = directData.mixedMaps[180]!.pairNumbers.size ∧
      directData.mixedMaps[180]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 180).dimension := by
  apply mixed_shape_of_queries directData 180 4 6
    mixed_representative_code180 (by decide)
  · rw [mixed_signs_code180]
    decide
  · rw [mixed_numbers_code180]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
