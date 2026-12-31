/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code250Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code250 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code250Facts.holo_dimension_code250
   digest: Exact holo_dimension_code250 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers250 : Array Nat := #[898, 1413, 1567]
def holoSigns250 : Array Int := #[1, 1, 1]

theorem holo_map_data_code250 :
    (directData.holoMaps[250]!.representative,
      directData.holoMaps[250]!.pairNumbers,
      directData.holoMaps[250]!.signs) =
        (4,holoNumbers250,holoSigns250) := by
  exact projection_of_list_query directData.holoMaps 250
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers250,holoSigns250) (by decide +kernel)

theorem holo_representative_code250 : directData.holoMaps[250]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers250 holoSigns250 holo_map_data_code250

theorem holo_numbers_code250 : directData.holoMaps[250]!.pairNumbers = holoNumbers250 :=
  map_numbers_of_tuple _ 4 holoNumbers250 holoSigns250 holo_map_data_code250

theorem holo_signs_code250 : directData.holoMaps[250]!.signs = holoSigns250 :=
  map_signs_of_tuple _ 4 holoNumbers250 holoSigns250 holo_map_data_code250

theorem holo_dimension_code250 :
    ((holoCoordinates directData).gram 250).dimension = 3 :=
  holo_dimension_of_queries directData 250 4 3
    holo_representative_code250 holo_gram_dimension004

theorem holo_shape_code250 :
    directData.holoMaps[250]!.representative < 5 ∧
      directData.holoMaps[250]!.signs.size = directData.holoMaps[250]!.pairNumbers.size ∧
      directData.holoMaps[250]!.pairNumbers.size =
        ((holoCoordinates directData).gram 250).dimension := by
  apply holo_shape_of_queries directData 250 4 3
    holo_representative_code250 (by decide)
  · rw [holo_signs_code250]
    decide
  · rw [holo_numbers_code250]
    decide
  · exact holo_gram_dimension004

def mixedNumbers250 : Array Nat := #[1003, 1738, 2002, 3982, 4246, 4369]
def mixedSigns250 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code250 :
    (directData.mixedMaps[250]!.representative,
      directData.mixedMaps[250]!.pairNumbers,
      directData.mixedMaps[250]!.signs) =
        (4,mixedNumbers250,mixedSigns250) := by
  exact projection_of_list_query directData.mixedMaps 250
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers250,mixedSigns250) (by decide +kernel)

theorem mixed_representative_code250 : directData.mixedMaps[250]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers250 mixedSigns250 mixed_map_data_code250

theorem mixed_numbers_code250 : directData.mixedMaps[250]!.pairNumbers = mixedNumbers250 :=
  map_numbers_of_tuple _ 4 mixedNumbers250 mixedSigns250 mixed_map_data_code250

theorem mixed_signs_code250 : directData.mixedMaps[250]!.signs = mixedSigns250 :=
  map_signs_of_tuple _ 4 mixedNumbers250 mixedSigns250 mixed_map_data_code250

theorem mixed_dimension_code250 :
    ((mixedCoordinates directData).gram 250).dimension = 6 :=
  mixed_dimension_of_queries directData 250 4 6
    mixed_representative_code250 mixed_gram_dimension004

theorem mixed_shape_code250 :
    directData.mixedMaps[250]!.representative < 5 ∧
      directData.mixedMaps[250]!.signs.size = directData.mixedMaps[250]!.pairNumbers.size ∧
      directData.mixedMaps[250]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 250).dimension := by
  apply mixed_shape_of_queries directData 250 4 6
    mixed_representative_code250 (by decide)
  · rw [mixed_signs_code250]
    decide
  · rw [mixed_numbers_code250]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
