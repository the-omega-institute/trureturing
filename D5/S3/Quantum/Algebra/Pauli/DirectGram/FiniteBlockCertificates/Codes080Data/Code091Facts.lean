/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code091Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code091 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code091Facts.holo_dimension_code091
   digest: Exact holo_dimension_code091 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers091 : Array Nat := #[834, 1039, 1269]
def holoSigns091 : Array Int := #[1, 1, 1]

theorem holo_map_data_code091 :
    (directData.holoMaps[91]!.representative,
      directData.holoMaps[91]!.pairNumbers,
      directData.holoMaps[91]!.signs) =
        (4,holoNumbers091,holoSigns091) := by
  exact projection_of_list_query directData.holoMaps 91
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers091,holoSigns091) (by decide +kernel)

theorem holo_representative_code091 : directData.holoMaps[91]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers091 holoSigns091 holo_map_data_code091

theorem holo_numbers_code091 : directData.holoMaps[91]!.pairNumbers = holoNumbers091 :=
  map_numbers_of_tuple _ 4 holoNumbers091 holoSigns091 holo_map_data_code091

theorem holo_signs_code091 : directData.holoMaps[91]!.signs = holoSigns091 :=
  map_signs_of_tuple _ 4 holoNumbers091 holoSigns091 holo_map_data_code091

theorem holo_dimension_code091 :
    ((holoCoordinates directData).gram 91).dimension = 3 :=
  holo_dimension_of_queries directData 91 4 3
    holo_representative_code091 holo_gram_dimension004

theorem holo_shape_code091 :
    directData.holoMaps[91]!.representative < 5 ∧
      directData.holoMaps[91]!.signs.size = directData.holoMaps[91]!.pairNumbers.size ∧
      directData.holoMaps[91]!.pairNumbers.size =
        ((holoCoordinates directData).gram 91).dimension := by
  apply holo_shape_of_queries directData 91 4 3
    holo_representative_code091 (by decide)
  · rw [holo_signs_code091]
    decide
  · rw [holo_numbers_code091]
    decide
  · exact holo_gram_dimension004

def mixedNumbers091 : Array Nat := #[925, 1192, 1522, 3238, 3568, 3631]
def mixedSigns091 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code091 :
    (directData.mixedMaps[91]!.representative,
      directData.mixedMaps[91]!.pairNumbers,
      directData.mixedMaps[91]!.signs) =
        (4,mixedNumbers091,mixedSigns091) := by
  exact projection_of_list_query directData.mixedMaps 91
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers091,mixedSigns091) (by decide +kernel)

theorem mixed_representative_code091 : directData.mixedMaps[91]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers091 mixedSigns091 mixed_map_data_code091

theorem mixed_numbers_code091 : directData.mixedMaps[91]!.pairNumbers = mixedNumbers091 :=
  map_numbers_of_tuple _ 4 mixedNumbers091 mixedSigns091 mixed_map_data_code091

theorem mixed_signs_code091 : directData.mixedMaps[91]!.signs = mixedSigns091 :=
  map_signs_of_tuple _ 4 mixedNumbers091 mixedSigns091 mixed_map_data_code091

theorem mixed_dimension_code091 :
    ((mixedCoordinates directData).gram 91).dimension = 6 :=
  mixed_dimension_of_queries directData 91 4 6
    mixed_representative_code091 mixed_gram_dimension004

theorem mixed_shape_code091 :
    directData.mixedMaps[91]!.representative < 5 ∧
      directData.mixedMaps[91]!.signs.size = directData.mixedMaps[91]!.pairNumbers.size ∧
      directData.mixedMaps[91]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 91).dimension := by
  apply mixed_shape_of_queries directData 91 4 6
    mixed_representative_code091 (by decide)
  · rw [mixed_signs_code091]
    decide
  · rw [mixed_numbers_code091]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
