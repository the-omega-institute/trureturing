/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code255Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code255 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code255Facts.holo_dimension_code255
   digest: Exact holo_dimension_code255 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers255 : Array Nat := #[670, 1402, 1519]
def holoSigns255 : Array Int := #[1, 1, 1]

theorem holo_map_data_code255 :
    (directData.holoMaps[255]!.representative,
      directData.holoMaps[255]!.pairNumbers,
      directData.holoMaps[255]!.signs) =
        (4,holoNumbers255,holoSigns255) := by
  exact projection_of_list_query directData.holoMaps 255
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers255,holoSigns255) (by decide +kernel)

theorem holo_representative_code255 : directData.holoMaps[255]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers255 holoSigns255 holo_map_data_code255

theorem holo_numbers_code255 : directData.holoMaps[255]!.pairNumbers = holoNumbers255 :=
  map_numbers_of_tuple _ 4 holoNumbers255 holoSigns255 holo_map_data_code255

theorem holo_signs_code255 : directData.holoMaps[255]!.signs = holoSigns255 :=
  map_signs_of_tuple _ 4 holoNumbers255 holoSigns255 holo_map_data_code255

theorem holo_dimension_code255 :
    ((holoCoordinates directData).gram 255).dimension = 3 :=
  holo_dimension_of_queries directData 255 4 3
    holo_representative_code255 holo_gram_dimension004

theorem holo_shape_code255 :
    directData.holoMaps[255]!.representative < 5 ∧
      directData.holoMaps[255]!.signs.size = directData.holoMaps[255]!.pairNumbers.size ∧
      directData.holoMaps[255]!.pairNumbers.size =
        ((holoCoordinates directData).gram 255).dimension := by
  apply holo_shape_of_queries directData 255 4 3
    holo_representative_code255 (by decide)
  · rw [holo_signs_code255]
    decide
  · rw [holo_numbers_code255]
    decide
  · exact holo_gram_dimension004

def mixedNumbers255 : Array Nat := #[725, 1727, 1925, 3311, 3509, 3695]
def mixedSigns255 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code255 :
    (directData.mixedMaps[255]!.representative,
      directData.mixedMaps[255]!.pairNumbers,
      directData.mixedMaps[255]!.signs) =
        (4,mixedNumbers255,mixedSigns255) := by
  exact projection_of_list_query directData.mixedMaps 255
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers255,mixedSigns255) (by decide +kernel)

theorem mixed_representative_code255 : directData.mixedMaps[255]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers255 mixedSigns255 mixed_map_data_code255

theorem mixed_numbers_code255 : directData.mixedMaps[255]!.pairNumbers = mixedNumbers255 :=
  map_numbers_of_tuple _ 4 mixedNumbers255 mixedSigns255 mixed_map_data_code255

theorem mixed_signs_code255 : directData.mixedMaps[255]!.signs = mixedSigns255 :=
  map_signs_of_tuple _ 4 mixedNumbers255 mixedSigns255 mixed_map_data_code255

theorem mixed_dimension_code255 :
    ((mixedCoordinates directData).gram 255).dimension = 6 :=
  mixed_dimension_of_queries directData 255 4 6
    mixed_representative_code255 mixed_gram_dimension004

theorem mixed_shape_code255 :
    directData.mixedMaps[255]!.representative < 5 ∧
      directData.mixedMaps[255]!.signs.size = directData.mixedMaps[255]!.pairNumbers.size ∧
      directData.mixedMaps[255]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 255).dimension := by
  apply mixed_shape_of_queries directData 255 4 6
    mixed_representative_code255 (by decide)
  · rw [mixed_signs_code255]
    decide
  · rw [mixed_numbers_code255]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
