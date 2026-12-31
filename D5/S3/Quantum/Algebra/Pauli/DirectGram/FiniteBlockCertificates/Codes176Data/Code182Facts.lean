/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code182Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code182 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code182Facts.holo_dimension_code182
   digest: Exact holo_dimension_code182 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers182 : Array Nat := #[506, 1452, 1491]
def holoSigns182 : Array Int := #[1, 1, 1]

theorem holo_map_data_code182 :
    (directData.holoMaps[182]!.representative,
      directData.holoMaps[182]!.pairNumbers,
      directData.holoMaps[182]!.signs) =
        (4,holoNumbers182,holoSigns182) := by
  exact projection_of_list_query directData.holoMaps 182
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers182,holoSigns182) (by decide +kernel)

theorem holo_representative_code182 : directData.holoMaps[182]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers182 holoSigns182 holo_map_data_code182

theorem holo_numbers_code182 : directData.holoMaps[182]!.pairNumbers = holoNumbers182 :=
  map_numbers_of_tuple _ 4 holoNumbers182 holoSigns182 holo_map_data_code182

theorem holo_signs_code182 : directData.holoMaps[182]!.signs = holoSigns182 :=
  map_signs_of_tuple _ 4 holoNumbers182 holoSigns182 holo_map_data_code182

theorem holo_dimension_code182 :
    ((holoCoordinates directData).gram 182).dimension = 3 :=
  holo_dimension_of_queries directData 182 4 3
    holo_representative_code182 holo_gram_dimension004

theorem holo_shape_code182 :
    directData.holoMaps[182]!.representative < 5 ∧
      directData.holoMaps[182]!.signs.size = directData.holoMaps[182]!.pairNumbers.size ∧
      directData.holoMaps[182]!.pairNumbers.size =
        ((holoCoordinates directData).gram 182).dimension := by
  apply holo_shape_of_queries directData 182 4 3
    holo_representative_code182 (by decide)
  · rw [holo_signs_code182]
    decide
  · rw [holo_numbers_code182]
    decide
  · exact holo_gram_dimension004

def mixedNumbers182 : Array Nat := #[534, 1803, 1869, 4047, 4113, 4362]
def mixedSigns182 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code182 :
    (directData.mixedMaps[182]!.representative,
      directData.mixedMaps[182]!.pairNumbers,
      directData.mixedMaps[182]!.signs) =
        (4,mixedNumbers182,mixedSigns182) := by
  exact projection_of_list_query directData.mixedMaps 182
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers182,mixedSigns182) (by decide +kernel)

theorem mixed_representative_code182 : directData.mixedMaps[182]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers182 mixedSigns182 mixed_map_data_code182

theorem mixed_numbers_code182 : directData.mixedMaps[182]!.pairNumbers = mixedNumbers182 :=
  map_numbers_of_tuple _ 4 mixedNumbers182 mixedSigns182 mixed_map_data_code182

theorem mixed_signs_code182 : directData.mixedMaps[182]!.signs = mixedSigns182 :=
  map_signs_of_tuple _ 4 mixedNumbers182 mixedSigns182 mixed_map_data_code182

theorem mixed_dimension_code182 :
    ((mixedCoordinates directData).gram 182).dimension = 6 :=
  mixed_dimension_of_queries directData 182 4 6
    mixed_representative_code182 mixed_gram_dimension004

theorem mixed_shape_code182 :
    directData.mixedMaps[182]!.representative < 5 ∧
      directData.mixedMaps[182]!.signs.size = directData.mixedMaps[182]!.pairNumbers.size ∧
      directData.mixedMaps[182]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 182).dimension := by
  apply mixed_shape_of_queries directData 182 4 6
    mixed_representative_code182 (by decide)
  · rw [mixed_signs_code182]
    decide
  · rw [mixed_numbers_code182]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
