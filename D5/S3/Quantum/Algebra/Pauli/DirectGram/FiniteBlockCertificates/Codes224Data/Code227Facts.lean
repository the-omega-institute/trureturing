/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code227Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code227 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code227Facts.holo_dimension_code227
   digest: Exact holo_dimension_code227 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers227 : Array Nat := #[930, 1434, 1548]
def holoSigns227 : Array Int := #[1, 1, 1]

theorem holo_map_data_code227 :
    (directData.holoMaps[227]!.representative,
      directData.holoMaps[227]!.pairNumbers,
      directData.holoMaps[227]!.signs) =
        (4,holoNumbers227,holoSigns227) := by
  exact projection_of_list_query directData.holoMaps 227
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers227,holoSigns227) (by decide +kernel)

theorem holo_representative_code227 : directData.holoMaps[227]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers227 holoSigns227 holo_map_data_code227

theorem holo_numbers_code227 : directData.holoMaps[227]!.pairNumbers = holoNumbers227 :=
  map_numbers_of_tuple _ 4 holoNumbers227 holoSigns227 holo_map_data_code227

theorem holo_signs_code227 : directData.holoMaps[227]!.signs = holoSigns227 :=
  map_signs_of_tuple _ 4 holoNumbers227 holoSigns227 holo_map_data_code227

theorem holo_dimension_code227 :
    ((holoCoordinates directData).gram 227).dimension = 3 :=
  holo_dimension_of_queries directData 227 4 3
    holo_representative_code227 holo_gram_dimension004

theorem holo_shape_code227 :
    directData.holoMaps[227]!.representative < 5 ∧
      directData.holoMaps[227]!.signs.size = directData.holoMaps[227]!.pairNumbers.size ∧
      directData.holoMaps[227]!.pairNumbers.size =
        ((holoCoordinates directData).gram 227).dimension := by
  apply holo_shape_of_queries directData 227 4 3
    holo_representative_code227 (by decide)
  · rw [holo_signs_code227]
    decide
  · rw [holo_numbers_code227]
    decide
  · exact holo_gram_dimension004

def mixedNumbers227 : Array Nat := #[1050, 1785, 1983, 2709, 2907, 3030]
def mixedSigns227 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code227 :
    (directData.mixedMaps[227]!.representative,
      directData.mixedMaps[227]!.pairNumbers,
      directData.mixedMaps[227]!.signs) =
        (4,mixedNumbers227,mixedSigns227) := by
  exact projection_of_list_query directData.mixedMaps 227
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers227,mixedSigns227) (by decide +kernel)

theorem mixed_representative_code227 : directData.mixedMaps[227]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers227 mixedSigns227 mixed_map_data_code227

theorem mixed_numbers_code227 : directData.mixedMaps[227]!.pairNumbers = mixedNumbers227 :=
  map_numbers_of_tuple _ 4 mixedNumbers227 mixedSigns227 mixed_map_data_code227

theorem mixed_signs_code227 : directData.mixedMaps[227]!.signs = mixedSigns227 :=
  map_signs_of_tuple _ 4 mixedNumbers227 mixedSigns227 mixed_map_data_code227

theorem mixed_dimension_code227 :
    ((mixedCoordinates directData).gram 227).dimension = 6 :=
  mixed_dimension_of_queries directData 227 4 6
    mixed_representative_code227 mixed_gram_dimension004

theorem mixed_shape_code227 :
    directData.mixedMaps[227]!.representative < 5 ∧
      directData.mixedMaps[227]!.signs.size = directData.mixedMaps[227]!.pairNumbers.size ∧
      directData.mixedMaps[227]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 227).dimension := by
  apply mixed_shape_of_queries directData 227 4 6
    mixed_representative_code227 (by decide)
  · rw [mixed_signs_code227]
    decide
  · rw [mixed_numbers_code227]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
