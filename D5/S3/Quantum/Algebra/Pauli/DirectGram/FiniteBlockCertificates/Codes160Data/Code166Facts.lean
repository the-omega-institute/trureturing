/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code166Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code166 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code166Facts.holo_dimension_code166
   digest: Exact holo_dimension_code166 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers166 : Array Nat := #[222, 284, 464, 405, 345, 700, 913, 1117, 1163]
def holoSigns166 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code166 :
    (directData.holoMaps[166]!.representative,
      directData.holoMaps[166]!.pairNumbers,
      directData.holoMaps[166]!.signs) =
        (3,holoNumbers166,holoSigns166) := by
  exact projection_of_list_query directData.holoMaps 166
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers166,holoSigns166) (by decide +kernel)

theorem holo_representative_code166 : directData.holoMaps[166]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers166 holoSigns166 holo_map_data_code166

theorem holo_numbers_code166 : directData.holoMaps[166]!.pairNumbers = holoNumbers166 :=
  map_numbers_of_tuple _ 3 holoNumbers166 holoSigns166 holo_map_data_code166

theorem holo_signs_code166 : directData.holoMaps[166]!.signs = holoSigns166 :=
  map_signs_of_tuple _ 3 holoNumbers166 holoSigns166 holo_map_data_code166

theorem holo_dimension_code166 :
    ((holoCoordinates directData).gram 166).dimension = 9 :=
  holo_dimension_of_queries directData 166 3 9
    holo_representative_code166 holo_gram_dimension003

theorem holo_shape_code166 :
    directData.holoMaps[166]!.representative < 5 ∧
      directData.holoMaps[166]!.signs.size = directData.holoMaps[166]!.pairNumbers.size ∧
      directData.holoMaps[166]!.pairNumbers.size =
        ((holoCoordinates directData).gram 166).dimension := by
  apply holo_shape_of_queries directData 166 3 9
    holo_representative_code166 (by decide)
  · rw [holo_signs_code166]
    decide
  · rw [holo_numbers_code166]
    decide
  · exact holo_gram_dimension003

def mixedNumbers166 : Array Nat := #[228, 294, 492, 426, 360, 766, 1033, 1548, 1746, 1680, 1614, 1812, 1891, 1954, 1307, 1373, 2231, 2297]
def mixedSigns166 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code166 :
    (directData.mixedMaps[166]!.representative,
      directData.mixedMaps[166]!.pairNumbers,
      directData.mixedMaps[166]!.signs) =
        (3,mixedNumbers166,mixedSigns166) := by
  exact projection_of_list_query directData.mixedMaps 166
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers166,mixedSigns166) (by decide +kernel)

theorem mixed_representative_code166 : directData.mixedMaps[166]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers166 mixedSigns166 mixed_map_data_code166

theorem mixed_numbers_code166 : directData.mixedMaps[166]!.pairNumbers = mixedNumbers166 :=
  map_numbers_of_tuple _ 3 mixedNumbers166 mixedSigns166 mixed_map_data_code166

theorem mixed_signs_code166 : directData.mixedMaps[166]!.signs = mixedSigns166 :=
  map_signs_of_tuple _ 3 mixedNumbers166 mixedSigns166 mixed_map_data_code166

theorem mixed_dimension_code166 :
    ((mixedCoordinates directData).gram 166).dimension = 18 :=
  mixed_dimension_of_queries directData 166 3 18
    mixed_representative_code166 mixed_gram_dimension003

theorem mixed_shape_code166 :
    directData.mixedMaps[166]!.representative < 5 ∧
      directData.mixedMaps[166]!.signs.size = directData.mixedMaps[166]!.pairNumbers.size ∧
      directData.mixedMaps[166]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 166).dimension := by
  apply mixed_shape_of_queries directData 166 3 18
    mixed_representative_code166 (by decide)
  · rw [mixed_signs_code166]
    decide
  · rw [mixed_numbers_code166]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
