/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code100Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code100 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code100Facts.holo_dimension_code100
   digest: Exact holo_dimension_code100 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers100 : Array Nat := #[35, 530, 589, 647, 704, 1957, 2162, 2267, 294, 760, 1199, 964, 1248, 1159]
def holoSigns100 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code100 :
    (directData.holoMaps[100]!.representative,
      directData.holoMaps[100]!.pairNumbers,
      directData.holoMaps[100]!.signs) =
        (2,holoNumbers100,holoSigns100) := by
  exact projection_of_list_query directData.holoMaps 100
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers100,holoSigns100) (by decide +kernel)

theorem holo_representative_code100 : directData.holoMaps[100]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers100 holoSigns100 holo_map_data_code100

theorem holo_numbers_code100 : directData.holoMaps[100]!.pairNumbers = holoNumbers100 :=
  map_numbers_of_tuple _ 2 holoNumbers100 holoSigns100 holo_map_data_code100

theorem holo_signs_code100 : directData.holoMaps[100]!.signs = holoSigns100 :=
  map_signs_of_tuple _ 2 holoNumbers100 holoSigns100 holo_map_data_code100

theorem holo_dimension_code100 :
    ((holoCoordinates directData).gram 100).dimension = 14 :=
  holo_dimension_of_queries directData 100 2 14
    holo_representative_code100 holo_gram_dimension002

theorem holo_shape_code100 :
    directData.holoMaps[100]!.representative < 5 ∧
      directData.holoMaps[100]!.signs.size = directData.holoMaps[100]!.pairNumbers.size ∧
      directData.holoMaps[100]!.pairNumbers.size =
        ((holoCoordinates directData).gram 100).dimension := by
  apply holo_shape_of_queries directData 100 2 14
    holo_representative_code100 (by decide)
  · rw [holo_signs_code100]
    decide
  · rw [holo_numbers_code100]
    decide
  · exact holo_gram_dimension002

def mixedNumbers100 : Array Nat := #[35, 566, 634, 702, 770, 2860, 3540, 4220, 304, 838, 2018, 2086, 2154, 2222, 3124, 3804, 4484, 2345, 2290, 2416, 1562, 1892, 1831, 1963, 1100, 1430, 1369, 1501]
def mixedSigns100 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code100 :
    (directData.mixedMaps[100]!.representative,
      directData.mixedMaps[100]!.pairNumbers,
      directData.mixedMaps[100]!.signs) =
        (2,mixedNumbers100,mixedSigns100) := by
  exact projection_of_list_query directData.mixedMaps 100
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers100,mixedSigns100) (by decide +kernel)

theorem mixed_representative_code100 : directData.mixedMaps[100]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers100 mixedSigns100 mixed_map_data_code100

theorem mixed_numbers_code100 : directData.mixedMaps[100]!.pairNumbers = mixedNumbers100 :=
  map_numbers_of_tuple _ 2 mixedNumbers100 mixedSigns100 mixed_map_data_code100

theorem mixed_signs_code100 : directData.mixedMaps[100]!.signs = mixedSigns100 :=
  map_signs_of_tuple _ 2 mixedNumbers100 mixedSigns100 mixed_map_data_code100

theorem mixed_dimension_code100 :
    ((mixedCoordinates directData).gram 100).dimension = 28 :=
  mixed_dimension_of_queries directData 100 2 28
    mixed_representative_code100 mixed_gram_dimension002

theorem mixed_shape_code100 :
    directData.mixedMaps[100]!.representative < 5 ∧
      directData.mixedMaps[100]!.signs.size = directData.mixedMaps[100]!.pairNumbers.size ∧
      directData.mixedMaps[100]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 100).dimension := by
  apply mixed_shape_of_queries directData 100 2 28
    mixed_representative_code100 (by decide)
  · rw [mixed_signs_code100]
    decide
  · rw [mixed_numbers_code100]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
