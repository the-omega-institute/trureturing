/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code235Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code235 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code235Facts.holo_dimension_code235
   digest: Exact holo_dimension_code235 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers235 : Array Nat := #[878, 1393, 1547]
def holoSigns235 : Array Int := #[1, 1, 1]

theorem holo_map_data_code235 :
    (directData.holoMaps[235]!.representative,
      directData.holoMaps[235]!.pairNumbers,
      directData.holoMaps[235]!.signs) =
        (4,holoNumbers235,holoSigns235) := by
  exact projection_of_list_query directData.holoMaps 235
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers235,holoSigns235) (by decide +kernel)

theorem holo_representative_code235 : directData.holoMaps[235]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers235 holoSigns235 holo_map_data_code235

theorem holo_numbers_code235 : directData.holoMaps[235]!.pairNumbers = holoNumbers235 :=
  map_numbers_of_tuple _ 4 holoNumbers235 holoSigns235 holo_map_data_code235

theorem holo_signs_code235 : directData.holoMaps[235]!.signs = holoSigns235 :=
  map_signs_of_tuple _ 4 holoNumbers235 holoSigns235 holo_map_data_code235

theorem holo_dimension_code235 :
    ((holoCoordinates directData).gram 235).dimension = 3 :=
  holo_dimension_of_queries directData 235 4 3
    holo_representative_code235 holo_gram_dimension004

theorem holo_shape_code235 :
    directData.holoMaps[235]!.representative < 5 ∧
      directData.holoMaps[235]!.signs.size = directData.holoMaps[235]!.pairNumbers.size ∧
      directData.holoMaps[235]!.pairNumbers.size =
        ((holoCoordinates directData).gram 235).dimension := by
  apply holo_shape_of_queries directData 235 4 3
    holo_representative_code235 (by decide)
  · rw [holo_signs_code235]
    decide
  · rw [holo_numbers_code235]
    decide
  · exact holo_gram_dimension004

def mixedNumbers235 : Array Nat := #[983, 1718, 1982, 2642, 2906, 3029]
def mixedSigns235 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code235 :
    (directData.mixedMaps[235]!.representative,
      directData.mixedMaps[235]!.pairNumbers,
      directData.mixedMaps[235]!.signs) =
        (4,mixedNumbers235,mixedSigns235) := by
  exact projection_of_list_query directData.mixedMaps 235
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers235,mixedSigns235) (by decide +kernel)

theorem mixed_representative_code235 : directData.mixedMaps[235]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers235 mixedSigns235 mixed_map_data_code235

theorem mixed_numbers_code235 : directData.mixedMaps[235]!.pairNumbers = mixedNumbers235 :=
  map_numbers_of_tuple _ 4 mixedNumbers235 mixedSigns235 mixed_map_data_code235

theorem mixed_signs_code235 : directData.mixedMaps[235]!.signs = mixedSigns235 :=
  map_signs_of_tuple _ 4 mixedNumbers235 mixedSigns235 mixed_map_data_code235

theorem mixed_dimension_code235 :
    ((mixedCoordinates directData).gram 235).dimension = 6 :=
  mixed_dimension_of_queries directData 235 4 6
    mixed_representative_code235 mixed_gram_dimension004

theorem mixed_shape_code235 :
    directData.mixedMaps[235]!.representative < 5 ∧
      directData.mixedMaps[235]!.signs.size = directData.mixedMaps[235]!.pairNumbers.size ∧
      directData.mixedMaps[235]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 235).dimension := by
  apply mixed_shape_of_queries directData 235 4 6
    mixed_representative_code235 (by decide)
  · rw [mixed_signs_code235]
    decide
  · rw [mixed_numbers_code235]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
