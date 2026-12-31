/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code231Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code231 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code231Facts.holo_dimension_code231
   digest: Exact holo_dimension_code231 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers231 : Array Nat := #[716, 1433, 1510]
def holoSigns231 : Array Int := #[1, 1, 1]

theorem holo_map_data_code231 :
    (directData.holoMaps[231]!.representative,
      directData.holoMaps[231]!.pairNumbers,
      directData.holoMaps[231]!.signs) =
        (4,holoNumbers231,holoSigns231) := by
  exact projection_of_list_query directData.holoMaps 231
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers231,holoSigns231) (by decide +kernel)

theorem holo_representative_code231 : directData.holoMaps[231]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers231 holoSigns231 holo_map_data_code231

theorem holo_numbers_code231 : directData.holoMaps[231]!.pairNumbers = holoNumbers231 :=
  map_numbers_of_tuple _ 4 holoNumbers231 holoSigns231 holo_map_data_code231

theorem holo_signs_code231 : directData.holoMaps[231]!.signs = holoSigns231 :=
  map_signs_of_tuple _ 4 holoNumbers231 holoSigns231 holo_map_data_code231

theorem holo_dimension_code231 :
    ((holoCoordinates directData).gram 231).dimension = 3 :=
  holo_dimension_of_queries directData 231 4 3
    holo_representative_code231 holo_gram_dimension004

theorem holo_shape_code231 :
    directData.holoMaps[231]!.representative < 5 ∧
      directData.holoMaps[231]!.signs.size = directData.holoMaps[231]!.pairNumbers.size ∧
      directData.holoMaps[231]!.pairNumbers.size =
        ((holoCoordinates directData).gram 231).dimension := by
  apply holo_shape_of_queries directData 231 4 3
    holo_representative_code231 (by decide)
  · rw [holo_signs_code231]
    decide
  · rw [holo_numbers_code231]
    decide
  · exact holo_gram_dimension004

def mixedNumbers231 : Array Nat := #[782, 1784, 1916, 2708, 2840, 3026]
def mixedSigns231 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code231 :
    (directData.mixedMaps[231]!.representative,
      directData.mixedMaps[231]!.pairNumbers,
      directData.mixedMaps[231]!.signs) =
        (4,mixedNumbers231,mixedSigns231) := by
  exact projection_of_list_query directData.mixedMaps 231
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers231,mixedSigns231) (by decide +kernel)

theorem mixed_representative_code231 : directData.mixedMaps[231]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers231 mixedSigns231 mixed_map_data_code231

theorem mixed_numbers_code231 : directData.mixedMaps[231]!.pairNumbers = mixedNumbers231 :=
  map_numbers_of_tuple _ 4 mixedNumbers231 mixedSigns231 mixed_map_data_code231

theorem mixed_signs_code231 : directData.mixedMaps[231]!.signs = mixedSigns231 :=
  map_signs_of_tuple _ 4 mixedNumbers231 mixedSigns231 mixed_map_data_code231

theorem mixed_dimension_code231 :
    ((mixedCoordinates directData).gram 231).dimension = 6 :=
  mixed_dimension_of_queries directData 231 4 6
    mixed_representative_code231 mixed_gram_dimension004

theorem mixed_shape_code231 :
    directData.mixedMaps[231]!.representative < 5 ∧
      directData.mixedMaps[231]!.signs.size = directData.mixedMaps[231]!.pairNumbers.size ∧
      directData.mixedMaps[231]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 231).dimension := by
  apply mixed_shape_of_queries directData 231 4 6
    mixed_representative_code231 (by decide)
  · rw [mixed_signs_code231]
    decide
  · rw [mixed_numbers_code231]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
