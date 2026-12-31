/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code120Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code120 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code120Facts.holo_dimension_code120
   digest: Exact holo_dimension_code120 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers120 : Array Nat := #[846, 1644, 1804]
def holoSigns120 : Array Int := #[1, 1, 1]

theorem holo_map_data_code120 :
    (directData.holoMaps[120]!.representative,
      directData.holoMaps[120]!.pairNumbers,
      directData.holoMaps[120]!.signs) =
        (4,holoNumbers120,holoSigns120) := by
  exact projection_of_list_query directData.holoMaps 120
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers120,holoSigns120) (by decide +kernel)

theorem holo_representative_code120 : directData.holoMaps[120]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers120 holoSigns120 holo_map_data_code120

theorem holo_numbers_code120 : directData.holoMaps[120]!.pairNumbers = holoNumbers120 :=
  map_numbers_of_tuple _ 4 holoNumbers120 holoSigns120 holo_map_data_code120

theorem holo_signs_code120 : directData.holoMaps[120]!.signs = holoSigns120 :=
  map_signs_of_tuple _ 4 holoNumbers120 holoSigns120 holo_map_data_code120

theorem holo_dimension_code120 :
    ((holoCoordinates directData).gram 120).dimension = 3 :=
  holo_dimension_of_queries directData 120 4 3
    holo_representative_code120 holo_gram_dimension004

theorem holo_shape_code120 :
    directData.holoMaps[120]!.representative < 5 ∧
      directData.holoMaps[120]!.signs.size = directData.holoMaps[120]!.pairNumbers.size ∧
      directData.holoMaps[120]!.pairNumbers.size =
        ((holoCoordinates directData).gram 120).dimension := by
  apply holo_shape_of_queries directData 120 4 3
    holo_representative_code120 (by decide)
  · rw [holo_signs_code120]
    decide
  · rw [holo_numbers_code120]
    decide
  · exact holo_gram_dimension004

def mixedNumbers120 : Array Nat := #[937, 2140, 2470, 3922, 4252, 4435]
def mixedSigns120 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code120 :
    (directData.mixedMaps[120]!.representative,
      directData.mixedMaps[120]!.pairNumbers,
      directData.mixedMaps[120]!.signs) =
        (4,mixedNumbers120,mixedSigns120) := by
  exact projection_of_list_query directData.mixedMaps 120
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers120,mixedSigns120) (by decide +kernel)

theorem mixed_representative_code120 : directData.mixedMaps[120]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers120 mixedSigns120 mixed_map_data_code120

theorem mixed_numbers_code120 : directData.mixedMaps[120]!.pairNumbers = mixedNumbers120 :=
  map_numbers_of_tuple _ 4 mixedNumbers120 mixedSigns120 mixed_map_data_code120

theorem mixed_signs_code120 : directData.mixedMaps[120]!.signs = mixedSigns120 :=
  map_signs_of_tuple _ 4 mixedNumbers120 mixedSigns120 mixed_map_data_code120

theorem mixed_dimension_code120 :
    ((mixedCoordinates directData).gram 120).dimension = 6 :=
  mixed_dimension_of_queries directData 120 4 6
    mixed_representative_code120 mixed_gram_dimension004

theorem mixed_shape_code120 :
    directData.mixedMaps[120]!.representative < 5 ∧
      directData.mixedMaps[120]!.signs.size = directData.mixedMaps[120]!.pairNumbers.size ∧
      directData.mixedMaps[120]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 120).dimension := by
  apply mixed_shape_of_queries directData 120 4 6
    mixed_representative_code120 (by decide)
  · rw [mixed_signs_code120]
    decide
  · rw [mixed_numbers_code120]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
