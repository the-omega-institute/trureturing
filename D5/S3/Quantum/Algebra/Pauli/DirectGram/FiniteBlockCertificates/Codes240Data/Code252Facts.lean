/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code252Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code252 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code252Facts.holo_dimension_code252
   digest: Exact holo_dimension_code252 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers252 : Array Nat := #[681, 1678, 1774]
def holoSigns252 : Array Int := #[1, 1, 1]

theorem holo_map_data_code252 :
    (directData.holoMaps[252]!.representative,
      directData.holoMaps[252]!.pairNumbers,
      directData.holoMaps[252]!.signs) =
        (4,holoNumbers252,holoSigns252) := by
  exact projection_of_list_query directData.holoMaps 252
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers252,holoSigns252) (by decide +kernel)

theorem holo_representative_code252 : directData.holoMaps[252]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers252 holoSigns252 holo_map_data_code252

theorem holo_numbers_code252 : directData.holoMaps[252]!.pairNumbers = holoNumbers252 :=
  map_numbers_of_tuple _ 4 holoNumbers252 holoSigns252 holo_map_data_code252

theorem holo_signs_code252 : directData.holoMaps[252]!.signs = holoSigns252 :=
  map_signs_of_tuple _ 4 holoNumbers252 holoSigns252 holo_map_data_code252

theorem holo_dimension_code252 :
    ((holoCoordinates directData).gram 252).dimension = 3 :=
  holo_dimension_of_queries directData 252 4 3
    holo_representative_code252 holo_gram_dimension004

theorem holo_shape_code252 :
    directData.holoMaps[252]!.representative < 5 ∧
      directData.holoMaps[252]!.signs.size = directData.holoMaps[252]!.pairNumbers.size ∧
      directData.holoMaps[252]!.pairNumbers.size =
        ((holoCoordinates directData).gram 252).dimension := by
  apply holo_shape_of_queries directData 252 4 3
    holo_representative_code252 (by decide)
  · rw [holo_signs_code252]
    decide
  · rw [holo_numbers_code252]
    decide
  · exact holo_gram_dimension004

def mixedNumbers252 : Array Nat := #[736, 2206, 2404, 3988, 4186, 4432]
def mixedSigns252 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code252 :
    (directData.mixedMaps[252]!.representative,
      directData.mixedMaps[252]!.pairNumbers,
      directData.mixedMaps[252]!.signs) =
        (4,mixedNumbers252,mixedSigns252) := by
  exact projection_of_list_query directData.mixedMaps 252
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers252,mixedSigns252) (by decide +kernel)

theorem mixed_representative_code252 : directData.mixedMaps[252]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers252 mixedSigns252 mixed_map_data_code252

theorem mixed_numbers_code252 : directData.mixedMaps[252]!.pairNumbers = mixedNumbers252 :=
  map_numbers_of_tuple _ 4 mixedNumbers252 mixedSigns252 mixed_map_data_code252

theorem mixed_signs_code252 : directData.mixedMaps[252]!.signs = mixedSigns252 :=
  map_signs_of_tuple _ 4 mixedNumbers252 mixedSigns252 mixed_map_data_code252

theorem mixed_dimension_code252 :
    ((mixedCoordinates directData).gram 252).dimension = 6 :=
  mixed_dimension_of_queries directData 252 4 6
    mixed_representative_code252 mixed_gram_dimension004

theorem mixed_shape_code252 :
    directData.mixedMaps[252]!.representative < 5 ∧
      directData.mixedMaps[252]!.signs.size = directData.mixedMaps[252]!.pairNumbers.size ∧
      directData.mixedMaps[252]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 252).dimension := by
  apply mixed_shape_of_queries directData 252 4 6
    mixed_representative_code252 (by decide)
  · rw [mixed_signs_code252]
    decide
  · rw [mixed_numbers_code252]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
