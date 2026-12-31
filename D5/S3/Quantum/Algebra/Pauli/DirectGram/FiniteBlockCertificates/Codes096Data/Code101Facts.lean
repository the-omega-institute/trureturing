/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code101Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code101 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code101Facts.holo_dimension_code101
   digest: Exact holo_dimension_code101 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers101 : Array Nat := #[546, 1587, 1752, 1726, 1787, 1514, 1221, 2172, 2218]
def holoSigns101 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code101 :
    (directData.holoMaps[101]!.representative,
      directData.holoMaps[101]!.pairNumbers,
      directData.holoMaps[101]!.signs) =
        (3,holoNumbers101,holoSigns101) := by
  exact projection_of_list_query directData.holoMaps 101
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers101,holoSigns101) (by decide +kernel)

theorem holo_representative_code101 : directData.holoMaps[101]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers101 holoSigns101 holo_map_data_code101

theorem holo_numbers_code101 : directData.holoMaps[101]!.pairNumbers = holoNumbers101 :=
  map_numbers_of_tuple _ 3 holoNumbers101 holoSigns101 holo_map_data_code101

theorem holo_signs_code101 : directData.holoMaps[101]!.signs = holoSigns101 :=
  map_signs_of_tuple _ 3 holoNumbers101 holoSigns101 holo_map_data_code101

theorem holo_dimension_code101 :
    ((holoCoordinates directData).gram 101).dimension = 9 :=
  holo_dimension_of_queries directData 101 3 9
    holo_representative_code101 holo_gram_dimension003

theorem holo_shape_code101 :
    directData.holoMaps[101]!.representative < 5 ∧
      directData.holoMaps[101]!.signs.size = directData.holoMaps[101]!.pairNumbers.size ∧
      directData.holoMaps[101]!.pairNumbers.size =
        ((holoCoordinates directData).gram 101).dimension := by
  apply holo_shape_of_queries directData 101 3 9
    holo_representative_code101 (by decide)
  · rw [holo_signs_code101]
    decide
  · rw [holo_numbers_code101]
    decide
  · exact holo_gram_dimension003

def mixedNumbers101 : Array Nat := #[582, 2052, 2382, 2321, 2453, 1920, 1452, 2514, 2844, 2783, 2915, 3090, 3036, 2976, 3550, 3814, 4210, 4474]
def mixedSigns101 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code101 :
    (directData.mixedMaps[101]!.representative,
      directData.mixedMaps[101]!.pairNumbers,
      directData.mixedMaps[101]!.signs) =
        (3,mixedNumbers101,mixedSigns101) := by
  exact projection_of_list_query directData.mixedMaps 101
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers101,mixedSigns101) (by decide +kernel)

theorem mixed_representative_code101 : directData.mixedMaps[101]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers101 mixedSigns101 mixed_map_data_code101

theorem mixed_numbers_code101 : directData.mixedMaps[101]!.pairNumbers = mixedNumbers101 :=
  map_numbers_of_tuple _ 3 mixedNumbers101 mixedSigns101 mixed_map_data_code101

theorem mixed_signs_code101 : directData.mixedMaps[101]!.signs = mixedSigns101 :=
  map_signs_of_tuple _ 3 mixedNumbers101 mixedSigns101 mixed_map_data_code101

theorem mixed_dimension_code101 :
    ((mixedCoordinates directData).gram 101).dimension = 18 :=
  mixed_dimension_of_queries directData 101 3 18
    mixed_representative_code101 mixed_gram_dimension003

theorem mixed_shape_code101 :
    directData.mixedMaps[101]!.representative < 5 ∧
      directData.mixedMaps[101]!.signs.size = directData.mixedMaps[101]!.pairNumbers.size ∧
      directData.mixedMaps[101]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 101).dimension := by
  apply mixed_shape_of_queries directData 101 3 18
    mixed_representative_code101 (by decide)
  · rw [mixed_signs_code101]
    decide
  · rw [mixed_numbers_code101]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
