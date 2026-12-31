/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code027Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code027 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code027Facts.holo_dimension_code027
   digest: Exact holo_dimension_code027 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers027 : Array Nat := #[120, 984, 1033, 1085, 1132, 1364, 1636, 1869, 2016]
def holoSigns027 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code027 :
    (directData.holoMaps[27]!.representative,
      directData.holoMaps[27]!.pairNumbers,
      directData.holoMaps[27]!.signs) =
        (3,holoNumbers027,holoSigns027) := by
  exact projection_of_list_query directData.holoMaps 27
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers027,holoSigns027) (by decide +kernel)

theorem holo_representative_code027 : directData.holoMaps[27]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers027 holoSigns027 holo_map_data_code027

theorem holo_numbers_code027 : directData.holoMaps[27]!.pairNumbers = holoNumbers027 :=
  map_numbers_of_tuple _ 3 holoNumbers027 holoSigns027 holo_map_data_code027

theorem holo_signs_code027 : directData.holoMaps[27]!.signs = holoSigns027 :=
  map_signs_of_tuple _ 3 holoNumbers027 holoSigns027 holo_map_data_code027

theorem holo_dimension_code027 :
    ((holoCoordinates directData).gram 27).dimension = 9 :=
  holo_dimension_of_queries directData 27 3 9
    holo_representative_code027 holo_gram_dimension003

theorem holo_shape_code027 :
    directData.holoMaps[27]!.representative < 5 ∧
      directData.holoMaps[27]!.signs.size = directData.holoMaps[27]!.pairNumbers.size ∧
      directData.holoMaps[27]!.pairNumbers.size =
        ((holoCoordinates directData).gram 27).dimension := by
  apply holo_shape_of_queries directData 27 3 9
    holo_representative_code027 (by decide)
  · rw [holo_signs_code027]
    decide
  · rw [holo_numbers_code027]
    decide
  · exact holo_gram_dimension003

def mixedNumbers027 : Array Nat := #[121, 1120, 1186, 1256, 1322, 1664, 2132, 3166, 3232, 3302, 3368, 3619, 3716, 3776, 2610, 3006, 3930, 4326]
def mixedSigns027 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code027 :
    (directData.mixedMaps[27]!.representative,
      directData.mixedMaps[27]!.pairNumbers,
      directData.mixedMaps[27]!.signs) =
        (3,mixedNumbers027,mixedSigns027) := by
  exact projection_of_list_query directData.mixedMaps 27
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers027,mixedSigns027) (by decide +kernel)

theorem mixed_representative_code027 : directData.mixedMaps[27]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers027 mixedSigns027 mixed_map_data_code027

theorem mixed_numbers_code027 : directData.mixedMaps[27]!.pairNumbers = mixedNumbers027 :=
  map_numbers_of_tuple _ 3 mixedNumbers027 mixedSigns027 mixed_map_data_code027

theorem mixed_signs_code027 : directData.mixedMaps[27]!.signs = mixedSigns027 :=
  map_signs_of_tuple _ 3 mixedNumbers027 mixedSigns027 mixed_map_data_code027

theorem mixed_dimension_code027 :
    ((mixedCoordinates directData).gram 27).dimension = 18 :=
  mixed_dimension_of_queries directData 27 3 18
    mixed_representative_code027 mixed_gram_dimension003

theorem mixed_shape_code027 :
    directData.mixedMaps[27]!.representative < 5 ∧
      directData.mixedMaps[27]!.signs.size = directData.mixedMaps[27]!.pairNumbers.size ∧
      directData.mixedMaps[27]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 27).dimension := by
  apply mixed_shape_of_queries directData 27 3 18
    mixed_representative_code027 (by decide)
  · rw [mixed_signs_code027]
    decide
  · rw [mixed_numbers_code027]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
