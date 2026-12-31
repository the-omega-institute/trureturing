/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code147Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code147 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code147Facts.holo_dimension_code147
   digest: Exact holo_dimension_code147 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers147 : Array Nat := #[249, 986, 1130, 1083, 1035, 1447, 1705, 1924, 2018]
def holoSigns147 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code147 :
    (directData.holoMaps[147]!.representative,
      directData.holoMaps[147]!.pairNumbers,
      directData.holoMaps[147]!.signs) =
        (3,holoNumbers147,holoSigns147) := by
  exact projection_of_list_query directData.holoMaps 147
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers147,holoSigns147) (by decide +kernel)

theorem holo_representative_code147 : directData.holoMaps[147]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers147 holoSigns147 holo_map_data_code147

theorem holo_numbers_code147 : directData.holoMaps[147]!.pairNumbers = holoNumbers147 :=
  map_numbers_of_tuple _ 3 holoNumbers147 holoSigns147 holo_map_data_code147

theorem holo_signs_code147 : directData.holoMaps[147]!.signs = holoSigns147 :=
  map_signs_of_tuple _ 3 holoNumbers147 holoSigns147 holo_map_data_code147

theorem holo_dimension_code147 :
    ((holoCoordinates directData).gram 147).dimension = 9 :=
  holo_dimension_of_queries directData 147 3 9
    holo_representative_code147 holo_gram_dimension003

theorem holo_shape_code147 :
    directData.holoMaps[147]!.representative < 5 ∧
      directData.holoMaps[147]!.signs.size = directData.holoMaps[147]!.pairNumbers.size ∧
      directData.holoMaps[147]!.pairNumbers.size =
        ((holoCoordinates directData).gram 147).dimension := by
  apply holo_shape_of_queries directData 147 3 9
    holo_representative_code147 (by decide)
  · rw [holo_signs_code147]
    decide
  · rw [holo_numbers_code147]
    decide
  · exact holo_gram_dimension003

def mixedNumbers147 : Array Nat := #[255, 1122, 1320, 1254, 1188, 1798, 2266, 3168, 3366, 3300, 3234, 3621, 3718, 3778, 2744, 3008, 4064, 4328]
def mixedSigns147 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code147 :
    (directData.mixedMaps[147]!.representative,
      directData.mixedMaps[147]!.pairNumbers,
      directData.mixedMaps[147]!.signs) =
        (3,mixedNumbers147,mixedSigns147) := by
  exact projection_of_list_query directData.mixedMaps 147
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers147,mixedSigns147) (by decide +kernel)

theorem mixed_representative_code147 : directData.mixedMaps[147]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers147 mixedSigns147 mixed_map_data_code147

theorem mixed_numbers_code147 : directData.mixedMaps[147]!.pairNumbers = mixedNumbers147 :=
  map_numbers_of_tuple _ 3 mixedNumbers147 mixedSigns147 mixed_map_data_code147

theorem mixed_signs_code147 : directData.mixedMaps[147]!.signs = mixedSigns147 :=
  map_signs_of_tuple _ 3 mixedNumbers147 mixedSigns147 mixed_map_data_code147

theorem mixed_dimension_code147 :
    ((mixedCoordinates directData).gram 147).dimension = 18 :=
  mixed_dimension_of_queries directData 147 3 18
    mixed_representative_code147 mixed_gram_dimension003

theorem mixed_shape_code147 :
    directData.mixedMaps[147]!.representative < 5 ∧
      directData.mixedMaps[147]!.signs.size = directData.mixedMaps[147]!.pairNumbers.size ∧
      directData.mixedMaps[147]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 147).dimension := by
  apply mixed_shape_of_queries directData 147 3 18
    mixed_representative_code147 (by decide)
  · rw [mixed_signs_code147]
    decide
  · rw [mixed_numbers_code147]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
