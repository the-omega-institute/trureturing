/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code220Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code220 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code220Facts.holo_dimension_code220
   digest: Exact holo_dimension_code220 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers220 : Array Nat := #[193, 559, 672, 618, 729, 444, 894, 1960, 1885]
def holoSigns220 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code220 :
    (directData.holoMaps[220]!.representative,
      directData.holoMaps[220]!.pairNumbers,
      directData.holoMaps[220]!.signs) =
        (3,holoNumbers220,holoSigns220) := by
  exact projection_of_list_query directData.holoMaps 220
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers220,holoSigns220) (by decide +kernel)

theorem holo_representative_code220 : directData.holoMaps[220]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers220 holoSigns220 holo_map_data_code220

theorem holo_numbers_code220 : directData.holoMaps[220]!.pairNumbers = holoNumbers220 :=
  map_numbers_of_tuple _ 3 holoNumbers220 holoSigns220 holo_map_data_code220

theorem holo_signs_code220 : directData.holoMaps[220]!.signs = holoSigns220 :=
  map_signs_of_tuple _ 3 holoNumbers220 holoSigns220 holo_map_data_code220

theorem holo_dimension_code220 :
    ((holoCoordinates directData).gram 220).dimension = 9 :=
  holo_dimension_of_queries directData 220 3 9
    holo_representative_code220 holo_gram_dimension003

theorem holo_shape_code220 :
    directData.holoMaps[220]!.representative < 5 ∧
      directData.holoMaps[220]!.signs.size = directData.holoMaps[220]!.pairNumbers.size ∧
      directData.holoMaps[220]!.pairNumbers.size =
        ((holoCoordinates directData).gram 220).dimension := by
  apply holo_shape_of_queries directData 220 3 9
    holo_representative_code220 (by decide)
  · rw [holo_signs_code220]
    decide
  · rw [holo_numbers_code220]
    decide
  · exact holo_gram_dimension003

def mixedNumbers220 : Array Nat := #[196, 595, 727, 663, 795, 465, 999, 3829, 3961, 3897, 4029, 4156, 4101, 4227, 3325, 3523, 2665, 2863]
def mixedSigns220 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code220 :
    (directData.mixedMaps[220]!.representative,
      directData.mixedMaps[220]!.pairNumbers,
      directData.mixedMaps[220]!.signs) =
        (3,mixedNumbers220,mixedSigns220) := by
  exact projection_of_list_query directData.mixedMaps 220
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers220,mixedSigns220) (by decide +kernel)

theorem mixed_representative_code220 : directData.mixedMaps[220]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers220 mixedSigns220 mixed_map_data_code220

theorem mixed_numbers_code220 : directData.mixedMaps[220]!.pairNumbers = mixedNumbers220 :=
  map_numbers_of_tuple _ 3 mixedNumbers220 mixedSigns220 mixed_map_data_code220

theorem mixed_signs_code220 : directData.mixedMaps[220]!.signs = mixedSigns220 :=
  map_signs_of_tuple _ 3 mixedNumbers220 mixedSigns220 mixed_map_data_code220

theorem mixed_dimension_code220 :
    ((mixedCoordinates directData).gram 220).dimension = 18 :=
  mixed_dimension_of_queries directData 220 3 18
    mixed_representative_code220 mixed_gram_dimension003

theorem mixed_shape_code220 :
    directData.mixedMaps[220]!.representative < 5 ∧
      directData.mixedMaps[220]!.signs.size = directData.mixedMaps[220]!.pairNumbers.size ∧
      directData.mixedMaps[220]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 220).dimension := by
  apply mixed_shape_of_queries directData 220 3 18
    mixed_representative_code220 (by decide)
  · rw [mixed_signs_code220]
    decide
  · rw [mixed_numbers_code220]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
