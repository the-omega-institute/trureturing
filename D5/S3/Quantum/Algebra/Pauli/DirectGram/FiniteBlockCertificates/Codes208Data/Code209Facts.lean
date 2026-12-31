/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code209Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code209 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code209Facts.holo_dimension_code209
   digest: Exact holo_dimension_code209 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers209 : Array Nat := #[248, 776, 932, 881, 829, 722, 493, 1923, 1995]
def holoSigns209 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code209 :
    (directData.holoMaps[209]!.representative,
      directData.holoMaps[209]!.pairNumbers,
      directData.holoMaps[209]!.signs) =
        (3,holoNumbers209,holoSigns209) := by
  exact projection_of_list_query directData.holoMaps 209
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers209,holoSigns209) (by decide +kernel)

theorem holo_representative_code209 : directData.holoMaps[209]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers209 holoSigns209 holo_map_data_code209

theorem holo_numbers_code209 : directData.holoMaps[209]!.pairNumbers = holoNumbers209 :=
  map_numbers_of_tuple _ 3 holoNumbers209 holoSigns209 holo_map_data_code209

theorem holo_signs_code209 : directData.holoMaps[209]!.signs = holoSigns209 :=
  map_signs_of_tuple _ 3 holoNumbers209 holoSigns209 holo_map_data_code209

theorem holo_dimension_code209 :
    ((holoCoordinates directData).gram 209).dimension = 9 :=
  holo_dimension_of_queries directData 209 3 9
    holo_representative_code209 holo_gram_dimension003

theorem holo_shape_code209 :
    directData.holoMaps[209]!.representative < 5 ∧
      directData.holoMaps[209]!.signs.size = directData.holoMaps[209]!.pairNumbers.size ∧
      directData.holoMaps[209]!.pairNumbers.size =
        ((holoCoordinates directData).gram 209).dimension := by
  apply holo_shape_of_queries directData 209 3 9
    holo_representative_code209 (by decide)
  · rw [holo_signs_code209]
    decide
  · rw [holo_numbers_code209]
    decide
  · exact holo_gram_dimension003

def mixedNumbers209 : Array Nat := #[254, 854, 1052, 986, 920, 788, 521, 3164, 3362, 3296, 3230, 3554, 3491, 3428, 2743, 2941, 4063, 4261]
def mixedSigns209 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code209 :
    (directData.mixedMaps[209]!.representative,
      directData.mixedMaps[209]!.pairNumbers,
      directData.mixedMaps[209]!.signs) =
        (3,mixedNumbers209,mixedSigns209) := by
  exact projection_of_list_query directData.mixedMaps 209
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers209,mixedSigns209) (by decide +kernel)

theorem mixed_representative_code209 : directData.mixedMaps[209]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers209 mixedSigns209 mixed_map_data_code209

theorem mixed_numbers_code209 : directData.mixedMaps[209]!.pairNumbers = mixedNumbers209 :=
  map_numbers_of_tuple _ 3 mixedNumbers209 mixedSigns209 mixed_map_data_code209

theorem mixed_signs_code209 : directData.mixedMaps[209]!.signs = mixedSigns209 :=
  map_signs_of_tuple _ 3 mixedNumbers209 mixedSigns209 mixed_map_data_code209

theorem mixed_dimension_code209 :
    ((mixedCoordinates directData).gram 209).dimension = 18 :=
  mixed_dimension_of_queries directData 209 3 18
    mixed_representative_code209 mixed_gram_dimension003

theorem mixed_shape_code209 :
    directData.mixedMaps[209]!.representative < 5 ∧
      directData.mixedMaps[209]!.signs.size = directData.mixedMaps[209]!.pairNumbers.size ∧
      directData.mixedMaps[209]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 209).dimension := by
  apply mixed_shape_of_queries directData 209 3 18
    mixed_representative_code209 (by decide)
  · rw [mixed_signs_code209]
    decide
  · rw [mixed_numbers_code209]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
