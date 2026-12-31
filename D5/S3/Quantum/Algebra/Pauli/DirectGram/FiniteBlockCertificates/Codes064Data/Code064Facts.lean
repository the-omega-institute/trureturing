/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code064Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code064 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code064Facts.holo_dimension_code064
   digest: Exact holo_dimension_code064 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers064 : Array Nat := #[12, 79, 145, 210, 958, 1294, 1581, 1819, 2074, 2229, 266, 329, 391, 452, 1151, 1459, 1718, 1928, 2143, 2258]
def holoSigns064 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code064 :
    (directData.holoMaps[64]!.representative,
      directData.holoMaps[64]!.pairNumbers,
      directData.holoMaps[64]!.signs) =
        (1,holoNumbers064,holoSigns064) := by
  exact projection_of_list_query directData.holoMaps 64
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers064,holoSigns064) (by decide +kernel)

theorem holo_representative_code064 : directData.holoMaps[64]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers064 holoSigns064 holo_map_data_code064

theorem holo_numbers_code064 : directData.holoMaps[64]!.pairNumbers = holoNumbers064 :=
  map_numbers_of_tuple _ 1 holoNumbers064 holoSigns064 holo_map_data_code064

theorem holo_signs_code064 : directData.holoMaps[64]!.signs = holoSigns064 :=
  map_signs_of_tuple _ 1 holoNumbers064 holoSigns064 holo_map_data_code064

theorem holo_dimension_code064 :
    ((holoCoordinates directData).gram 64).dimension = 20 :=
  holo_dimension_of_queries directData 64 1 20
    holo_representative_code064 holo_gram_dimension001

theorem holo_shape_code064 :
    directData.holoMaps[64]!.representative < 5 ∧
      directData.holoMaps[64]!.signs.size = directData.holoMaps[64]!.pairNumbers.size ∧
      directData.holoMaps[64]!.pairNumbers.size =
        ((holoCoordinates directData).gram 64).dimension := by
  apply holo_shape_of_queries directData 64 1 20
    holo_representative_code064 (by decide)
  · rw [holo_signs_code064]
    decide
  · rw [holo_numbers_code064]
    decide
  · exact holo_gram_dimension001

def mixedNumbers064 : Array Nat := #[12, 80, 148, 216, 1094, 1570, 2046, 2522, 3202, 3882, 804, 872, 940, 1008, 1490, 1966, 2442, 2918, 3598, 4278, 540, 608, 676, 744, 1427, 1903, 2379, 2855, 3535, 4215, 276, 344, 412, 480, 1361, 1837, 2313, 2789, 3469, 4149]
def mixedSigns064 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code064 :
    (directData.mixedMaps[64]!.representative,
      directData.mixedMaps[64]!.pairNumbers,
      directData.mixedMaps[64]!.signs) =
        (1,mixedNumbers064,mixedSigns064) := by
  exact projection_of_list_query directData.mixedMaps 64
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers064,mixedSigns064) (by decide +kernel)

theorem mixed_representative_code064 : directData.mixedMaps[64]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers064 mixedSigns064 mixed_map_data_code064

theorem mixed_numbers_code064 : directData.mixedMaps[64]!.pairNumbers = mixedNumbers064 :=
  map_numbers_of_tuple _ 1 mixedNumbers064 mixedSigns064 mixed_map_data_code064

theorem mixed_signs_code064 : directData.mixedMaps[64]!.signs = mixedSigns064 :=
  map_signs_of_tuple _ 1 mixedNumbers064 mixedSigns064 mixed_map_data_code064

theorem mixed_dimension_code064 :
    ((mixedCoordinates directData).gram 64).dimension = 40 :=
  mixed_dimension_of_queries directData 64 1 40
    mixed_representative_code064 mixed_gram_dimension001

theorem mixed_shape_code064 :
    directData.mixedMaps[64]!.representative < 5 ∧
      directData.mixedMaps[64]!.signs.size = directData.mixedMaps[64]!.pairNumbers.size ∧
      directData.mixedMaps[64]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 64).dimension := by
  apply mixed_shape_of_queries directData 64 1 40
    mixed_representative_code064 (by decide)
  · rw [mixed_signs_code064]
    decide
  · rw [mixed_numbers_code064]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
