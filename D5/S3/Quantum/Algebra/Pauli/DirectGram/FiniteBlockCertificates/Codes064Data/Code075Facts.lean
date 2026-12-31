/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code075Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code075 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code075Facts.holo_dimension_code075
   digest: Exact holo_dimension_code075 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers075 : Array Nat := #[824, 1029, 1259]
def holoSigns075 : Array Int := #[1, 1, 1]

theorem holo_map_data_code075 :
    (directData.holoMaps[75]!.representative,
      directData.holoMaps[75]!.pairNumbers,
      directData.holoMaps[75]!.signs) =
        (4,holoNumbers075,holoSigns075) := by
  exact projection_of_list_query directData.holoMaps 75
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers075,holoSigns075) (by decide +kernel)

theorem holo_representative_code075 : directData.holoMaps[75]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers075 holoSigns075 holo_map_data_code075

theorem holo_numbers_code075 : directData.holoMaps[75]!.pairNumbers = holoNumbers075 :=
  map_numbers_of_tuple _ 4 holoNumbers075 holoSigns075 holo_map_data_code075

theorem holo_signs_code075 : directData.holoMaps[75]!.signs = holoSigns075 :=
  map_signs_of_tuple _ 4 holoNumbers075 holoSigns075 holo_map_data_code075

theorem holo_dimension_code075 :
    ((holoCoordinates directData).gram 75).dimension = 3 :=
  holo_dimension_of_queries directData 75 4 3
    holo_representative_code075 holo_gram_dimension004

theorem holo_shape_code075 :
    directData.holoMaps[75]!.representative < 5 ∧
      directData.holoMaps[75]!.signs.size = directData.holoMaps[75]!.pairNumbers.size ∧
      directData.holoMaps[75]!.pairNumbers.size =
        ((holoCoordinates directData).gram 75).dimension := by
  apply holo_shape_of_queries directData 75 4 3
    holo_representative_code075 (by decide)
  · rw [holo_signs_code075]
    decide
  · rw [holo_numbers_code075]
    decide
  · exact holo_gram_dimension004

def mixedNumbers075 : Array Nat := #[915, 1182, 1512, 2568, 2898, 2961]
def mixedSigns075 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code075 :
    (directData.mixedMaps[75]!.representative,
      directData.mixedMaps[75]!.pairNumbers,
      directData.mixedMaps[75]!.signs) =
        (4,mixedNumbers075,mixedSigns075) := by
  exact projection_of_list_query directData.mixedMaps 75
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers075,mixedSigns075) (by decide +kernel)

theorem mixed_representative_code075 : directData.mixedMaps[75]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers075 mixedSigns075 mixed_map_data_code075

theorem mixed_numbers_code075 : directData.mixedMaps[75]!.pairNumbers = mixedNumbers075 :=
  map_numbers_of_tuple _ 4 mixedNumbers075 mixedSigns075 mixed_map_data_code075

theorem mixed_signs_code075 : directData.mixedMaps[75]!.signs = mixedSigns075 :=
  map_signs_of_tuple _ 4 mixedNumbers075 mixedSigns075 mixed_map_data_code075

theorem mixed_dimension_code075 :
    ((mixedCoordinates directData).gram 75).dimension = 6 :=
  mixed_dimension_of_queries directData 75 4 6
    mixed_representative_code075 mixed_gram_dimension004

theorem mixed_shape_code075 :
    directData.mixedMaps[75]!.representative < 5 ∧
      directData.mixedMaps[75]!.signs.size = directData.mixedMaps[75]!.pairNumbers.size ∧
      directData.mixedMaps[75]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 75).dimension := by
  apply mixed_shape_of_queries directData 75 4 6
    mixed_representative_code075 (by decide)
  · rw [mixed_signs_code075]
    decide
  · rw [mixed_numbers_code075]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
