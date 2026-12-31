/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code247Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code247 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code247Facts.holo_dimension_code247
   digest: Exact holo_dimension_code247 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers247 : Array Nat := #[726, 1443, 1520]
def holoSigns247 : Array Int := #[1, 1, 1]

theorem holo_map_data_code247 :
    (directData.holoMaps[247]!.representative,
      directData.holoMaps[247]!.pairNumbers,
      directData.holoMaps[247]!.signs) =
        (4,holoNumbers247,holoSigns247) := by
  exact projection_of_list_query directData.holoMaps 247
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers247,holoSigns247) (by decide +kernel)

theorem holo_representative_code247 : directData.holoMaps[247]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers247 holoSigns247 holo_map_data_code247

theorem holo_numbers_code247 : directData.holoMaps[247]!.pairNumbers = holoNumbers247 :=
  map_numbers_of_tuple _ 4 holoNumbers247 holoSigns247 holo_map_data_code247

theorem holo_signs_code247 : directData.holoMaps[247]!.signs = holoSigns247 :=
  map_signs_of_tuple _ 4 holoNumbers247 holoSigns247 holo_map_data_code247

theorem holo_dimension_code247 :
    ((holoCoordinates directData).gram 247).dimension = 3 :=
  holo_dimension_of_queries directData 247 4 3
    holo_representative_code247 holo_gram_dimension004

theorem holo_shape_code247 :
    directData.holoMaps[247]!.representative < 5 ∧
      directData.holoMaps[247]!.signs.size = directData.holoMaps[247]!.pairNumbers.size ∧
      directData.holoMaps[247]!.pairNumbers.size =
        ((holoCoordinates directData).gram 247).dimension := by
  apply holo_shape_of_queries directData 247 4 3
    holo_representative_code247 (by decide)
  · rw [holo_signs_code247]
    decide
  · rw [holo_numbers_code247]
    decide
  · exact holo_gram_dimension004

def mixedNumbers247 : Array Nat := #[792, 1794, 1926, 3378, 3510, 3696]
def mixedSigns247 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code247 :
    (directData.mixedMaps[247]!.representative,
      directData.mixedMaps[247]!.pairNumbers,
      directData.mixedMaps[247]!.signs) =
        (4,mixedNumbers247,mixedSigns247) := by
  exact projection_of_list_query directData.mixedMaps 247
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers247,mixedSigns247) (by decide +kernel)

theorem mixed_representative_code247 : directData.mixedMaps[247]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers247 mixedSigns247 mixed_map_data_code247

theorem mixed_numbers_code247 : directData.mixedMaps[247]!.pairNumbers = mixedNumbers247 :=
  map_numbers_of_tuple _ 4 mixedNumbers247 mixedSigns247 mixed_map_data_code247

theorem mixed_signs_code247 : directData.mixedMaps[247]!.signs = mixedSigns247 :=
  map_signs_of_tuple _ 4 mixedNumbers247 mixedSigns247 mixed_map_data_code247

theorem mixed_dimension_code247 :
    ((mixedCoordinates directData).gram 247).dimension = 6 :=
  mixed_dimension_of_queries directData 247 4 6
    mixed_representative_code247 mixed_gram_dimension004

theorem mixed_shape_code247 :
    directData.mixedMaps[247]!.representative < 5 ∧
      directData.mixedMaps[247]!.signs.size = directData.mixedMaps[247]!.pairNumbers.size ∧
      directData.mixedMaps[247]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 247).dimension := by
  apply mixed_shape_of_queries directData 247 4 6
    mixed_representative_code247 (by decide)
  · rw [mixed_signs_code247]
    decide
  · rw [mixed_numbers_code247]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
