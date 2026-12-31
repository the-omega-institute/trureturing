/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code244Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code244 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code244Facts.holo_dimension_code244
   digest: Exact holo_dimension_code244 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers244 : Array Nat := #[737, 1712, 1775]
def holoSigns244 : Array Int := #[1, 1, 1]

theorem holo_map_data_code244 :
    (directData.holoMaps[244]!.representative,
      directData.holoMaps[244]!.pairNumbers,
      directData.holoMaps[244]!.signs) =
        (4,holoNumbers244,holoSigns244) := by
  exact projection_of_list_query directData.holoMaps 244
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers244,holoSigns244) (by decide +kernel)

theorem holo_representative_code244 : directData.holoMaps[244]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers244 holoSigns244 holo_map_data_code244

theorem holo_numbers_code244 : directData.holoMaps[244]!.pairNumbers = holoNumbers244 :=
  map_numbers_of_tuple _ 4 holoNumbers244 holoSigns244 holo_map_data_code244

theorem holo_signs_code244 : directData.holoMaps[244]!.signs = holoSigns244 :=
  map_signs_of_tuple _ 4 holoNumbers244 holoSigns244 holo_map_data_code244

theorem holo_dimension_code244 :
    ((holoCoordinates directData).gram 244).dimension = 3 :=
  holo_dimension_of_queries directData 244 4 3
    holo_representative_code244 holo_gram_dimension004

theorem holo_shape_code244 :
    directData.holoMaps[244]!.representative < 5 ∧
      directData.holoMaps[244]!.signs.size = directData.holoMaps[244]!.pairNumbers.size ∧
      directData.holoMaps[244]!.pairNumbers.size =
        ((holoCoordinates directData).gram 244).dimension := by
  apply holo_shape_of_queries directData 244 4 3
    holo_representative_code244 (by decide)
  · rw [holo_signs_code244]
    decide
  · rw [holo_numbers_code244]
    decide
  · exact holo_gram_dimension004

def mixedNumbers244 : Array Nat := #[803, 2273, 2405, 4055, 4187, 4433]
def mixedSigns244 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code244 :
    (directData.mixedMaps[244]!.representative,
      directData.mixedMaps[244]!.pairNumbers,
      directData.mixedMaps[244]!.signs) =
        (4,mixedNumbers244,mixedSigns244) := by
  exact projection_of_list_query directData.mixedMaps 244
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers244,mixedSigns244) (by decide +kernel)

theorem mixed_representative_code244 : directData.mixedMaps[244]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers244 mixedSigns244 mixed_map_data_code244

theorem mixed_numbers_code244 : directData.mixedMaps[244]!.pairNumbers = mixedNumbers244 :=
  map_numbers_of_tuple _ 4 mixedNumbers244 mixedSigns244 mixed_map_data_code244

theorem mixed_signs_code244 : directData.mixedMaps[244]!.signs = mixedSigns244 :=
  map_signs_of_tuple _ 4 mixedNumbers244 mixedSigns244 mixed_map_data_code244

theorem mixed_dimension_code244 :
    ((mixedCoordinates directData).gram 244).dimension = 6 :=
  mixed_dimension_of_queries directData 244 4 6
    mixed_representative_code244 mixed_gram_dimension004

theorem mixed_shape_code244 :
    directData.mixedMaps[244]!.representative < 5 ∧
      directData.mixedMaps[244]!.signs.size = directData.mixedMaps[244]!.pairNumbers.size ∧
      directData.mixedMaps[244]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 244).dimension := by
  apply mixed_shape_of_queries directData 244 4 6
    mixed_representative_code244 (by decide)
  · rw [mixed_signs_code244]
    decide
  · rw [mixed_numbers_code244]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
