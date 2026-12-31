/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code031Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code031 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code031Facts.holo_dimension_code031
   digest: Exact holo_dimension_code031 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers031 : Array Nat := #[374, 1037, 1178]
def holoSigns031 : Array Int := #[1, 1, 1]

theorem holo_map_data_code031 :
    (directData.holoMaps[31]!.representative,
      directData.holoMaps[31]!.pairNumbers,
      directData.holoMaps[31]!.signs) =
        (4,holoNumbers031,holoSigns031) := by
  exact projection_of_list_query directData.holoMaps 31
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers031,holoSigns031) (by decide +kernel)

theorem holo_representative_code031 : directData.holoMaps[31]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers031 holoSigns031 holo_map_data_code031

theorem holo_numbers_code031 : directData.holoMaps[31]!.pairNumbers = holoNumbers031 :=
  map_numbers_of_tuple _ 4 holoNumbers031 holoSigns031 holo_map_data_code031

theorem holo_signs_code031 : directData.holoMaps[31]!.signs = holoSigns031 :=
  map_signs_of_tuple _ 4 holoNumbers031 holoSigns031 holo_map_data_code031

theorem holo_dimension_code031 :
    ((holoCoordinates directData).gram 31).dimension = 3 :=
  holo_dimension_of_queries directData 31 4 3
    holo_representative_code031 holo_gram_dimension004

theorem holo_shape_code031 :
    directData.holoMaps[31]!.representative < 5 ∧
      directData.holoMaps[31]!.signs.size = directData.holoMaps[31]!.pairNumbers.size ∧
      directData.holoMaps[31]!.pairNumbers.size =
        ((holoCoordinates directData).gram 31).dimension := by
  apply holo_shape_of_queries directData 31 4 3
    holo_representative_code031 (by decide)
  · rw [holo_signs_code031]
    decide
  · rw [holo_numbers_code031]
    decide
  · exact holo_gram_dimension004

def mixedNumbers031 : Array Nat := #[389, 1190, 1388, 3236, 3434, 3623]
def mixedSigns031 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code031 :
    (directData.mixedMaps[31]!.representative,
      directData.mixedMaps[31]!.pairNumbers,
      directData.mixedMaps[31]!.signs) =
        (4,mixedNumbers031,mixedSigns031) := by
  exact projection_of_list_query directData.mixedMaps 31
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers031,mixedSigns031) (by decide +kernel)

theorem mixed_representative_code031 : directData.mixedMaps[31]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers031 mixedSigns031 mixed_map_data_code031

theorem mixed_numbers_code031 : directData.mixedMaps[31]!.pairNumbers = mixedNumbers031 :=
  map_numbers_of_tuple _ 4 mixedNumbers031 mixedSigns031 mixed_map_data_code031

theorem mixed_signs_code031 : directData.mixedMaps[31]!.signs = mixedSigns031 :=
  map_signs_of_tuple _ 4 mixedNumbers031 mixedSigns031 mixed_map_data_code031

theorem mixed_dimension_code031 :
    ((mixedCoordinates directData).gram 31).dimension = 6 :=
  mixed_dimension_of_queries directData 31 4 6
    mixed_representative_code031 mixed_gram_dimension004

theorem mixed_shape_code031 :
    directData.mixedMaps[31]!.representative < 5 ∧
      directData.mixedMaps[31]!.signs.size = directData.mixedMaps[31]!.pairNumbers.size ∧
      directData.mixedMaps[31]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 31).dimension := by
  apply mixed_shape_of_queries directData 31 4 6
    mixed_representative_code031 (by decide)
  · rw [mixed_signs_code031]
    decide
  · rw [mixed_numbers_code031]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
