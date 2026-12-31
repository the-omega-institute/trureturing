/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code242Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code242 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code242Facts.holo_dimension_code242
   digest: Exact holo_dimension_code242 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers242 : Array Nat := #[950, 1454, 1568]
def holoSigns242 : Array Int := #[1, 1, 1]

theorem holo_map_data_code242 :
    (directData.holoMaps[242]!.representative,
      directData.holoMaps[242]!.pairNumbers,
      directData.holoMaps[242]!.signs) =
        (4,holoNumbers242,holoSigns242) := by
  exact projection_of_list_query directData.holoMaps 242
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers242,holoSigns242) (by decide +kernel)

theorem holo_representative_code242 : directData.holoMaps[242]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers242 holoSigns242 holo_map_data_code242

theorem holo_numbers_code242 : directData.holoMaps[242]!.pairNumbers = holoNumbers242 :=
  map_numbers_of_tuple _ 4 holoNumbers242 holoSigns242 holo_map_data_code242

theorem holo_signs_code242 : directData.holoMaps[242]!.signs = holoSigns242 :=
  map_signs_of_tuple _ 4 holoNumbers242 holoSigns242 holo_map_data_code242

theorem holo_dimension_code242 :
    ((holoCoordinates directData).gram 242).dimension = 3 :=
  holo_dimension_of_queries directData 242 4 3
    holo_representative_code242 holo_gram_dimension004

theorem holo_shape_code242 :
    directData.holoMaps[242]!.representative < 5 ∧
      directData.holoMaps[242]!.signs.size = directData.holoMaps[242]!.pairNumbers.size ∧
      directData.holoMaps[242]!.pairNumbers.size =
        ((holoCoordinates directData).gram 242).dimension := by
  apply holo_shape_of_queries directData 242 4 3
    holo_representative_code242 (by decide)
  · rw [holo_signs_code242]
    decide
  · rw [holo_numbers_code242]
    decide
  · exact holo_gram_dimension004

def mixedNumbers242 : Array Nat := #[1070, 1805, 2003, 4049, 4247, 4370]
def mixedSigns242 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code242 :
    (directData.mixedMaps[242]!.representative,
      directData.mixedMaps[242]!.pairNumbers,
      directData.mixedMaps[242]!.signs) =
        (4,mixedNumbers242,mixedSigns242) := by
  exact projection_of_list_query directData.mixedMaps 242
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers242,mixedSigns242) (by decide +kernel)

theorem mixed_representative_code242 : directData.mixedMaps[242]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers242 mixedSigns242 mixed_map_data_code242

theorem mixed_numbers_code242 : directData.mixedMaps[242]!.pairNumbers = mixedNumbers242 :=
  map_numbers_of_tuple _ 4 mixedNumbers242 mixedSigns242 mixed_map_data_code242

theorem mixed_signs_code242 : directData.mixedMaps[242]!.signs = mixedSigns242 :=
  map_signs_of_tuple _ 4 mixedNumbers242 mixedSigns242 mixed_map_data_code242

theorem mixed_dimension_code242 :
    ((mixedCoordinates directData).gram 242).dimension = 6 :=
  mixed_dimension_of_queries directData 242 4 6
    mixed_representative_code242 mixed_gram_dimension004

theorem mixed_shape_code242 :
    directData.mixedMaps[242]!.representative < 5 ∧
      directData.mixedMaps[242]!.signs.size = directData.mixedMaps[242]!.pairNumbers.size ∧
      directData.mixedMaps[242]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 242).dimension := by
  apply mixed_shape_of_queries directData 242 4 6
    mixed_representative_code242 (by decide)
  · rw [mixed_signs_code242]
    decide
  · rw [mixed_numbers_code242]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
