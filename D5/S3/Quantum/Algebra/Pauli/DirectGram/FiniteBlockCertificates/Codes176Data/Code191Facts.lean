/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code191Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code191 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code191Facts.holo_dimension_code191
   digest: Exact holo_dimension_code191 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers191 : Array Nat := #[436, 1401, 1480]
def holoSigns191 : Array Int := #[1, 1, 1]

theorem holo_map_data_code191 :
    (directData.holoMaps[191]!.representative,
      directData.holoMaps[191]!.pairNumbers,
      directData.holoMaps[191]!.signs) =
        (4,holoNumbers191,holoSigns191) := by
  exact projection_of_list_query directData.holoMaps 191
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers191,holoSigns191) (by decide +kernel)

theorem holo_representative_code191 : directData.holoMaps[191]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers191 holoSigns191 holo_map_data_code191

theorem holo_numbers_code191 : directData.holoMaps[191]!.pairNumbers = holoNumbers191 :=
  map_numbers_of_tuple _ 4 holoNumbers191 holoSigns191 holo_map_data_code191

theorem holo_signs_code191 : directData.holoMaps[191]!.signs = holoSigns191 :=
  map_signs_of_tuple _ 4 holoNumbers191 holoSigns191 holo_map_data_code191

theorem holo_dimension_code191 :
    ((holoCoordinates directData).gram 191).dimension = 3 :=
  holo_dimension_of_queries directData 191 4 3
    holo_representative_code191 holo_gram_dimension004

theorem holo_shape_code191 :
    directData.holoMaps[191]!.representative < 5 ∧
      directData.holoMaps[191]!.signs.size = directData.holoMaps[191]!.pairNumbers.size ∧
      directData.holoMaps[191]!.pairNumbers.size =
        ((holoCoordinates directData).gram 191).dimension := by
  apply holo_shape_of_queries directData 191 4 3
    holo_representative_code191 (by decide)
  · rw [holo_signs_code191]
    decide
  · rw [holo_numbers_code191]
    decide
  · exact holo_gram_dimension004

def mixedNumbers191 : Array Nat := #[457, 1726, 1858, 3310, 3442, 3691]
def mixedSigns191 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code191 :
    (directData.mixedMaps[191]!.representative,
      directData.mixedMaps[191]!.pairNumbers,
      directData.mixedMaps[191]!.signs) =
        (4,mixedNumbers191,mixedSigns191) := by
  exact projection_of_list_query directData.mixedMaps 191
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers191,mixedSigns191) (by decide +kernel)

theorem mixed_representative_code191 : directData.mixedMaps[191]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers191 mixedSigns191 mixed_map_data_code191

theorem mixed_numbers_code191 : directData.mixedMaps[191]!.pairNumbers = mixedNumbers191 :=
  map_numbers_of_tuple _ 4 mixedNumbers191 mixedSigns191 mixed_map_data_code191

theorem mixed_signs_code191 : directData.mixedMaps[191]!.signs = mixedSigns191 :=
  map_signs_of_tuple _ 4 mixedNumbers191 mixedSigns191 mixed_map_data_code191

theorem mixed_dimension_code191 :
    ((mixedCoordinates directData).gram 191).dimension = 6 :=
  mixed_dimension_of_queries directData 191 4 6
    mixed_representative_code191 mixed_gram_dimension004

theorem mixed_shape_code191 :
    directData.mixedMaps[191]!.representative < 5 ∧
      directData.mixedMaps[191]!.signs.size = directData.mixedMaps[191]!.pairNumbers.size ∧
      directData.mixedMaps[191]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 191).dimension := by
  apply mixed_shape_of_queries directData 191 4 6
    mixed_representative_code191 (by decide)
  · rw [mixed_signs_code191]
    decide
  · rw [mixed_numbers_code191]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
