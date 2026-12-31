/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/FactsPart01.holo_map_data_code091
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers091 : Array Nat := #[834, 1039, 1269]
def holoSigns091 : Array Int := #[1, 1, 1]

theorem holo_map_data_code091 :
    (directData.holoMaps[91]!.representative,
      directData.holoMaps[91]!.pairNumbers,
      directData.holoMaps[91]!.signs) =
        (4,holoNumbers091,holoSigns091) := by
  exact projection_of_list_query directData.holoMaps 91
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers091,holoSigns091) (by decide +kernel)

theorem holo_representative_code091 : directData.holoMaps[91]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers091 holoSigns091 holo_map_data_code091

theorem holo_numbers_code091 : directData.holoMaps[91]!.pairNumbers = holoNumbers091 :=
  map_numbers_of_tuple _ 4 holoNumbers091 holoSigns091 holo_map_data_code091

theorem holo_signs_code091 : directData.holoMaps[91]!.signs = holoSigns091 :=
  map_signs_of_tuple _ 4 holoNumbers091 holoSigns091 holo_map_data_code091

theorem holo_dimension_code091 :
    ((holoCoordinates directData).gram 91).dimension = 3 :=
  holo_dimension_of_queries directData 91 4 3
    holo_representative_code091 holo_gram_dimension004

theorem holo_shape_code091 :
    directData.holoMaps[91]!.representative < 5 ∧
      directData.holoMaps[91]!.signs.size = directData.holoMaps[91]!.pairNumbers.size ∧
      directData.holoMaps[91]!.pairNumbers.size =
        ((holoCoordinates directData).gram 91).dimension := by
  apply holo_shape_of_queries directData 91 4 3
    holo_representative_code091 (by decide)
  · rw [holo_signs_code091]
    decide
  · rw [holo_numbers_code091]
    decide
  · exact holo_gram_dimension004

def mixedNumbers091 : Array Nat := #[925, 1192, 1522, 3238, 3568, 3631]
def mixedSigns091 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code091 :
    (directData.mixedMaps[91]!.representative,
      directData.mixedMaps[91]!.pairNumbers,
      directData.mixedMaps[91]!.signs) =
        (4,mixedNumbers091,mixedSigns091) := by
  exact projection_of_list_query directData.mixedMaps 91
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers091,mixedSigns091) (by decide +kernel)

theorem mixed_representative_code091 : directData.mixedMaps[91]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers091 mixedSigns091 mixed_map_data_code091

theorem mixed_numbers_code091 : directData.mixedMaps[91]!.pairNumbers = mixedNumbers091 :=
  map_numbers_of_tuple _ 4 mixedNumbers091 mixedSigns091 mixed_map_data_code091

theorem mixed_signs_code091 : directData.mixedMaps[91]!.signs = mixedSigns091 :=
  map_signs_of_tuple _ 4 mixedNumbers091 mixedSigns091 mixed_map_data_code091

theorem mixed_dimension_code091 :
    ((mixedCoordinates directData).gram 91).dimension = 6 :=
  mixed_dimension_of_queries directData 91 4 6
    mixed_representative_code091 mixed_gram_dimension004

theorem mixed_shape_code091 :
    directData.mixedMaps[91]!.representative < 5 ∧
      directData.mixedMaps[91]!.signs.size = directData.mixedMaps[91]!.pairNumbers.size ∧
      directData.mixedMaps[91]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 91).dimension := by
  apply mixed_shape_of_queries directData 91 4 6
    mixed_representative_code091 (by decide)
  · rw [mixed_signs_code091]
    decide
  · rw [mixed_numbers_code091]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers092 : Array Nat := #[128, 558, 615, 675, 730, 383, 841, 1959, 1857]
def holoSigns092 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code092 :
    (directData.holoMaps[92]!.representative,
      directData.holoMaps[92]!.pairNumbers,
      directData.holoMaps[92]!.signs) =
        (3,holoNumbers092,holoSigns092) := by
  exact projection_of_list_query directData.holoMaps 92
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers092,holoSigns092) (by decide +kernel)

theorem holo_representative_code092 : directData.holoMaps[92]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers092 holoSigns092 holo_map_data_code092

theorem holo_numbers_code092 : directData.holoMaps[92]!.pairNumbers = holoNumbers092 :=
  map_numbers_of_tuple _ 3 holoNumbers092 holoSigns092 holo_map_data_code092

theorem holo_signs_code092 : directData.holoMaps[92]!.signs = holoSigns092 :=
  map_signs_of_tuple _ 3 holoNumbers092 holoSigns092 holo_map_data_code092

theorem holo_dimension_code092 :
    ((holoCoordinates directData).gram 92).dimension = 9 :=
  holo_dimension_of_queries directData 92 3 9
    holo_representative_code092 holo_gram_dimension003

theorem holo_shape_code092 :
    directData.holoMaps[92]!.representative < 5 ∧
      directData.holoMaps[92]!.signs.size = directData.holoMaps[92]!.pairNumbers.size ∧
      directData.holoMaps[92]!.pairNumbers.size =
        ((holoCoordinates directData).gram 92).dimension := by
  apply holo_shape_of_queries directData 92 3 9
    holo_representative_code092 (by decide)
  · rw [holo_signs_code092]
    decide
  · rw [holo_numbers_code092]
    decide
  · exact holo_gram_dimension003

def mixedNumbers092 : Array Nat := #[129, 594, 660, 730, 796, 398, 932, 3828, 3894, 3964, 4030, 4155, 4100, 4226, 3258, 3522, 2598, 2862]
def mixedSigns092 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code092 :
    (directData.mixedMaps[92]!.representative,
      directData.mixedMaps[92]!.pairNumbers,
      directData.mixedMaps[92]!.signs) =
        (3,mixedNumbers092,mixedSigns092) := by
  exact projection_of_list_query directData.mixedMaps 92
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers092,mixedSigns092) (by decide +kernel)

theorem mixed_representative_code092 : directData.mixedMaps[92]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers092 mixedSigns092 mixed_map_data_code092

theorem mixed_numbers_code092 : directData.mixedMaps[92]!.pairNumbers = mixedNumbers092 :=
  map_numbers_of_tuple _ 3 mixedNumbers092 mixedSigns092 mixed_map_data_code092

theorem mixed_signs_code092 : directData.mixedMaps[92]!.signs = mixedSigns092 :=
  map_signs_of_tuple _ 3 mixedNumbers092 mixedSigns092 mixed_map_data_code092

theorem mixed_dimension_code092 :
    ((mixedCoordinates directData).gram 92).dimension = 18 :=
  mixed_dimension_of_queries directData 92 3 18
    mixed_representative_code092 mixed_gram_dimension003

theorem mixed_shape_code092 :
    directData.mixedMaps[92]!.representative < 5 ∧
      directData.mixedMaps[92]!.signs.size = directData.mixedMaps[92]!.pairNumbers.size ∧
      directData.mixedMaps[92]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 92).dimension := by
  apply mixed_shape_of_queries directData 92 3 18
    mixed_representative_code092 (by decide)
  · rw [mixed_signs_code092]
    decide
  · rw [mixed_numbers_code092]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers093 : Array Nat := #[118, 548, 605, 665, 720, 373, 831, 1867, 1969]
def holoSigns093 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code093 :
    (directData.holoMaps[93]!.representative,
      directData.holoMaps[93]!.pairNumbers,
      directData.holoMaps[93]!.signs) =
        (3,holoNumbers093,holoSigns093) := by
  exact projection_of_list_query directData.holoMaps 93
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers093,holoSigns093) (by decide +kernel)

theorem holo_representative_code093 : directData.holoMaps[93]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers093 holoSigns093 holo_map_data_code093

theorem holo_numbers_code093 : directData.holoMaps[93]!.pairNumbers = holoNumbers093 :=
  map_numbers_of_tuple _ 3 holoNumbers093 holoSigns093 holo_map_data_code093

theorem holo_signs_code093 : directData.holoMaps[93]!.signs = holoSigns093 :=
  map_signs_of_tuple _ 3 holoNumbers093 holoSigns093 holo_map_data_code093

theorem holo_dimension_code093 :
    ((holoCoordinates directData).gram 93).dimension = 9 :=
  holo_dimension_of_queries directData 93 3 9
    holo_representative_code093 holo_gram_dimension003

theorem holo_shape_code093 :
    directData.holoMaps[93]!.representative < 5 ∧
      directData.holoMaps[93]!.signs.size = directData.holoMaps[93]!.pairNumbers.size ∧
      directData.holoMaps[93]!.pairNumbers.size =
        ((holoCoordinates directData).gram 93).dimension := by
  apply holo_shape_of_queries directData 93 3 9
    holo_representative_code093 (by decide)
  · rw [holo_signs_code093]
    decide
  · rw [holo_numbers_code093]
    decide
  · exact holo_gram_dimension003

def mixedNumbers093 : Array Nat := #[119, 584, 650, 720, 786, 388, 922, 3158, 3224, 3294, 3360, 3485, 3430, 3556, 2608, 2872, 3928, 4192]
def mixedSigns093 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code093 :
    (directData.mixedMaps[93]!.representative,
      directData.mixedMaps[93]!.pairNumbers,
      directData.mixedMaps[93]!.signs) =
        (3,mixedNumbers093,mixedSigns093) := by
  exact projection_of_list_query directData.mixedMaps 93
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers093,mixedSigns093) (by decide +kernel)

theorem mixed_representative_code093 : directData.mixedMaps[93]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers093 mixedSigns093 mixed_map_data_code093

theorem mixed_numbers_code093 : directData.mixedMaps[93]!.pairNumbers = mixedNumbers093 :=
  map_numbers_of_tuple _ 3 mixedNumbers093 mixedSigns093 mixed_map_data_code093

theorem mixed_signs_code093 : directData.mixedMaps[93]!.signs = mixedSigns093 :=
  map_signs_of_tuple _ 3 mixedNumbers093 mixedSigns093 mixed_map_data_code093

theorem mixed_dimension_code093 :
    ((mixedCoordinates directData).gram 93).dimension = 18 :=
  mixed_dimension_of_queries directData 93 3 18
    mixed_representative_code093 mixed_gram_dimension003

theorem mixed_shape_code093 :
    directData.mixedMaps[93]!.representative < 5 ∧
      directData.mixedMaps[93]!.signs.size = directData.mixedMaps[93]!.pairNumbers.size ∧
      directData.mixedMaps[93]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 93).dimension := by
  apply mixed_shape_of_queries directData 93 3 18
    mixed_representative_code093 (by decide)
  · rw [mixed_signs_code093]
    decide
  · rw [mixed_numbers_code093]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers094 : Array Nat := #[622, 1048, 1234]
def holoSigns094 : Array Int := #[1, 1, 1]

theorem holo_map_data_code094 :
    (directData.holoMaps[94]!.representative,
      directData.holoMaps[94]!.pairNumbers,
      directData.holoMaps[94]!.signs) =
        (4,holoNumbers094,holoSigns094) := by
  exact projection_of_list_query directData.holoMaps 94
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers094,holoSigns094) (by decide +kernel)

theorem holo_representative_code094 : directData.holoMaps[94]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers094 holoSigns094 holo_map_data_code094

theorem holo_numbers_code094 : directData.holoMaps[94]!.pairNumbers = holoNumbers094 :=
  map_numbers_of_tuple _ 4 holoNumbers094 holoSigns094 holo_map_data_code094

theorem holo_signs_code094 : directData.holoMaps[94]!.signs = holoSigns094 :=
  map_signs_of_tuple _ 4 holoNumbers094 holoSigns094 holo_map_data_code094

theorem holo_dimension_code094 :
    ((holoCoordinates directData).gram 94).dimension = 3 :=
  holo_dimension_of_queries directData 94 4 3
    holo_representative_code094 holo_gram_dimension004

theorem holo_shape_code094 :
    directData.holoMaps[94]!.representative < 5 ∧
      directData.holoMaps[94]!.signs.size = directData.holoMaps[94]!.pairNumbers.size ∧
      directData.holoMaps[94]!.pairNumbers.size =
        ((holoCoordinates directData).gram 94).dimension := by
  apply holo_shape_of_queries directData 94 4 3
    holo_representative_code094 (by decide)
  · rw [holo_signs_code094]
    decide
  · rw [holo_numbers_code094]
    decide
  · exact holo_gram_dimension004

def mixedNumbers094 : Array Nat := #[667, 1201, 1465, 3907, 4171, 4297]
def mixedSigns094 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code094 :
    (directData.mixedMaps[94]!.representative,
      directData.mixedMaps[94]!.pairNumbers,
      directData.mixedMaps[94]!.signs) =
        (4,mixedNumbers094,mixedSigns094) := by
  exact projection_of_list_query directData.mixedMaps 94
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers094,mixedSigns094) (by decide +kernel)

theorem mixed_representative_code094 : directData.mixedMaps[94]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers094 mixedSigns094 mixed_map_data_code094

theorem mixed_numbers_code094 : directData.mixedMaps[94]!.pairNumbers = mixedNumbers094 :=
  map_numbers_of_tuple _ 4 mixedNumbers094 mixedSigns094 mixed_map_data_code094

theorem mixed_signs_code094 : directData.mixedMaps[94]!.signs = mixedSigns094 :=
  map_signs_of_tuple _ 4 mixedNumbers094 mixedSigns094 mixed_map_data_code094

theorem mixed_dimension_code094 :
    ((mixedCoordinates directData).gram 94).dimension = 6 :=
  mixed_dimension_of_queries directData 94 4 6
    mixed_representative_code094 mixed_gram_dimension004

theorem mixed_shape_code094 :
    directData.mixedMaps[94]!.representative < 5 ∧
      directData.mixedMaps[94]!.signs.size = directData.mixedMaps[94]!.pairNumbers.size ∧
      directData.mixedMaps[94]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 94).dimension := by
  apply mixed_shape_of_queries directData 94 4 6
    mixed_representative_code094 (by decide)
  · rw [mixed_signs_code094]
    decide
  · rw [mixed_numbers_code094]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers095 : Array Nat := #[612, 1038, 1224]
def holoSigns095 : Array Int := #[1, 1, 1]

theorem holo_map_data_code095 :
    (directData.holoMaps[95]!.representative,
      directData.holoMaps[95]!.pairNumbers,
      directData.holoMaps[95]!.signs) =
        (4,holoNumbers095,holoSigns095) := by
  exact projection_of_list_query directData.holoMaps 95
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers095,holoSigns095) (by decide +kernel)

theorem holo_representative_code095 : directData.holoMaps[95]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers095 holoSigns095 holo_map_data_code095

theorem holo_numbers_code095 : directData.holoMaps[95]!.pairNumbers = holoNumbers095 :=
  map_numbers_of_tuple _ 4 holoNumbers095 holoSigns095 holo_map_data_code095

theorem holo_signs_code095 : directData.holoMaps[95]!.signs = holoSigns095 :=
  map_signs_of_tuple _ 4 holoNumbers095 holoSigns095 holo_map_data_code095

theorem holo_dimension_code095 :
    ((holoCoordinates directData).gram 95).dimension = 3 :=
  holo_dimension_of_queries directData 95 4 3
    holo_representative_code095 holo_gram_dimension004

theorem holo_shape_code095 :
    directData.holoMaps[95]!.representative < 5 ∧
      directData.holoMaps[95]!.signs.size = directData.holoMaps[95]!.pairNumbers.size ∧
      directData.holoMaps[95]!.pairNumbers.size =
        ((holoCoordinates directData).gram 95).dimension := by
  apply holo_shape_of_queries directData 95 4 3
    holo_representative_code095 (by decide)
  · rw [holo_signs_code095]
    decide
  · rw [holo_numbers_code095]
    decide
  · exact holo_gram_dimension004

def mixedNumbers095 : Array Nat := #[657, 1191, 1455, 3237, 3501, 3627]
def mixedSigns095 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code095 :
    (directData.mixedMaps[95]!.representative,
      directData.mixedMaps[95]!.pairNumbers,
      directData.mixedMaps[95]!.signs) =
        (4,mixedNumbers095,mixedSigns095) := by
  exact projection_of_list_query directData.mixedMaps 95
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers095,mixedSigns095) (by decide +kernel)

theorem mixed_representative_code095 : directData.mixedMaps[95]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers095 mixedSigns095 mixed_map_data_code095

theorem mixed_numbers_code095 : directData.mixedMaps[95]!.pairNumbers = mixedNumbers095 :=
  map_numbers_of_tuple _ 4 mixedNumbers095 mixedSigns095 mixed_map_data_code095

theorem mixed_signs_code095 : directData.mixedMaps[95]!.signs = mixedSigns095 :=
  map_signs_of_tuple _ 4 mixedNumbers095 mixedSigns095 mixed_map_data_code095

theorem mixed_dimension_code095 :
    ((mixedCoordinates directData).gram 95).dimension = 6 :=
  mixed_dimension_of_queries directData 95 4 6
    mixed_representative_code095 mixed_gram_dimension004

theorem mixed_shape_code095 :
    directData.mixedMaps[95]!.representative < 5 ∧
      directData.mixedMaps[95]!.signs.size = directData.mixedMaps[95]!.pairNumbers.size ∧
      directData.mixedMaps[95]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 95).dimension := by
  apply mixed_shape_of_queries directData 95 4 6
    mixed_representative_code095 (by decide)
  · rw [mixed_signs_code095]
    decide
  · rw [mixed_numbers_code095]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
