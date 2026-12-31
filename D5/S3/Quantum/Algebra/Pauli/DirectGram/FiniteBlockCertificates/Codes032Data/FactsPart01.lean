/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/FactsPart01.holo_map_data_code043
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers043 : Array Nat := #[111, 1303, 1345, 1390, 1430, 1032, 1625, 2105, 2203]
def holoSigns043 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code043 :
    (directData.holoMaps[43]!.representative,
      directData.holoMaps[43]!.pairNumbers,
      directData.holoMaps[43]!.signs) =
        (3,holoNumbers043,holoSigns043) := by
  exact projection_of_list_query directData.holoMaps 43
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers043,holoSigns043) (by decide +kernel)

theorem holo_representative_code043 : directData.holoMaps[43]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers043 holoSigns043 holo_map_data_code043

theorem holo_numbers_code043 : directData.holoMaps[43]!.pairNumbers = holoNumbers043 :=
  map_numbers_of_tuple _ 3 holoNumbers043 holoSigns043 holo_map_data_code043

theorem holo_signs_code043 : directData.holoMaps[43]!.signs = holoSigns043 :=
  map_signs_of_tuple _ 3 holoNumbers043 holoSigns043 holo_map_data_code043

theorem holo_dimension_code043 :
    ((holoCoordinates directData).gram 43).dimension = 9 :=
  holo_dimension_of_queries directData 43 3 9
    holo_representative_code043 holo_gram_dimension003

theorem holo_shape_code043 :
    directData.holoMaps[43]!.representative < 5 ∧
      directData.holoMaps[43]!.signs.size = directData.holoMaps[43]!.pairNumbers.size ∧
      directData.holoMaps[43]!.pairNumbers.size =
        ((holoCoordinates directData).gram 43).dimension := by
  apply holo_shape_of_queries directData 43 3 9
    holo_representative_code043 (by decide)
  · rw [holo_signs_code043]
    decide
  · rw [holo_numbers_code043]
    decide
  · exact holo_gram_dimension003

def mixedNumbers043 : Array Nat := #[112, 1579, 1645, 1715, 1781, 1185, 2121, 2503, 2569, 2639, 2705, 3016, 2979, 3099, 3281, 3743, 3941, 4403]
def mixedSigns043 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code043 :
    (directData.mixedMaps[43]!.representative,
      directData.mixedMaps[43]!.pairNumbers,
      directData.mixedMaps[43]!.signs) =
        (3,mixedNumbers043,mixedSigns043) := by
  exact projection_of_list_query directData.mixedMaps 43
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers043,mixedSigns043) (by decide +kernel)

theorem mixed_representative_code043 : directData.mixedMaps[43]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers043 mixedSigns043 mixed_map_data_code043

theorem mixed_numbers_code043 : directData.mixedMaps[43]!.pairNumbers = mixedNumbers043 :=
  map_numbers_of_tuple _ 3 mixedNumbers043 mixedSigns043 mixed_map_data_code043

theorem mixed_signs_code043 : directData.mixedMaps[43]!.signs = mixedSigns043 :=
  map_signs_of_tuple _ 3 mixedNumbers043 mixedSigns043 mixed_map_data_code043

theorem mixed_dimension_code043 :
    ((mixedCoordinates directData).gram 43).dimension = 18 :=
  mixed_dimension_of_queries directData 43 3 18
    mixed_representative_code043 mixed_gram_dimension003

theorem mixed_shape_code043 :
    directData.mixedMaps[43]!.representative < 5 ∧
      directData.mixedMaps[43]!.signs.size = directData.mixedMaps[43]!.pairNumbers.size ∧
      directData.mixedMaps[43]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 43).dimension := by
  apply mixed_shape_of_queries directData 43 3 18
    mixed_representative_code043 (by decide)
  · rw [mixed_signs_code043]
    decide
  · rw [mixed_numbers_code043]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers044 : Array Nat := #[100, 289, 350, 414, 473, 594, 815, 1154, 1013]
def holoSigns044 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code044 :
    (directData.holoMaps[44]!.representative,
      directData.holoMaps[44]!.pairNumbers,
      directData.holoMaps[44]!.signs) =
        (3,holoNumbers044,holoSigns044) := by
  exact projection_of_list_query directData.holoMaps 44
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers044,holoSigns044) (by decide +kernel)

theorem holo_representative_code044 : directData.holoMaps[44]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers044 holoSigns044 holo_map_data_code044

theorem holo_numbers_code044 : directData.holoMaps[44]!.pairNumbers = holoNumbers044 :=
  map_numbers_of_tuple _ 3 holoNumbers044 holoSigns044 holo_map_data_code044

theorem holo_signs_code044 : directData.holoMaps[44]!.signs = holoSigns044 :=
  map_signs_of_tuple _ 3 holoNumbers044 holoSigns044 holo_map_data_code044

theorem holo_dimension_code044 :
    ((holoCoordinates directData).gram 44).dimension = 9 :=
  holo_dimension_of_queries directData 44 3 9
    holo_representative_code044 holo_gram_dimension003

theorem holo_shape_code044 :
    directData.holoMaps[44]!.representative < 5 ∧
      directData.holoMaps[44]!.signs.size = directData.holoMaps[44]!.pairNumbers.size ∧
      directData.holoMaps[44]!.pairNumbers.size =
        ((holoCoordinates directData).gram 44).dimension := by
  apply holo_shape_of_queries directData 44 3 9
    holo_representative_code044 (by decide)
  · rw [holo_signs_code044]
    decide
  · rw [holo_numbers_code044]
    decide
  · exact holo_gram_dimension003

def mixedNumbers044 : Array Nat := #[101, 299, 365, 435, 501, 639, 906, 2015, 2081, 2151, 2217, 2279, 2358, 2421, 1628, 1826, 1166, 1364]
def mixedSigns044 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code044 :
    (directData.mixedMaps[44]!.representative,
      directData.mixedMaps[44]!.pairNumbers,
      directData.mixedMaps[44]!.signs) =
        (3,mixedNumbers044,mixedSigns044) := by
  exact projection_of_list_query directData.mixedMaps 44
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers044,mixedSigns044) (by decide +kernel)

theorem mixed_representative_code044 : directData.mixedMaps[44]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers044 mixedSigns044 mixed_map_data_code044

theorem mixed_numbers_code044 : directData.mixedMaps[44]!.pairNumbers = mixedNumbers044 :=
  map_numbers_of_tuple _ 3 mixedNumbers044 mixedSigns044 mixed_map_data_code044

theorem mixed_signs_code044 : directData.mixedMaps[44]!.signs = mixedSigns044 :=
  map_signs_of_tuple _ 3 mixedNumbers044 mixedSigns044 mixed_map_data_code044

theorem mixed_dimension_code044 :
    ((mixedCoordinates directData).gram 44).dimension = 18 :=
  mixed_dimension_of_queries directData 44 3 18
    mixed_representative_code044 mixed_gram_dimension003

theorem mixed_shape_code044 :
    directData.mixedMaps[44]!.representative < 5 ∧
      directData.mixedMaps[44]!.signs.size = directData.mixedMaps[44]!.pairNumbers.size ∧
      directData.mixedMaps[44]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 44).dimension := by
  apply mixed_shape_of_queries directData 44 3 18
    mixed_representative_code044 (by decide)
  · rw [mixed_signs_code044]
    decide
  · rw [mixed_numbers_code044]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers045 : Array Nat := #[366, 1622, 1721]
def holoSigns045 : Array Int := #[1, 1, 1]

theorem holo_map_data_code045 :
    (directData.holoMaps[45]!.representative,
      directData.holoMaps[45]!.pairNumbers,
      directData.holoMaps[45]!.signs) =
        (4,holoNumbers045,holoSigns045) := by
  exact projection_of_list_query directData.holoMaps 45
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers045,holoSigns045) (by decide +kernel)

theorem holo_representative_code045 : directData.holoMaps[45]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers045 holoSigns045 holo_map_data_code045

theorem holo_numbers_code045 : directData.holoMaps[45]!.pairNumbers = holoNumbers045 :=
  map_numbers_of_tuple _ 4 holoNumbers045 holoSigns045 holo_map_data_code045

theorem holo_signs_code045 : directData.holoMaps[45]!.signs = holoSigns045 :=
  map_signs_of_tuple _ 4 holoNumbers045 holoSigns045 holo_map_data_code045

theorem holo_dimension_code045 :
    ((holoCoordinates directData).gram 45).dimension = 3 :=
  holo_dimension_of_queries directData 45 4 3
    holo_representative_code045 holo_gram_dimension004

theorem holo_shape_code045 :
    directData.holoMaps[45]!.representative < 5 ∧
      directData.holoMaps[45]!.signs.size = directData.holoMaps[45]!.pairNumbers.size ∧
      directData.holoMaps[45]!.pairNumbers.size =
        ((holoCoordinates directData).gram 45).dimension := by
  apply holo_shape_of_queries directData 45 4 3
    holo_representative_code045 (by decide)
  · rw [holo_signs_code045]
    decide
  · rw [holo_numbers_code045]
    decide
  · exact holo_gram_dimension004

def mixedNumbers045 : Array Nat := #[381, 2118, 2316, 2580, 2778, 3087]
def mixedSigns045 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code045 :
    (directData.mixedMaps[45]!.representative,
      directData.mixedMaps[45]!.pairNumbers,
      directData.mixedMaps[45]!.signs) =
        (4,mixedNumbers045,mixedSigns045) := by
  exact projection_of_list_query directData.mixedMaps 45
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers045,mixedSigns045) (by decide +kernel)

theorem mixed_representative_code045 : directData.mixedMaps[45]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers045 mixedSigns045 mixed_map_data_code045

theorem mixed_numbers_code045 : directData.mixedMaps[45]!.pairNumbers = mixedNumbers045 :=
  map_numbers_of_tuple _ 4 mixedNumbers045 mixedSigns045 mixed_map_data_code045

theorem mixed_signs_code045 : directData.mixedMaps[45]!.signs = mixedSigns045 :=
  map_signs_of_tuple _ 4 mixedNumbers045 mixedSigns045 mixed_map_data_code045

theorem mixed_dimension_code045 :
    ((mixedCoordinates directData).gram 45).dimension = 6 :=
  mixed_dimension_of_queries directData 45 4 6
    mixed_representative_code045 mixed_gram_dimension004

theorem mixed_shape_code045 :
    directData.mixedMaps[45]!.representative < 5 ∧
      directData.mixedMaps[45]!.signs.size = directData.mixedMaps[45]!.pairNumbers.size ∧
      directData.mixedMaps[45]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 45).dimension := by
  apply mixed_shape_of_queries directData 45 4 6
    mixed_representative_code045 (by decide)
  · rw [mixed_signs_code045]
    decide
  · rw [mixed_numbers_code045]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers046 : Array Nat := #[93, 282, 343, 407, 466, 587, 808, 1020, 1161]
def holoSigns046 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code046 :
    (directData.holoMaps[46]!.representative,
      directData.holoMaps[46]!.pairNumbers,
      directData.holoMaps[46]!.signs) =
        (3,holoNumbers046,holoSigns046) := by
  exact projection_of_list_query directData.holoMaps 46
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers046,holoSigns046) (by decide +kernel)

theorem holo_representative_code046 : directData.holoMaps[46]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers046 holoSigns046 holo_map_data_code046

theorem holo_numbers_code046 : directData.holoMaps[46]!.pairNumbers = holoNumbers046 :=
  map_numbers_of_tuple _ 3 holoNumbers046 holoSigns046 holo_map_data_code046

theorem holo_signs_code046 : directData.holoMaps[46]!.signs = holoSigns046 :=
  map_signs_of_tuple _ 3 holoNumbers046 holoSigns046 holo_map_data_code046

theorem holo_dimension_code046 :
    ((holoCoordinates directData).gram 46).dimension = 9 :=
  holo_dimension_of_queries directData 46 3 9
    holo_representative_code046 holo_gram_dimension003

theorem holo_shape_code046 :
    directData.holoMaps[46]!.representative < 5 ∧
      directData.holoMaps[46]!.signs.size = directData.holoMaps[46]!.pairNumbers.size ∧
      directData.holoMaps[46]!.pairNumbers.size =
        ((holoCoordinates directData).gram 46).dimension := by
  apply holo_shape_of_queries directData 46 3 9
    holo_representative_code046 (by decide)
  · rw [holo_signs_code046]
    decide
  · rw [holo_numbers_code046]
    decide
  · exact holo_gram_dimension003

def mixedNumbers046 : Array Nat := #[94, 292, 358, 428, 494, 632, 899, 1546, 1612, 1682, 1748, 1810, 1889, 1952, 1173, 1371, 2097, 2295]
def mixedSigns046 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code046 :
    (directData.mixedMaps[46]!.representative,
      directData.mixedMaps[46]!.pairNumbers,
      directData.mixedMaps[46]!.signs) =
        (3,mixedNumbers046,mixedSigns046) := by
  exact projection_of_list_query directData.mixedMaps 46
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers046,mixedSigns046) (by decide +kernel)

theorem mixed_representative_code046 : directData.mixedMaps[46]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers046 mixedSigns046 mixed_map_data_code046

theorem mixed_numbers_code046 : directData.mixedMaps[46]!.pairNumbers = mixedNumbers046 :=
  map_numbers_of_tuple _ 3 mixedNumbers046 mixedSigns046 mixed_map_data_code046

theorem mixed_signs_code046 : directData.mixedMaps[46]!.signs = mixedSigns046 :=
  map_signs_of_tuple _ 3 mixedNumbers046 mixedSigns046 mixed_map_data_code046

theorem mixed_dimension_code046 :
    ((mixedCoordinates directData).gram 46).dimension = 18 :=
  mixed_dimension_of_queries directData 46 3 18
    mixed_representative_code046 mixed_gram_dimension003

theorem mixed_shape_code046 :
    directData.mixedMaps[46]!.representative < 5 ∧
      directData.mixedMaps[46]!.signs.size = directData.mixedMaps[46]!.pairNumbers.size ∧
      directData.mixedMaps[46]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 46).dimension := by
  apply mixed_shape_of_queries directData 46 3 18
    mixed_representative_code046 (by decide)
  · rw [mixed_signs_code046]
    decide
  · rw [mixed_numbers_code046]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers047 : Array Nat := #[365, 1349, 1469]
def holoSigns047 : Array Int := #[1, 1, 1]

theorem holo_map_data_code047 :
    (directData.holoMaps[47]!.representative,
      directData.holoMaps[47]!.pairNumbers,
      directData.holoMaps[47]!.signs) =
        (4,holoNumbers047,holoSigns047) := by
  exact projection_of_list_query directData.holoMaps 47
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers047,holoSigns047) (by decide +kernel)

theorem holo_representative_code047 : directData.holoMaps[47]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers047 holoSigns047 holo_map_data_code047

theorem holo_numbers_code047 : directData.holoMaps[47]!.pairNumbers = holoNumbers047 :=
  map_numbers_of_tuple _ 4 holoNumbers047 holoSigns047 holo_map_data_code047

theorem holo_signs_code047 : directData.holoMaps[47]!.signs = holoSigns047 :=
  map_signs_of_tuple _ 4 holoNumbers047 holoSigns047 holo_map_data_code047

theorem holo_dimension_code047 :
    ((holoCoordinates directData).gram 47).dimension = 3 :=
  holo_dimension_of_queries directData 47 4 3
    holo_representative_code047 holo_gram_dimension004

theorem holo_shape_code047 :
    directData.holoMaps[47]!.representative < 5 ∧
      directData.holoMaps[47]!.signs.size = directData.holoMaps[47]!.pairNumbers.size ∧
      directData.holoMaps[47]!.pairNumbers.size =
        ((holoCoordinates directData).gram 47).dimension := by
  apply holo_shape_of_queries directData 47 4 3
    holo_representative_code047 (by decide)
  · rw [holo_signs_code047]
    decide
  · rw [holo_numbers_code047]
    decide
  · exact holo_gram_dimension004

def mixedNumbers047 : Array Nat := #[380, 1649, 1847, 2573, 2771, 3020]
def mixedSigns047 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code047 :
    (directData.mixedMaps[47]!.representative,
      directData.mixedMaps[47]!.pairNumbers,
      directData.mixedMaps[47]!.signs) =
        (4,mixedNumbers047,mixedSigns047) := by
  exact projection_of_list_query directData.mixedMaps 47
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers047,mixedSigns047) (by decide +kernel)

theorem mixed_representative_code047 : directData.mixedMaps[47]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers047 mixedSigns047 mixed_map_data_code047

theorem mixed_numbers_code047 : directData.mixedMaps[47]!.pairNumbers = mixedNumbers047 :=
  map_numbers_of_tuple _ 4 mixedNumbers047 mixedSigns047 mixed_map_data_code047

theorem mixed_signs_code047 : directData.mixedMaps[47]!.signs = mixedSigns047 :=
  map_signs_of_tuple _ 4 mixedNumbers047 mixedSigns047 mixed_map_data_code047

theorem mixed_dimension_code047 :
    ((mixedCoordinates directData).gram 47).dimension = 6 :=
  mixed_dimension_of_queries directData 47 4 6
    mixed_representative_code047 mixed_gram_dimension004

theorem mixed_shape_code047 :
    directData.mixedMaps[47]!.representative < 5 ∧
      directData.mixedMaps[47]!.signs.size = directData.mixedMaps[47]!.pairNumbers.size ∧
      directData.mixedMaps[47]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 47).dimension := by
  apply mixed_shape_of_queries directData 47 4 6
    mixed_representative_code047 (by decide)
  · rw [mixed_signs_code047]
    decide
  · rw [mixed_numbers_code047]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
