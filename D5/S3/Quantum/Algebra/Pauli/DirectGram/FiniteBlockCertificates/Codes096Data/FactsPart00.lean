/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/FactsPart00.holo_map_data_code096
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers096 : Array Nat := #[36, 756, 811, 865, 918, 1981, 2176, 2271, 534, 293, 1244, 965, 1158, 1203]
def holoSigns096 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code096 :
    (directData.holoMaps[96]!.representative,
      directData.holoMaps[96]!.pairNumbers,
      directData.holoMaps[96]!.signs) =
        (2,holoNumbers096,holoSigns096) := by
  exact projection_of_list_query directData.holoMaps 96
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers096,holoSigns096) (by decide +kernel)

theorem holo_representative_code096 : directData.holoMaps[96]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers096 holoSigns096 holo_map_data_code096

theorem holo_numbers_code096 : directData.holoMaps[96]!.pairNumbers = holoNumbers096 :=
  map_numbers_of_tuple _ 2 holoNumbers096 holoSigns096 holo_map_data_code096

theorem holo_signs_code096 : directData.holoMaps[96]!.signs = holoSigns096 :=
  map_signs_of_tuple _ 2 holoNumbers096 holoSigns096 holo_map_data_code096

theorem holo_dimension_code096 :
    ((holoCoordinates directData).gram 96).dimension = 14 :=
  holo_dimension_of_queries directData 96 2 14
    holo_representative_code096 holo_gram_dimension002

theorem holo_shape_code096 :
    directData.holoMaps[96]!.representative < 5 ∧
      directData.holoMaps[96]!.signs.size = directData.holoMaps[96]!.pairNumbers.size ∧
      directData.holoMaps[96]!.pairNumbers.size =
        ((holoCoordinates directData).gram 96).dimension := by
  apply holo_shape_of_queries directData 96 2 14
    holo_representative_code096 (by decide)
  · rw [holo_signs_code096]
    decide
  · rw [holo_numbers_code096]
    decide
  · exact holo_gram_dimension002

def mixedNumbers096 : Array Nat := #[36, 834, 902, 970, 1038, 2927, 3607, 4287, 570, 303, 2022, 2090, 2158, 2226, 3125, 3805, 4485, 2412, 2349, 2286, 1563, 1959, 1896, 1830, 1101, 1497, 1434, 1368]
def mixedSigns096 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code096 :
    (directData.mixedMaps[96]!.representative,
      directData.mixedMaps[96]!.pairNumbers,
      directData.mixedMaps[96]!.signs) =
        (2,mixedNumbers096,mixedSigns096) := by
  exact projection_of_list_query directData.mixedMaps 96
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers096,mixedSigns096) (by decide +kernel)

theorem mixed_representative_code096 : directData.mixedMaps[96]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers096 mixedSigns096 mixed_map_data_code096

theorem mixed_numbers_code096 : directData.mixedMaps[96]!.pairNumbers = mixedNumbers096 :=
  map_numbers_of_tuple _ 2 mixedNumbers096 mixedSigns096 mixed_map_data_code096

theorem mixed_signs_code096 : directData.mixedMaps[96]!.signs = mixedSigns096 :=
  map_signs_of_tuple _ 2 mixedNumbers096 mixedSigns096 mixed_map_data_code096

theorem mixed_dimension_code096 :
    ((mixedCoordinates directData).gram 96).dimension = 28 :=
  mixed_dimension_of_queries directData 96 2 28
    mixed_representative_code096 mixed_gram_dimension002

theorem mixed_shape_code096 :
    directData.mixedMaps[96]!.representative < 5 ∧
      directData.mixedMaps[96]!.signs.size = directData.mixedMaps[96]!.pairNumbers.size ∧
      directData.mixedMaps[96]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 96).dimension := by
  apply mixed_shape_of_queries directData 96 2 28
    mixed_representative_code096 (by decide)
  · rw [mixed_signs_code096]
    decide
  · rw [mixed_numbers_code096]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers097 : Array Nat := #[772, 1588, 1783, 1756, 1725, 1552, 1266, 2186, 2219]
def holoSigns097 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code097 :
    (directData.holoMaps[97]!.representative,
      directData.holoMaps[97]!.pairNumbers,
      directData.holoMaps[97]!.signs) =
        (3,holoNumbers097,holoSigns097) := by
  exact projection_of_list_query directData.holoMaps 97
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers097,holoSigns097) (by decide +kernel)

theorem holo_representative_code097 : directData.holoMaps[97]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers097 holoSigns097 holo_map_data_code097

theorem holo_numbers_code097 : directData.holoMaps[97]!.pairNumbers = holoNumbers097 :=
  map_numbers_of_tuple _ 3 holoNumbers097 holoSigns097 holo_map_data_code097

theorem holo_signs_code097 : directData.holoMaps[97]!.signs = holoSigns097 :=
  map_signs_of_tuple _ 3 holoNumbers097 holoSigns097 holo_map_data_code097

theorem holo_dimension_code097 :
    ((holoCoordinates directData).gram 97).dimension = 9 :=
  holo_dimension_of_queries directData 97 3 9
    holo_representative_code097 holo_gram_dimension003

theorem holo_shape_code097 :
    directData.holoMaps[97]!.representative < 5 ∧
      directData.holoMaps[97]!.signs.size = directData.holoMaps[97]!.pairNumbers.size ∧
      directData.holoMaps[97]!.pairNumbers.size =
        ((holoCoordinates directData).gram 97).dimension := by
  apply holo_shape_of_queries directData 97 3 9
    holo_representative_code097 (by decide)
  · rw [holo_signs_code097]
    decide
  · rw [holo_numbers_code097]
    decide
  · exact holo_gram_dimension003

def mixedNumbers097 : Array Nat := #[850, 2053, 2449, 2386, 2320, 1987, 1519, 2515, 2911, 2848, 2782, 3094, 3037, 2977, 3617, 3815, 4277, 4475]
def mixedSigns097 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code097 :
    (directData.mixedMaps[97]!.representative,
      directData.mixedMaps[97]!.pairNumbers,
      directData.mixedMaps[97]!.signs) =
        (3,mixedNumbers097,mixedSigns097) := by
  exact projection_of_list_query directData.mixedMaps 97
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers097,mixedSigns097) (by decide +kernel)

theorem mixed_representative_code097 : directData.mixedMaps[97]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers097 mixedSigns097 mixed_map_data_code097

theorem mixed_numbers_code097 : directData.mixedMaps[97]!.pairNumbers = mixedNumbers097 :=
  map_numbers_of_tuple _ 3 mixedNumbers097 mixedSigns097 mixed_map_data_code097

theorem mixed_signs_code097 : directData.mixedMaps[97]!.signs = mixedSigns097 :=
  map_signs_of_tuple _ 3 mixedNumbers097 mixedSigns097 mixed_map_data_code097

theorem mixed_dimension_code097 :
    ((mixedCoordinates directData).gram 97).dimension = 18 :=
  mixed_dimension_of_queries directData 97 3 18
    mixed_representative_code097 mixed_gram_dimension003

theorem mixed_shape_code097 :
    directData.mixedMaps[97]!.representative < 5 ∧
      directData.mixedMaps[97]!.signs.size = directData.mixedMaps[97]!.pairNumbers.size ∧
      directData.mixedMaps[97]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 97).dimension := by
  apply mixed_shape_of_queries directData 97 3 18
    mixed_representative_code097 (by decide)
  · rw [mixed_signs_code097]
    decide
  · rw [mixed_numbers_code097]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers098 : Array Nat := #[29, 749, 804, 858, 911, 1980, 2175, 2270, 527, 286, 972, 1251, 1210, 1165]
def holoSigns098 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code098 :
    (directData.holoMaps[98]!.representative,
      directData.holoMaps[98]!.pairNumbers,
      directData.holoMaps[98]!.signs) =
        (2,holoNumbers098,holoSigns098) := by
  exact projection_of_list_query directData.holoMaps 98
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers098,holoSigns098) (by decide +kernel)

theorem holo_representative_code098 : directData.holoMaps[98]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers098 holoSigns098 holo_map_data_code098

theorem holo_numbers_code098 : directData.holoMaps[98]!.pairNumbers = holoNumbers098 :=
  map_numbers_of_tuple _ 2 holoNumbers098 holoSigns098 holo_map_data_code098

theorem holo_signs_code098 : directData.holoMaps[98]!.signs = holoSigns098 :=
  map_signs_of_tuple _ 2 holoNumbers098 holoSigns098 holo_map_data_code098

theorem holo_dimension_code098 :
    ((holoCoordinates directData).gram 98).dimension = 14 :=
  holo_dimension_of_queries directData 98 2 14
    holo_representative_code098 holo_gram_dimension002

theorem holo_shape_code098 :
    directData.holoMaps[98]!.representative < 5 ∧
      directData.holoMaps[98]!.signs.size = directData.holoMaps[98]!.pairNumbers.size ∧
      directData.holoMaps[98]!.pairNumbers.size =
        ((holoCoordinates directData).gram 98).dimension := by
  apply holo_shape_of_queries directData 98 2 14
    holo_representative_code098 (by decide)
  · rw [holo_signs_code098]
    decide
  · rw [holo_numbers_code098]
    decide
  · exact holo_gram_dimension002

def mixedNumbers098 : Array Nat := #[29, 827, 895, 963, 1031, 2926, 3606, 4286, 563, 296, 1553, 1621, 1689, 1757, 3058, 3738, 4418, 1943, 1880, 1817, 1108, 1504, 1441, 1375, 2032, 2428, 2365, 2299]
def mixedSigns098 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code098 :
    (directData.mixedMaps[98]!.representative,
      directData.mixedMaps[98]!.pairNumbers,
      directData.mixedMaps[98]!.signs) =
        (2,mixedNumbers098,mixedSigns098) := by
  exact projection_of_list_query directData.mixedMaps 98
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers098,mixedSigns098) (by decide +kernel)

theorem mixed_representative_code098 : directData.mixedMaps[98]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers098 mixedSigns098 mixed_map_data_code098

theorem mixed_numbers_code098 : directData.mixedMaps[98]!.pairNumbers = mixedNumbers098 :=
  map_numbers_of_tuple _ 2 mixedNumbers098 mixedSigns098 mixed_map_data_code098

theorem mixed_signs_code098 : directData.mixedMaps[98]!.signs = mixedSigns098 :=
  map_signs_of_tuple _ 2 mixedNumbers098 mixedSigns098 mixed_map_data_code098

theorem mixed_dimension_code098 :
    ((mixedCoordinates directData).gram 98).dimension = 28 :=
  mixed_dimension_of_queries directData 98 2 28
    mixed_representative_code098 mixed_gram_dimension002

theorem mixed_shape_code098 :
    directData.mixedMaps[98]!.representative < 5 ∧
      directData.mixedMaps[98]!.signs.size = directData.mixedMaps[98]!.pairNumbers.size ∧
      directData.mixedMaps[98]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 98).dimension := by
  apply mixed_shape_of_queries directData 98 2 28
    mixed_representative_code098 (by decide)
  · rw [mixed_signs_code098]
    decide
  · rw [mixed_numbers_code098]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers099 : Array Nat := #[771, 1308, 1545, 1511, 1473, 1267, 1790, 2185, 2208]
def holoSigns099 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code099 :
    (directData.holoMaps[99]!.representative,
      directData.holoMaps[99]!.pairNumbers,
      directData.holoMaps[99]!.signs) =
        (3,holoNumbers099,holoSigns099) := by
  exact projection_of_list_query directData.holoMaps 99
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers099,holoSigns099) (by decide +kernel)

theorem holo_representative_code099 : directData.holoMaps[99]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers099 holoSigns099 holo_map_data_code099

theorem holo_numbers_code099 : directData.holoMaps[99]!.pairNumbers = holoNumbers099 :=
  map_numbers_of_tuple _ 3 holoNumbers099 holoSigns099 holo_map_data_code099

theorem holo_signs_code099 : directData.holoMaps[99]!.signs = holoSigns099 :=
  map_signs_of_tuple _ 3 holoNumbers099 holoSigns099 holo_map_data_code099

theorem holo_dimension_code099 :
    ((holoCoordinates directData).gram 99).dimension = 9 :=
  holo_dimension_of_queries directData 99 3 9
    holo_representative_code099 holo_gram_dimension003

theorem holo_shape_code099 :
    directData.holoMaps[99]!.representative < 5 ∧
      directData.holoMaps[99]!.signs.size = directData.holoMaps[99]!.pairNumbers.size ∧
      directData.holoMaps[99]!.pairNumbers.size =
        ((holoCoordinates directData).gram 99).dimension := by
  apply holo_shape_of_queries directData 99 3 9
    holo_representative_code099 (by decide)
  · rw [holo_signs_code099]
    decide
  · rw [holo_numbers_code099]
    decide
  · exact holo_gram_dimension003

def mixedNumbers099 : Array Nat := #[849, 1584, 1980, 1917, 1851, 1520, 2456, 2508, 2904, 2841, 2775, 3027, 2984, 3104, 3616, 3748, 4276, 4408]
def mixedSigns099 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code099 :
    (directData.mixedMaps[99]!.representative,
      directData.mixedMaps[99]!.pairNumbers,
      directData.mixedMaps[99]!.signs) =
        (3,mixedNumbers099,mixedSigns099) := by
  exact projection_of_list_query directData.mixedMaps 99
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers099,mixedSigns099) (by decide +kernel)

theorem mixed_representative_code099 : directData.mixedMaps[99]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers099 mixedSigns099 mixed_map_data_code099

theorem mixed_numbers_code099 : directData.mixedMaps[99]!.pairNumbers = mixedNumbers099 :=
  map_numbers_of_tuple _ 3 mixedNumbers099 mixedSigns099 mixed_map_data_code099

theorem mixed_signs_code099 : directData.mixedMaps[99]!.signs = mixedSigns099 :=
  map_signs_of_tuple _ 3 mixedNumbers099 mixedSigns099 mixed_map_data_code099

theorem mixed_dimension_code099 :
    ((mixedCoordinates directData).gram 99).dimension = 18 :=
  mixed_dimension_of_queries directData 99 3 18
    mixed_representative_code099 mixed_gram_dimension003

theorem mixed_shape_code099 :
    directData.mixedMaps[99]!.representative < 5 ∧
      directData.mixedMaps[99]!.signs.size = directData.mixedMaps[99]!.pairNumbers.size ∧
      directData.mixedMaps[99]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 99).dimension := by
  apply mixed_shape_of_queries directData 99 3 18
    mixed_representative_code099 (by decide)
  · rw [mixed_signs_code099]
    decide
  · rw [mixed_numbers_code099]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers100 : Array Nat := #[35, 530, 589, 647, 704, 1957, 2162, 2267, 294, 760, 1199, 964, 1248, 1159]
def holoSigns100 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code100 :
    (directData.holoMaps[100]!.representative,
      directData.holoMaps[100]!.pairNumbers,
      directData.holoMaps[100]!.signs) =
        (2,holoNumbers100,holoSigns100) := by
  exact projection_of_list_query directData.holoMaps 100
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers100,holoSigns100) (by decide +kernel)

theorem holo_representative_code100 : directData.holoMaps[100]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers100 holoSigns100 holo_map_data_code100

theorem holo_numbers_code100 : directData.holoMaps[100]!.pairNumbers = holoNumbers100 :=
  map_numbers_of_tuple _ 2 holoNumbers100 holoSigns100 holo_map_data_code100

theorem holo_signs_code100 : directData.holoMaps[100]!.signs = holoSigns100 :=
  map_signs_of_tuple _ 2 holoNumbers100 holoSigns100 holo_map_data_code100

theorem holo_dimension_code100 :
    ((holoCoordinates directData).gram 100).dimension = 14 :=
  holo_dimension_of_queries directData 100 2 14
    holo_representative_code100 holo_gram_dimension002

theorem holo_shape_code100 :
    directData.holoMaps[100]!.representative < 5 ∧
      directData.holoMaps[100]!.signs.size = directData.holoMaps[100]!.pairNumbers.size ∧
      directData.holoMaps[100]!.pairNumbers.size =
        ((holoCoordinates directData).gram 100).dimension := by
  apply holo_shape_of_queries directData 100 2 14
    holo_representative_code100 (by decide)
  · rw [holo_signs_code100]
    decide
  · rw [holo_numbers_code100]
    decide
  · exact holo_gram_dimension002

def mixedNumbers100 : Array Nat := #[35, 566, 634, 702, 770, 2860, 3540, 4220, 304, 838, 2018, 2086, 2154, 2222, 3124, 3804, 4484, 2345, 2290, 2416, 1562, 1892, 1831, 1963, 1100, 1430, 1369, 1501]
def mixedSigns100 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code100 :
    (directData.mixedMaps[100]!.representative,
      directData.mixedMaps[100]!.pairNumbers,
      directData.mixedMaps[100]!.signs) =
        (2,mixedNumbers100,mixedSigns100) := by
  exact projection_of_list_query directData.mixedMaps 100
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers100,mixedSigns100) (by decide +kernel)

theorem mixed_representative_code100 : directData.mixedMaps[100]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers100 mixedSigns100 mixed_map_data_code100

theorem mixed_numbers_code100 : directData.mixedMaps[100]!.pairNumbers = mixedNumbers100 :=
  map_numbers_of_tuple _ 2 mixedNumbers100 mixedSigns100 mixed_map_data_code100

theorem mixed_signs_code100 : directData.mixedMaps[100]!.signs = mixedSigns100 :=
  map_signs_of_tuple _ 2 mixedNumbers100 mixedSigns100 mixed_map_data_code100

theorem mixed_dimension_code100 :
    ((mixedCoordinates directData).gram 100).dimension = 28 :=
  mixed_dimension_of_queries directData 100 2 28
    mixed_representative_code100 mixed_gram_dimension002

theorem mixed_shape_code100 :
    directData.mixedMaps[100]!.representative < 5 ∧
      directData.mixedMaps[100]!.signs.size = directData.mixedMaps[100]!.pairNumbers.size ∧
      directData.mixedMaps[100]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 100).dimension := by
  apply mixed_shape_of_queries directData 100 2 28
    mixed_representative_code100 (by decide)
  · rw [mixed_signs_code100]
    decide
  · rw [mixed_numbers_code100]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers101 : Array Nat := #[546, 1587, 1752, 1726, 1787, 1514, 1221, 2172, 2218]
def holoSigns101 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code101 :
    (directData.holoMaps[101]!.representative,
      directData.holoMaps[101]!.pairNumbers,
      directData.holoMaps[101]!.signs) =
        (3,holoNumbers101,holoSigns101) := by
  exact projection_of_list_query directData.holoMaps 101
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers101,holoSigns101) (by decide +kernel)

theorem holo_representative_code101 : directData.holoMaps[101]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers101 holoSigns101 holo_map_data_code101

theorem holo_numbers_code101 : directData.holoMaps[101]!.pairNumbers = holoNumbers101 :=
  map_numbers_of_tuple _ 3 holoNumbers101 holoSigns101 holo_map_data_code101

theorem holo_signs_code101 : directData.holoMaps[101]!.signs = holoSigns101 :=
  map_signs_of_tuple _ 3 holoNumbers101 holoSigns101 holo_map_data_code101

theorem holo_dimension_code101 :
    ((holoCoordinates directData).gram 101).dimension = 9 :=
  holo_dimension_of_queries directData 101 3 9
    holo_representative_code101 holo_gram_dimension003

theorem holo_shape_code101 :
    directData.holoMaps[101]!.representative < 5 ∧
      directData.holoMaps[101]!.signs.size = directData.holoMaps[101]!.pairNumbers.size ∧
      directData.holoMaps[101]!.pairNumbers.size =
        ((holoCoordinates directData).gram 101).dimension := by
  apply holo_shape_of_queries directData 101 3 9
    holo_representative_code101 (by decide)
  · rw [holo_signs_code101]
    decide
  · rw [holo_numbers_code101]
    decide
  · exact holo_gram_dimension003

def mixedNumbers101 : Array Nat := #[582, 2052, 2382, 2321, 2453, 1920, 1452, 2514, 2844, 2783, 2915, 3090, 3036, 2976, 3550, 3814, 4210, 4474]
def mixedSigns101 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code101 :
    (directData.mixedMaps[101]!.representative,
      directData.mixedMaps[101]!.pairNumbers,
      directData.mixedMaps[101]!.signs) =
        (3,mixedNumbers101,mixedSigns101) := by
  exact projection_of_list_query directData.mixedMaps 101
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers101,mixedSigns101) (by decide +kernel)

theorem mixed_representative_code101 : directData.mixedMaps[101]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers101 mixedSigns101 mixed_map_data_code101

theorem mixed_numbers_code101 : directData.mixedMaps[101]!.pairNumbers = mixedNumbers101 :=
  map_numbers_of_tuple _ 3 mixedNumbers101 mixedSigns101 mixed_map_data_code101

theorem mixed_signs_code101 : directData.mixedMaps[101]!.signs = mixedSigns101 :=
  map_signs_of_tuple _ 3 mixedNumbers101 mixedSigns101 mixed_map_data_code101

theorem mixed_dimension_code101 :
    ((mixedCoordinates directData).gram 101).dimension = 18 :=
  mixed_dimension_of_queries directData 101 3 18
    mixed_representative_code101 mixed_gram_dimension003

theorem mixed_shape_code101 :
    directData.mixedMaps[101]!.representative < 5 ∧
      directData.mixedMaps[101]!.signs.size = directData.mixedMaps[101]!.pairNumbers.size ∧
      directData.mixedMaps[101]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 101).dimension := by
  apply mixed_shape_of_queries directData 101 3 18
    mixed_representative_code101 (by decide)
  · rw [mixed_signs_code101]
    decide
  · rw [mixed_numbers_code101]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers102 : Array Nat := #[28, 523, 582, 640, 697, 1956, 2161, 2266, 287, 753, 971, 1206, 1166, 1255]
def holoSigns102 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code102 :
    (directData.holoMaps[102]!.representative,
      directData.holoMaps[102]!.pairNumbers,
      directData.holoMaps[102]!.signs) =
        (2,holoNumbers102,holoSigns102) := by
  exact projection_of_list_query directData.holoMaps 102
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers102,holoSigns102) (by decide +kernel)

theorem holo_representative_code102 : directData.holoMaps[102]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers102 holoSigns102 holo_map_data_code102

theorem holo_numbers_code102 : directData.holoMaps[102]!.pairNumbers = holoNumbers102 :=
  map_numbers_of_tuple _ 2 holoNumbers102 holoSigns102 holo_map_data_code102

theorem holo_signs_code102 : directData.holoMaps[102]!.signs = holoSigns102 :=
  map_signs_of_tuple _ 2 holoNumbers102 holoSigns102 holo_map_data_code102

theorem holo_dimension_code102 :
    ((holoCoordinates directData).gram 102).dimension = 14 :=
  holo_dimension_of_queries directData 102 2 14
    holo_representative_code102 holo_gram_dimension002

theorem holo_shape_code102 :
    directData.holoMaps[102]!.representative < 5 ∧
      directData.holoMaps[102]!.signs.size = directData.holoMaps[102]!.pairNumbers.size ∧
      directData.holoMaps[102]!.pairNumbers.size =
        ((holoCoordinates directData).gram 102).dimension := by
  apply holo_shape_of_queries directData 102 2 14
    holo_representative_code102 (by decide)
  · rw [holo_signs_code102]
    decide
  · rw [holo_numbers_code102]
    decide
  · exact holo_gram_dimension002

def mixedNumbers102 : Array Nat := #[28, 559, 627, 695, 763, 2859, 3539, 4219, 297, 831, 1549, 1617, 1685, 1753, 3057, 3737, 4417, 1876, 1821, 1947, 1107, 1437, 1376, 1508, 2031, 2361, 2300, 2432]
def mixedSigns102 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code102 :
    (directData.mixedMaps[102]!.representative,
      directData.mixedMaps[102]!.pairNumbers,
      directData.mixedMaps[102]!.signs) =
        (2,mixedNumbers102,mixedSigns102) := by
  exact projection_of_list_query directData.mixedMaps 102
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers102,mixedSigns102) (by decide +kernel)

theorem mixed_representative_code102 : directData.mixedMaps[102]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers102 mixedSigns102 mixed_map_data_code102

theorem mixed_numbers_code102 : directData.mixedMaps[102]!.pairNumbers = mixedNumbers102 :=
  map_numbers_of_tuple _ 2 mixedNumbers102 mixedSigns102 mixed_map_data_code102

theorem mixed_signs_code102 : directData.mixedMaps[102]!.signs = mixedSigns102 :=
  map_signs_of_tuple _ 2 mixedNumbers102 mixedSigns102 mixed_map_data_code102

theorem mixed_dimension_code102 :
    ((mixedCoordinates directData).gram 102).dimension = 28 :=
  mixed_dimension_of_queries directData 102 2 28
    mixed_representative_code102 mixed_gram_dimension002

theorem mixed_shape_code102 :
    directData.mixedMaps[102]!.representative < 5 ∧
      directData.mixedMaps[102]!.signs.size = directData.mixedMaps[102]!.pairNumbers.size ∧
      directData.mixedMaps[102]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 102).dimension := by
  apply mixed_shape_of_queries directData 102 2 28
    mixed_representative_code102 (by decide)
  · rw [mixed_signs_code102]
    decide
  · rw [mixed_numbers_code102]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers103 : Array Nat := #[545, 1307, 1507, 1474, 1549, 1222, 1759, 2171, 2207]
def holoSigns103 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code103 :
    (directData.holoMaps[103]!.representative,
      directData.holoMaps[103]!.pairNumbers,
      directData.holoMaps[103]!.signs) =
        (3,holoNumbers103,holoSigns103) := by
  exact projection_of_list_query directData.holoMaps 103
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers103,holoSigns103) (by decide +kernel)

theorem holo_representative_code103 : directData.holoMaps[103]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers103 holoSigns103 holo_map_data_code103

theorem holo_numbers_code103 : directData.holoMaps[103]!.pairNumbers = holoNumbers103 :=
  map_numbers_of_tuple _ 3 holoNumbers103 holoSigns103 holo_map_data_code103

theorem holo_signs_code103 : directData.holoMaps[103]!.signs = holoSigns103 :=
  map_signs_of_tuple _ 3 holoNumbers103 holoSigns103 holo_map_data_code103

theorem holo_dimension_code103 :
    ((holoCoordinates directData).gram 103).dimension = 9 :=
  holo_dimension_of_queries directData 103 3 9
    holo_representative_code103 holo_gram_dimension003

theorem holo_shape_code103 :
    directData.holoMaps[103]!.representative < 5 ∧
      directData.holoMaps[103]!.signs.size = directData.holoMaps[103]!.pairNumbers.size ∧
      directData.holoMaps[103]!.pairNumbers.size =
        ((holoCoordinates directData).gram 103).dimension := by
  apply holo_shape_of_queries directData 103 3 9
    holo_representative_code103 (by decide)
  · rw [holo_signs_code103]
    decide
  · rw [holo_numbers_code103]
    decide
  · exact holo_gram_dimension003

def mixedNumbers103 : Array Nat := #[581, 1583, 1913, 1852, 1984, 1453, 2389, 2507, 2837, 2776, 2908, 3023, 2983, 3103, 3549, 3747, 4209, 4407]
def mixedSigns103 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code103 :
    (directData.mixedMaps[103]!.representative,
      directData.mixedMaps[103]!.pairNumbers,
      directData.mixedMaps[103]!.signs) =
        (3,mixedNumbers103,mixedSigns103) := by
  exact projection_of_list_query directData.mixedMaps 103
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers103,mixedSigns103) (by decide +kernel)

theorem mixed_representative_code103 : directData.mixedMaps[103]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers103 mixedSigns103 mixed_map_data_code103

theorem mixed_numbers_code103 : directData.mixedMaps[103]!.pairNumbers = mixedNumbers103 :=
  map_numbers_of_tuple _ 3 mixedNumbers103 mixedSigns103 mixed_map_data_code103

theorem mixed_signs_code103 : directData.mixedMaps[103]!.signs = mixedSigns103 :=
  map_signs_of_tuple _ 3 mixedNumbers103 mixedSigns103 mixed_map_data_code103

theorem mixed_dimension_code103 :
    ((mixedCoordinates directData).gram 103).dimension = 18 :=
  mixed_dimension_of_queries directData 103 3 18
    mixed_representative_code103 mixed_gram_dimension003

theorem mixed_shape_code103 :
    directData.mixedMaps[103]!.representative < 5 ∧
      directData.mixedMaps[103]!.signs.size = directData.mixedMaps[103]!.pairNumbers.size ∧
      directData.mixedMaps[103]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 103).dimension := by
  apply mixed_shape_of_queries directData 103 3 18
    mixed_representative_code103 (by decide)
  · rw [mixed_signs_code103]
    decide
  · rw [mixed_numbers_code103]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers104 : Array Nat := #[102, 757, 810, 866, 917, 592, 355, 1245, 1015]
def holoSigns104 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code104 :
    (directData.holoMaps[104]!.representative,
      directData.holoMaps[104]!.pairNumbers,
      directData.holoMaps[104]!.signs) =
        (3,holoNumbers104,holoSigns104) := by
  exact projection_of_list_query directData.holoMaps 104
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers104,holoSigns104) (by decide +kernel)

theorem holo_representative_code104 : directData.holoMaps[104]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers104 holoSigns104 holo_map_data_code104

theorem holo_numbers_code104 : directData.holoMaps[104]!.pairNumbers = holoNumbers104 :=
  map_numbers_of_tuple _ 3 holoNumbers104 holoSigns104 holo_map_data_code104

theorem holo_signs_code104 : directData.holoMaps[104]!.signs = holoSigns104 :=
  map_signs_of_tuple _ 3 holoNumbers104 holoSigns104 holo_map_data_code104

theorem holo_dimension_code104 :
    ((holoCoordinates directData).gram 104).dimension = 9 :=
  holo_dimension_of_queries directData 104 3 9
    holo_representative_code104 holo_gram_dimension003

theorem holo_shape_code104 :
    directData.holoMaps[104]!.representative < 5 ∧
      directData.holoMaps[104]!.signs.size = directData.holoMaps[104]!.pairNumbers.size ∧
      directData.holoMaps[104]!.pairNumbers.size =
        ((holoCoordinates directData).gram 104).dimension := by
  apply holo_shape_of_queries directData 104 3 9
    holo_representative_code104 (by decide)
  · rw [holo_signs_code104]
    decide
  · rw [holo_numbers_code104]
    decide
  · exact holo_gram_dimension003

def mixedNumbers104 : Array Nat := #[103, 835, 901, 971, 1037, 637, 370, 2023, 2089, 2159, 2225, 2413, 2350, 2287, 1630, 1960, 1168, 1498]
def mixedSigns104 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code104 :
    (directData.mixedMaps[104]!.representative,
      directData.mixedMaps[104]!.pairNumbers,
      directData.mixedMaps[104]!.signs) =
        (3,mixedNumbers104,mixedSigns104) := by
  exact projection_of_list_query directData.mixedMaps 104
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers104,mixedSigns104) (by decide +kernel)

theorem mixed_representative_code104 : directData.mixedMaps[104]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers104 mixedSigns104 mixed_map_data_code104

theorem mixed_numbers_code104 : directData.mixedMaps[104]!.pairNumbers = mixedNumbers104 :=
  map_numbers_of_tuple _ 3 mixedNumbers104 mixedSigns104 mixed_map_data_code104

theorem mixed_signs_code104 : directData.mixedMaps[104]!.signs = mixedSigns104 :=
  map_signs_of_tuple _ 3 mixedNumbers104 mixedSigns104 mixed_map_data_code104

theorem mixed_dimension_code104 :
    ((mixedCoordinates directData).gram 104).dimension = 18 :=
  mixed_dimension_of_queries directData 104 3 18
    mixed_representative_code104 mixed_gram_dimension003

theorem mixed_shape_code104 :
    directData.mixedMaps[104]!.representative < 5 ∧
      directData.mixedMaps[104]!.signs.size = directData.mixedMaps[104]!.pairNumbers.size ∧
      directData.mixedMaps[104]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 104).dimension := by
  apply mixed_shape_of_queries directData 104 3 18
    mixed_representative_code104 (by decide)
  · rw [mixed_signs_code104]
    decide
  · rw [mixed_numbers_code104]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers105 : Array Nat := #[826, 1624, 1784]
def holoSigns105 : Array Int := #[1, 1, 1]

theorem holo_map_data_code105 :
    (directData.holoMaps[105]!.representative,
      directData.holoMaps[105]!.pairNumbers,
      directData.holoMaps[105]!.signs) =
        (4,holoNumbers105,holoSigns105) := by
  exact projection_of_list_query directData.holoMaps 105
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers105,holoSigns105) (by decide +kernel)

theorem holo_representative_code105 : directData.holoMaps[105]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers105 holoSigns105 holo_map_data_code105

theorem holo_numbers_code105 : directData.holoMaps[105]!.pairNumbers = holoNumbers105 :=
  map_numbers_of_tuple _ 4 holoNumbers105 holoSigns105 holo_map_data_code105

theorem holo_signs_code105 : directData.holoMaps[105]!.signs = holoSigns105 :=
  map_signs_of_tuple _ 4 holoNumbers105 holoSigns105 holo_map_data_code105

theorem holo_dimension_code105 :
    ((holoCoordinates directData).gram 105).dimension = 3 :=
  holo_dimension_of_queries directData 105 4 3
    holo_representative_code105 holo_gram_dimension004

theorem holo_shape_code105 :
    directData.holoMaps[105]!.representative < 5 ∧
      directData.holoMaps[105]!.signs.size = directData.holoMaps[105]!.pairNumbers.size ∧
      directData.holoMaps[105]!.pairNumbers.size =
        ((holoCoordinates directData).gram 105).dimension := by
  apply holo_shape_of_queries directData 105 4 3
    holo_representative_code105 (by decide)
  · rw [holo_signs_code105]
    decide
  · rw [holo_numbers_code105]
    decide
  · exact holo_gram_dimension004

def mixedNumbers105 : Array Nat := #[917, 2120, 2450, 2582, 2912, 3095]
def mixedSigns105 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code105 :
    (directData.mixedMaps[105]!.representative,
      directData.mixedMaps[105]!.pairNumbers,
      directData.mixedMaps[105]!.signs) =
        (4,mixedNumbers105,mixedSigns105) := by
  exact projection_of_list_query directData.mixedMaps 105
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers105,mixedSigns105) (by decide +kernel)

theorem mixed_representative_code105 : directData.mixedMaps[105]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers105 mixedSigns105 mixed_map_data_code105

theorem mixed_numbers_code105 : directData.mixedMaps[105]!.pairNumbers = mixedNumbers105 :=
  map_numbers_of_tuple _ 4 mixedNumbers105 mixedSigns105 mixed_map_data_code105

theorem mixed_signs_code105 : directData.mixedMaps[105]!.signs = mixedSigns105 :=
  map_signs_of_tuple _ 4 mixedNumbers105 mixedSigns105 mixed_map_data_code105

theorem mixed_dimension_code105 :
    ((mixedCoordinates directData).gram 105).dimension = 6 :=
  mixed_dimension_of_queries directData 105 4 6
    mixed_representative_code105 mixed_gram_dimension004

theorem mixed_shape_code105 :
    directData.mixedMaps[105]!.representative < 5 ∧
      directData.mixedMaps[105]!.signs.size = directData.mixedMaps[105]!.pairNumbers.size ∧
      directData.mixedMaps[105]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 105).dimension := by
  apply mixed_shape_of_queries directData 105 4 6
    mixed_representative_code105 (by decide)
  · rw [mixed_signs_code105]
    decide
  · rw [mixed_numbers_code105]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers106 : Array Nat := #[95, 750, 803, 859, 910, 585, 348, 1022, 1252]
def holoSigns106 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code106 :
    (directData.holoMaps[106]!.representative,
      directData.holoMaps[106]!.pairNumbers,
      directData.holoMaps[106]!.signs) =
        (3,holoNumbers106,holoSigns106) := by
  exact projection_of_list_query directData.holoMaps 106
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers106,holoSigns106) (by decide +kernel)

theorem holo_representative_code106 : directData.holoMaps[106]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers106 holoSigns106 holo_map_data_code106

theorem holo_numbers_code106 : directData.holoMaps[106]!.pairNumbers = holoNumbers106 :=
  map_numbers_of_tuple _ 3 holoNumbers106 holoSigns106 holo_map_data_code106

theorem holo_signs_code106 : directData.holoMaps[106]!.signs = holoSigns106 :=
  map_signs_of_tuple _ 3 holoNumbers106 holoSigns106 holo_map_data_code106

theorem holo_dimension_code106 :
    ((holoCoordinates directData).gram 106).dimension = 9 :=
  holo_dimension_of_queries directData 106 3 9
    holo_representative_code106 holo_gram_dimension003

theorem holo_shape_code106 :
    directData.holoMaps[106]!.representative < 5 ∧
      directData.holoMaps[106]!.signs.size = directData.holoMaps[106]!.pairNumbers.size ∧
      directData.holoMaps[106]!.pairNumbers.size =
        ((holoCoordinates directData).gram 106).dimension := by
  apply holo_shape_of_queries directData 106 3 9
    holo_representative_code106 (by decide)
  · rw [holo_signs_code106]
    decide
  · rw [holo_numbers_code106]
    decide
  · exact holo_gram_dimension003

def mixedNumbers106 : Array Nat := #[96, 828, 894, 964, 1030, 630, 363, 1554, 1620, 1690, 1756, 1944, 1881, 1818, 1175, 1505, 2099, 2429]
def mixedSigns106 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code106 :
    (directData.mixedMaps[106]!.representative,
      directData.mixedMaps[106]!.pairNumbers,
      directData.mixedMaps[106]!.signs) =
        (3,mixedNumbers106,mixedSigns106) := by
  exact projection_of_list_query directData.mixedMaps 106
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers106,mixedSigns106) (by decide +kernel)

theorem mixed_representative_code106 : directData.mixedMaps[106]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers106 mixedSigns106 mixed_map_data_code106

theorem mixed_numbers_code106 : directData.mixedMaps[106]!.pairNumbers = mixedNumbers106 :=
  map_numbers_of_tuple _ 3 mixedNumbers106 mixedSigns106 mixed_map_data_code106

theorem mixed_signs_code106 : directData.mixedMaps[106]!.signs = mixedSigns106 :=
  map_signs_of_tuple _ 3 mixedNumbers106 mixedSigns106 mixed_map_data_code106

theorem mixed_dimension_code106 :
    ((mixedCoordinates directData).gram 106).dimension = 18 :=
  mixed_dimension_of_queries directData 106 3 18
    mixed_representative_code106 mixed_gram_dimension003

theorem mixed_shape_code106 :
    directData.mixedMaps[106]!.representative < 5 ∧
      directData.mixedMaps[106]!.signs.size = directData.mixedMaps[106]!.pairNumbers.size ∧
      directData.mixedMaps[106]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 106).dimension := by
  apply mixed_shape_of_queries directData 106 3 18
    mixed_representative_code106 (by decide)
  · rw [mixed_signs_code106]
    decide
  · rw [mixed_numbers_code106]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
