/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/FactsPart00.holo_map_data_code064
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers065 : Array Nat := #[43, 763, 818, 872, 925, 1265, 1553, 1792, 541, 300, 2084, 2177, 2167, 2153]
def holoSigns065 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code065 :
    (directData.holoMaps[65]!.representative,
      directData.holoMaps[65]!.pairNumbers,
      directData.holoMaps[65]!.signs) =
        (2,holoNumbers065,holoSigns065) := by
  exact projection_of_list_query directData.holoMaps 65
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers065,holoSigns065) (by decide +kernel)

theorem holo_representative_code065 : directData.holoMaps[65]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers065 holoSigns065 holo_map_data_code065

theorem holo_numbers_code065 : directData.holoMaps[65]!.pairNumbers = holoNumbers065 :=
  map_numbers_of_tuple _ 2 holoNumbers065 holoSigns065 holo_map_data_code065

theorem holo_signs_code065 : directData.holoMaps[65]!.signs = holoSigns065 :=
  map_signs_of_tuple _ 2 holoNumbers065 holoSigns065 holo_map_data_code065

theorem holo_dimension_code065 :
    ((holoCoordinates directData).gram 65).dimension = 14 :=
  holo_dimension_of_queries directData 65 2 14
    holo_representative_code065 holo_gram_dimension002

theorem holo_shape_code065 :
    directData.holoMaps[65]!.representative < 5 ∧
      directData.holoMaps[65]!.signs.size = directData.holoMaps[65]!.pairNumbers.size ∧
      directData.holoMaps[65]!.pairNumbers.size =
        ((holoCoordinates directData).gram 65).dimension := by
  apply holo_shape_of_queries directData 65 2 14
    holo_representative_code065 (by decide)
  · rw [holo_signs_code065]
    decide
  · rw [holo_numbers_code065]
    decide
  · exact holo_gram_dimension002

def mixedNumbers065 : Array Nat := #[43, 841, 909, 977, 1045, 1518, 1988, 2458, 577, 310, 2491, 2559, 2627, 2695, 2970, 3044, 3118, 2881, 2818, 2755, 3212, 3608, 3545, 3479, 3872, 4268, 4205, 4139]
def mixedSigns065 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code065 :
    (directData.mixedMaps[65]!.representative,
      directData.mixedMaps[65]!.pairNumbers,
      directData.mixedMaps[65]!.signs) =
        (2,mixedNumbers065,mixedSigns065) := by
  exact projection_of_list_query directData.mixedMaps 65
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers065,mixedSigns065) (by decide +kernel)

theorem mixed_representative_code065 : directData.mixedMaps[65]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers065 mixedSigns065 mixed_map_data_code065

theorem mixed_numbers_code065 : directData.mixedMaps[65]!.pairNumbers = mixedNumbers065 :=
  map_numbers_of_tuple _ 2 mixedNumbers065 mixedSigns065 mixed_map_data_code065

theorem mixed_signs_code065 : directData.mixedMaps[65]!.signs = mixedSigns065 :=
  map_signs_of_tuple _ 2 mixedNumbers065 mixedSigns065 mixed_map_data_code065

theorem mixed_dimension_code065 :
    ((mixedCoordinates directData).gram 65).dimension = 28 :=
  mixed_dimension_of_queries directData 65 2 28
    mixed_representative_code065 mixed_gram_dimension002

theorem mixed_shape_code065 :
    directData.mixedMaps[65]!.representative < 5 ∧
      directData.mixedMaps[65]!.signs.size = directData.mixedMaps[65]!.pairNumbers.size ∧
      directData.mixedMaps[65]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 65).dimension := by
  apply mixed_shape_of_queries directData 65 2 28
    mixed_representative_code065 (by decide)
  · rw [mixed_signs_code065]
    decide
  · rw [mixed_numbers_code065]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers066 : Array Nat := #[22, 742, 797, 851, 904, 1979, 2174, 2269, 520, 279, 1301, 1538, 1504, 1466]
def holoSigns066 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code066 :
    (directData.holoMaps[66]!.representative,
      directData.holoMaps[66]!.pairNumbers,
      directData.holoMaps[66]!.signs) =
        (2,holoNumbers066,holoSigns066) := by
  exact projection_of_list_query directData.holoMaps 66
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers066,holoSigns066) (by decide +kernel)

theorem holo_representative_code066 : directData.holoMaps[66]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers066 holoSigns066 holo_map_data_code066

theorem holo_numbers_code066 : directData.holoMaps[66]!.pairNumbers = holoNumbers066 :=
  map_numbers_of_tuple _ 2 holoNumbers066 holoSigns066 holo_map_data_code066

theorem holo_signs_code066 : directData.holoMaps[66]!.signs = holoSigns066 :=
  map_signs_of_tuple _ 2 holoNumbers066 holoSigns066 holo_map_data_code066

theorem holo_dimension_code066 :
    ((holoCoordinates directData).gram 66).dimension = 14 :=
  holo_dimension_of_queries directData 66 2 14
    holo_representative_code066 holo_gram_dimension002

theorem holo_shape_code066 :
    directData.holoMaps[66]!.representative < 5 ∧
      directData.holoMaps[66]!.signs.size = directData.holoMaps[66]!.pairNumbers.size ∧
      directData.holoMaps[66]!.pairNumbers.size =
        ((holoCoordinates directData).gram 66).dimension := by
  apply holo_shape_of_queries directData 66 2 14
    holo_representative_code066 (by decide)
  · rw [holo_signs_code066]
    decide
  · rw [holo_numbers_code066]
    decide
  · exact holo_gram_dimension002

def mixedNumbers066 : Array Nat := #[22, 820, 888, 956, 1024, 2925, 3605, 4285, 556, 289, 1084, 1152, 1220, 1288, 2991, 3671, 4351, 1474, 1411, 1348, 1577, 1973, 1910, 1844, 2039, 2435, 2372, 2306]
def mixedSigns066 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code066 :
    (directData.mixedMaps[66]!.representative,
      directData.mixedMaps[66]!.pairNumbers,
      directData.mixedMaps[66]!.signs) =
        (2,mixedNumbers066,mixedSigns066) := by
  exact projection_of_list_query directData.mixedMaps 66
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers066,mixedSigns066) (by decide +kernel)

theorem mixed_representative_code066 : directData.mixedMaps[66]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers066 mixedSigns066 mixed_map_data_code066

theorem mixed_numbers_code066 : directData.mixedMaps[66]!.pairNumbers = mixedNumbers066 :=
  map_numbers_of_tuple _ 2 mixedNumbers066 mixedSigns066 mixed_map_data_code066

theorem mixed_signs_code066 : directData.mixedMaps[66]!.signs = mixedSigns066 :=
  map_signs_of_tuple _ 2 mixedNumbers066 mixedSigns066 mixed_map_data_code066

theorem mixed_dimension_code066 :
    ((mixedCoordinates directData).gram 66).dimension = 28 :=
  mixed_dimension_of_queries directData 66 2 28
    mixed_representative_code066 mixed_gram_dimension002

theorem mixed_shape_code066 :
    directData.mixedMaps[66]!.representative < 5 ∧
      directData.mixedMaps[66]!.signs.size = directData.mixedMaps[66]!.pairNumbers.size ∧
      directData.mixedMaps[66]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 66).dimension := by
  apply mixed_shape_of_queries directData 66 2 28
    mixed_representative_code066 (by decide)
  · rw [mixed_signs_code066]
    decide
  · rw [mixed_numbers_code066]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers067 : Array Nat := #[770, 979, 1258, 1217, 1172, 1554, 1791, 2184, 2196]
def holoSigns067 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code067 :
    (directData.holoMaps[67]!.representative,
      directData.holoMaps[67]!.pairNumbers,
      directData.holoMaps[67]!.signs) =
        (3,holoNumbers067,holoSigns067) := by
  exact projection_of_list_query directData.holoMaps 67
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers067,holoSigns067) (by decide +kernel)

theorem holo_representative_code067 : directData.holoMaps[67]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers067 holoSigns067 holo_map_data_code067

theorem holo_numbers_code067 : directData.holoMaps[67]!.pairNumbers = holoNumbers067 :=
  map_numbers_of_tuple _ 3 holoNumbers067 holoSigns067 holo_map_data_code067

theorem holo_signs_code067 : directData.holoMaps[67]!.signs = holoSigns067 :=
  map_signs_of_tuple _ 3 holoNumbers067 holoSigns067 holo_map_data_code067

theorem holo_dimension_code067 :
    ((holoCoordinates directData).gram 67).dimension = 9 :=
  holo_dimension_of_queries directData 67 3 9
    holo_representative_code067 holo_gram_dimension003

theorem holo_shape_code067 :
    directData.holoMaps[67]!.representative < 5 ∧
      directData.holoMaps[67]!.signs.size = directData.holoMaps[67]!.pairNumbers.size ∧
      directData.holoMaps[67]!.pairNumbers.size =
        ((holoCoordinates directData).gram 67).dimension := by
  apply holo_shape_of_queries directData 67 3 9
    holo_representative_code067 (by decide)
  · rw [holo_signs_code067]
    decide
  · rw [holo_numbers_code067]
    decide
  · exact holo_gram_dimension003

def mixedNumbers067 : Array Nat := #[848, 1115, 1511, 1448, 1382, 1989, 2457, 2501, 2897, 2834, 2768, 2960, 3051, 3111, 3615, 3681, 4275, 4341]
def mixedSigns067 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code067 :
    (directData.mixedMaps[67]!.representative,
      directData.mixedMaps[67]!.pairNumbers,
      directData.mixedMaps[67]!.signs) =
        (3,mixedNumbers067,mixedSigns067) := by
  exact projection_of_list_query directData.mixedMaps 67
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers067,mixedSigns067) (by decide +kernel)

theorem mixed_representative_code067 : directData.mixedMaps[67]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers067 mixedSigns067 mixed_map_data_code067

theorem mixed_numbers_code067 : directData.mixedMaps[67]!.pairNumbers = mixedNumbers067 :=
  map_numbers_of_tuple _ 3 mixedNumbers067 mixedSigns067 mixed_map_data_code067

theorem mixed_signs_code067 : directData.mixedMaps[67]!.signs = mixedSigns067 :=
  map_signs_of_tuple _ 3 mixedNumbers067 mixedSigns067 mixed_map_data_code067

theorem mixed_dimension_code067 :
    ((mixedCoordinates directData).gram 67).dimension = 18 :=
  mixed_dimension_of_queries directData 67 3 18
    mixed_representative_code067 mixed_gram_dimension003

theorem mixed_shape_code067 :
    directData.mixedMaps[67]!.representative < 5 ∧
      directData.mixedMaps[67]!.signs.size = directData.mixedMaps[67]!.pairNumbers.size ∧
      directData.mixedMaps[67]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 67).dimension := by
  apply mixed_shape_of_queries directData 67 3 18
    mixed_representative_code067 (by decide)
  · rw [mixed_signs_code067]
    decide
  · rw [mixed_numbers_code067]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers068 : Array Nat := #[8, 75, 141, 206, 957, 1293, 1580, 1818, 2073, 2228, 270, 333, 395, 456, 1152, 1460, 1719, 1929, 2144, 2259]
def holoSigns068 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code068 :
    (directData.holoMaps[68]!.representative,
      directData.holoMaps[68]!.pairNumbers,
      directData.holoMaps[68]!.signs) =
        (1,holoNumbers068,holoSigns068) := by
  exact projection_of_list_query directData.holoMaps 68
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers068,holoSigns068) (by decide +kernel)

theorem holo_representative_code068 : directData.holoMaps[68]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers068 holoSigns068 holo_map_data_code068

theorem holo_numbers_code068 : directData.holoMaps[68]!.pairNumbers = holoNumbers068 :=
  map_numbers_of_tuple _ 1 holoNumbers068 holoSigns068 holo_map_data_code068

theorem holo_signs_code068 : directData.holoMaps[68]!.signs = holoSigns068 :=
  map_signs_of_tuple _ 1 holoNumbers068 holoSigns068 holo_map_data_code068

theorem holo_dimension_code068 :
    ((holoCoordinates directData).gram 68).dimension = 20 :=
  holo_dimension_of_queries directData 68 1 20
    holo_representative_code068 holo_gram_dimension001

theorem holo_shape_code068 :
    directData.holoMaps[68]!.representative < 5 ∧
      directData.holoMaps[68]!.signs.size = directData.holoMaps[68]!.pairNumbers.size ∧
      directData.holoMaps[68]!.pairNumbers.size =
        ((holoCoordinates directData).gram 68).dimension := by
  apply holo_shape_of_queries directData 68 1 20
    holo_representative_code068 (by decide)
  · rw [holo_signs_code068]
    decide
  · rw [holo_numbers_code068]
    decide
  · exact holo_gram_dimension001

def mixedNumbers068 : Array Nat := #[8, 76, 144, 212, 1093, 1569, 2045, 2521, 3201, 3881, 536, 604, 672, 740, 1423, 1899, 2375, 2851, 3531, 4211, 280, 348, 416, 484, 1362, 1838, 2314, 2790, 3470, 4150, 808, 876, 944, 1012, 1494, 1970, 2446, 2922, 3602, 4282]
def mixedSigns068 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code068 :
    (directData.mixedMaps[68]!.representative,
      directData.mixedMaps[68]!.pairNumbers,
      directData.mixedMaps[68]!.signs) =
        (1,mixedNumbers068,mixedSigns068) := by
  exact projection_of_list_query directData.mixedMaps 68
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers068,mixedSigns068) (by decide +kernel)

theorem mixed_representative_code068 : directData.mixedMaps[68]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers068 mixedSigns068 mixed_map_data_code068

theorem mixed_numbers_code068 : directData.mixedMaps[68]!.pairNumbers = mixedNumbers068 :=
  map_numbers_of_tuple _ 1 mixedNumbers068 mixedSigns068 mixed_map_data_code068

theorem mixed_signs_code068 : directData.mixedMaps[68]!.signs = mixedSigns068 :=
  map_signs_of_tuple _ 1 mixedNumbers068 mixedSigns068 mixed_map_data_code068

theorem mixed_dimension_code068 :
    ((mixedCoordinates directData).gram 68).dimension = 40 :=
  mixed_dimension_of_queries directData 68 1 40
    mixed_representative_code068 mixed_gram_dimension001

theorem mixed_shape_code068 :
    directData.mixedMaps[68]!.representative < 5 ∧
      directData.mixedMaps[68]!.signs.size = directData.mixedMaps[68]!.pairNumbers.size ∧
      directData.mixedMaps[68]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 68).dimension := by
  apply mixed_shape_of_queries directData 68 1 40
    mixed_representative_code068 (by decide)
  · rw [mixed_signs_code068]
    decide
  · rw [mixed_numbers_code068]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers069 : Array Nat := #[42, 537, 596, 654, 711, 1220, 1515, 1761, 301, 767, 2083, 2163, 2154, 2181]
def holoSigns069 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code069 :
    (directData.holoMaps[69]!.representative,
      directData.holoMaps[69]!.pairNumbers,
      directData.holoMaps[69]!.signs) =
        (2,holoNumbers069,holoSigns069) := by
  exact projection_of_list_query directData.holoMaps 69
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers069,holoSigns069) (by decide +kernel)

theorem holo_representative_code069 : directData.holoMaps[69]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers069 holoSigns069 holo_map_data_code069

theorem holo_numbers_code069 : directData.holoMaps[69]!.pairNumbers = holoNumbers069 :=
  map_numbers_of_tuple _ 2 holoNumbers069 holoSigns069 holo_map_data_code069

theorem holo_signs_code069 : directData.holoMaps[69]!.signs = holoSigns069 :=
  map_signs_of_tuple _ 2 holoNumbers069 holoSigns069 holo_map_data_code069

theorem holo_dimension_code069 :
    ((holoCoordinates directData).gram 69).dimension = 14 :=
  holo_dimension_of_queries directData 69 2 14
    holo_representative_code069 holo_gram_dimension002

theorem holo_shape_code069 :
    directData.holoMaps[69]!.representative < 5 ∧
      directData.holoMaps[69]!.signs.size = directData.holoMaps[69]!.pairNumbers.size ∧
      directData.holoMaps[69]!.pairNumbers.size =
        ((holoCoordinates directData).gram 69).dimension := by
  apply holo_shape_of_queries directData 69 2 14
    holo_representative_code069 (by decide)
  · rw [holo_signs_code069]
    decide
  · rw [holo_numbers_code069]
    decide
  · exact holo_gram_dimension002

def mixedNumbers069 : Array Nat := #[42, 573, 641, 709, 777, 1451, 1921, 2391, 311, 845, 2487, 2555, 2623, 2691, 2969, 3043, 3117, 2814, 2759, 2885, 3211, 3541, 3480, 3612, 3871, 4201, 4140, 4272]
def mixedSigns069 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code069 :
    (directData.mixedMaps[69]!.representative,
      directData.mixedMaps[69]!.pairNumbers,
      directData.mixedMaps[69]!.signs) =
        (2,mixedNumbers069,mixedSigns069) := by
  exact projection_of_list_query directData.mixedMaps 69
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers069,mixedSigns069) (by decide +kernel)

theorem mixed_representative_code069 : directData.mixedMaps[69]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers069 mixedSigns069 mixed_map_data_code069

theorem mixed_numbers_code069 : directData.mixedMaps[69]!.pairNumbers = mixedNumbers069 :=
  map_numbers_of_tuple _ 2 mixedNumbers069 mixedSigns069 mixed_map_data_code069

theorem mixed_signs_code069 : directData.mixedMaps[69]!.signs = mixedSigns069 :=
  map_signs_of_tuple _ 2 mixedNumbers069 mixedSigns069 mixed_map_data_code069

theorem mixed_dimension_code069 :
    ((mixedCoordinates directData).gram 69).dimension = 28 :=
  mixed_dimension_of_queries directData 69 2 28
    mixed_representative_code069 mixed_gram_dimension002

theorem mixed_shape_code069 :
    directData.mixedMaps[69]!.representative < 5 ∧
      directData.mixedMaps[69]!.signs.size = directData.mixedMaps[69]!.pairNumbers.size ∧
      directData.mixedMaps[69]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 69).dimension := by
  apply mixed_shape_of_queries directData 69 2 28
    mixed_representative_code069 (by decide)
  · rw [mixed_signs_code069]
    decide
  · rw [mixed_numbers_code069]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers070 : Array Nat := #[21, 516, 575, 633, 690, 1955, 2160, 2265, 280, 746, 1300, 1500, 1467, 1542]
def holoSigns070 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code070 :
    (directData.holoMaps[70]!.representative,
      directData.holoMaps[70]!.pairNumbers,
      directData.holoMaps[70]!.signs) =
        (2,holoNumbers070,holoSigns070) := by
  exact projection_of_list_query directData.holoMaps 70
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers070,holoSigns070) (by decide +kernel)

theorem holo_representative_code070 : directData.holoMaps[70]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers070 holoSigns070 holo_map_data_code070

theorem holo_numbers_code070 : directData.holoMaps[70]!.pairNumbers = holoNumbers070 :=
  map_numbers_of_tuple _ 2 holoNumbers070 holoSigns070 holo_map_data_code070

theorem holo_signs_code070 : directData.holoMaps[70]!.signs = holoSigns070 :=
  map_signs_of_tuple _ 2 holoNumbers070 holoSigns070 holo_map_data_code070

theorem holo_dimension_code070 :
    ((holoCoordinates directData).gram 70).dimension = 14 :=
  holo_dimension_of_queries directData 70 2 14
    holo_representative_code070 holo_gram_dimension002

theorem holo_shape_code070 :
    directData.holoMaps[70]!.representative < 5 ∧
      directData.holoMaps[70]!.signs.size = directData.holoMaps[70]!.pairNumbers.size ∧
      directData.holoMaps[70]!.pairNumbers.size =
        ((holoCoordinates directData).gram 70).dimension := by
  apply holo_shape_of_queries directData 70 2 14
    holo_representative_code070 (by decide)
  · rw [holo_signs_code070]
    decide
  · rw [holo_numbers_code070]
    decide
  · exact holo_gram_dimension002

def mixedNumbers070 : Array Nat := #[21, 552, 620, 688, 756, 2858, 3538, 4218, 290, 824, 1080, 1148, 1216, 1284, 2990, 3670, 4350, 1407, 1352, 1478, 1576, 1906, 1845, 1977, 2038, 2368, 2307, 2439]
def mixedSigns070 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code070 :
    (directData.mixedMaps[70]!.representative,
      directData.mixedMaps[70]!.pairNumbers,
      directData.mixedMaps[70]!.signs) =
        (2,mixedNumbers070,mixedSigns070) := by
  exact projection_of_list_query directData.mixedMaps 70
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers070,mixedSigns070) (by decide +kernel)

theorem mixed_representative_code070 : directData.mixedMaps[70]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers070 mixedSigns070 mixed_map_data_code070

theorem mixed_numbers_code070 : directData.mixedMaps[70]!.pairNumbers = mixedNumbers070 :=
  map_numbers_of_tuple _ 2 mixedNumbers070 mixedSigns070 mixed_map_data_code070

theorem mixed_signs_code070 : directData.mixedMaps[70]!.signs = mixedSigns070 :=
  map_signs_of_tuple _ 2 mixedNumbers070 mixedSigns070 mixed_map_data_code070

theorem mixed_dimension_code070 :
    ((mixedCoordinates directData).gram 70).dimension = 28 :=
  mixed_dimension_of_queries directData 70 2 28
    mixed_representative_code070 mixed_gram_dimension002

theorem mixed_shape_code070 :
    directData.mixedMaps[70]!.representative < 5 ∧
      directData.mixedMaps[70]!.signs.size = directData.mixedMaps[70]!.pairNumbers.size ∧
      directData.mixedMaps[70]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 70).dimension := by
  apply mixed_shape_of_queries directData 70 2 28
    mixed_representative_code070 (by decide)
  · rw [mixed_signs_code070]
    decide
  · rw [mixed_numbers_code070]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers071 : Array Nat := #[544, 978, 1213, 1173, 1262, 1516, 1760, 2170, 2195]
def holoSigns071 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code071 :
    (directData.holoMaps[71]!.representative,
      directData.holoMaps[71]!.pairNumbers,
      directData.holoMaps[71]!.signs) =
        (3,holoNumbers071,holoSigns071) := by
  exact projection_of_list_query directData.holoMaps 71
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers071,holoSigns071) (by decide +kernel)

theorem holo_representative_code071 : directData.holoMaps[71]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers071 holoSigns071 holo_map_data_code071

theorem holo_numbers_code071 : directData.holoMaps[71]!.pairNumbers = holoNumbers071 :=
  map_numbers_of_tuple _ 3 holoNumbers071 holoSigns071 holo_map_data_code071

theorem holo_signs_code071 : directData.holoMaps[71]!.signs = holoSigns071 :=
  map_signs_of_tuple _ 3 holoNumbers071 holoSigns071 holo_map_data_code071

theorem holo_dimension_code071 :
    ((holoCoordinates directData).gram 71).dimension = 9 :=
  holo_dimension_of_queries directData 71 3 9
    holo_representative_code071 holo_gram_dimension003

theorem holo_shape_code071 :
    directData.holoMaps[71]!.representative < 5 ∧
      directData.holoMaps[71]!.signs.size = directData.holoMaps[71]!.pairNumbers.size ∧
      directData.holoMaps[71]!.pairNumbers.size =
        ((holoCoordinates directData).gram 71).dimension := by
  apply holo_shape_of_queries directData 71 3 9
    holo_representative_code071 (by decide)
  · rw [holo_signs_code071]
    decide
  · rw [holo_numbers_code071]
    decide
  · exact holo_gram_dimension003

def mixedNumbers071 : Array Nat := #[580, 1114, 1444, 1383, 1515, 1922, 2390, 2500, 2830, 2769, 2901, 2956, 3050, 3110, 3548, 3680, 4208, 4340]
def mixedSigns071 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code071 :
    (directData.mixedMaps[71]!.representative,
      directData.mixedMaps[71]!.pairNumbers,
      directData.mixedMaps[71]!.signs) =
        (3,mixedNumbers071,mixedSigns071) := by
  exact projection_of_list_query directData.mixedMaps 71
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers071,mixedSigns071) (by decide +kernel)

theorem mixed_representative_code071 : directData.mixedMaps[71]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers071 mixedSigns071 mixed_map_data_code071

theorem mixed_numbers_code071 : directData.mixedMaps[71]!.pairNumbers = mixedNumbers071 :=
  map_numbers_of_tuple _ 3 mixedNumbers071 mixedSigns071 mixed_map_data_code071

theorem mixed_signs_code071 : directData.mixedMaps[71]!.signs = mixedSigns071 :=
  map_signs_of_tuple _ 3 mixedNumbers071 mixedSigns071 mixed_map_data_code071

theorem mixed_dimension_code071 :
    ((mixedCoordinates directData).gram 71).dimension = 18 :=
  mixed_dimension_of_queries directData 71 3 18
    mixed_representative_code071 mixed_gram_dimension003

theorem mixed_shape_code071 :
    directData.mixedMaps[71]!.representative < 5 ∧
      directData.mixedMaps[71]!.signs.size = directData.mixedMaps[71]!.pairNumbers.size ∧
      directData.mixedMaps[71]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 71).dimension := by
  apply mixed_shape_of_queries directData 71 3 18
    mixed_representative_code071 (by decide)
  · rw [mixed_signs_code071]
    decide
  · rw [mixed_numbers_code071]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers072 : Array Nat := #[13, 78, 1008, 1337, 1617, 1848, 2093, 2238, 146, 209, 328, 267, 451, 392]
def holoSigns072 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code072 :
    (directData.holoMaps[72]!.representative,
      directData.holoMaps[72]!.pairNumbers,
      directData.holoMaps[72]!.signs) =
        (2,holoNumbers072,holoSigns072) := by
  exact projection_of_list_query directData.holoMaps 72
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers072,holoSigns072) (by decide +kernel)

theorem holo_representative_code072 : directData.holoMaps[72]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers072 holoSigns072 holo_map_data_code072

theorem holo_numbers_code072 : directData.holoMaps[72]!.pairNumbers = holoNumbers072 :=
  map_numbers_of_tuple _ 2 holoNumbers072 holoSigns072 holo_map_data_code072

theorem holo_signs_code072 : directData.holoMaps[72]!.signs = holoSigns072 :=
  map_signs_of_tuple _ 2 holoNumbers072 holoSigns072 holo_map_data_code072

theorem holo_dimension_code072 :
    ((holoCoordinates directData).gram 72).dimension = 14 :=
  holo_dimension_of_queries directData 72 2 14
    holo_representative_code072 holo_gram_dimension002

theorem holo_shape_code072 :
    directData.holoMaps[72]!.representative < 5 ∧
      directData.holoMaps[72]!.signs.size = directData.holoMaps[72]!.pairNumbers.size ∧
      directData.holoMaps[72]!.pairNumbers.size =
        ((holoCoordinates directData).gram 72).dimension := by
  apply holo_shape_of_queries directData 72 2 14
    holo_representative_code072 (by decide)
  · rw [holo_signs_code072]
    decide
  · rw [holo_numbers_code072]
    decide
  · exact holo_gram_dimension002

def mixedNumbers072 : Array Nat := #[13, 79, 1161, 1637, 2113, 2589, 3269, 3949, 149, 215, 805, 1491, 1967, 2443, 2919, 3599, 4279, 871, 941, 1007, 541, 607, 677, 743, 277, 343, 413, 479]
def mixedSigns072 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code072 :
    (directData.mixedMaps[72]!.representative,
      directData.mixedMaps[72]!.pairNumbers,
      directData.mixedMaps[72]!.signs) =
        (2,mixedNumbers072,mixedSigns072) := by
  exact projection_of_list_query directData.mixedMaps 72
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers072,mixedSigns072) (by decide +kernel)

theorem mixed_representative_code072 : directData.mixedMaps[72]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers072 mixedSigns072 mixed_map_data_code072

theorem mixed_numbers_code072 : directData.mixedMaps[72]!.pairNumbers = mixedNumbers072 :=
  map_numbers_of_tuple _ 2 mixedNumbers072 mixedSigns072 mixed_map_data_code072

theorem mixed_signs_code072 : directData.mixedMaps[72]!.signs = mixedSigns072 :=
  map_signs_of_tuple _ 2 mixedNumbers072 mixedSigns072 mixed_map_data_code072

theorem mixed_dimension_code072 :
    ((mixedCoordinates directData).gram 72).dimension = 28 :=
  mixed_dimension_of_queries directData 72 2 28
    mixed_representative_code072 mixed_gram_dimension002

theorem mixed_shape_code072 :
    directData.mixedMaps[72]!.representative < 5 ∧
      directData.mixedMaps[72]!.signs.size = directData.mixedMaps[72]!.pairNumbers.size ∧
      directData.mixedMaps[72]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 72).dimension := by
  apply mixed_shape_of_queries directData 72 2 28
    mixed_representative_code072 (by decide)
  · rw [mixed_signs_code072]
    decide
  · rw [mixed_numbers_code072]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers073 : Array Nat := #[109, 764, 817, 873, 924, 599, 362, 2103, 2178]
def holoSigns073 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code073 :
    (directData.holoMaps[73]!.representative,
      directData.holoMaps[73]!.pairNumbers,
      directData.holoMaps[73]!.signs) =
        (3,holoNumbers073,holoSigns073) := by
  exact projection_of_list_query directData.holoMaps 73
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers073,holoSigns073) (by decide +kernel)

theorem holo_representative_code073 : directData.holoMaps[73]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers073 holoSigns073 holo_map_data_code073

theorem holo_numbers_code073 : directData.holoMaps[73]!.pairNumbers = holoNumbers073 :=
  map_numbers_of_tuple _ 3 holoNumbers073 holoSigns073 holo_map_data_code073

theorem holo_signs_code073 : directData.holoMaps[73]!.signs = holoSigns073 :=
  map_signs_of_tuple _ 3 holoNumbers073 holoSigns073 holo_map_data_code073

theorem holo_dimension_code073 :
    ((holoCoordinates directData).gram 73).dimension = 9 :=
  holo_dimension_of_queries directData 73 3 9
    holo_representative_code073 holo_gram_dimension003

theorem holo_shape_code073 :
    directData.holoMaps[73]!.representative < 5 ∧
      directData.holoMaps[73]!.signs.size = directData.holoMaps[73]!.pairNumbers.size ∧
      directData.holoMaps[73]!.pairNumbers.size =
        ((holoCoordinates directData).gram 73).dimension := by
  apply holo_shape_of_queries directData 73 3 9
    holo_representative_code073 (by decide)
  · rw [holo_signs_code073]
    decide
  · rw [holo_numbers_code073]
    decide
  · exact holo_gram_dimension003

def mixedNumbers073 : Array Nat := #[110, 842, 908, 978, 1044, 644, 377, 2492, 2558, 2628, 2694, 2882, 2819, 2756, 3279, 3609, 3939, 4269]
def mixedSigns073 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code073 :
    (directData.mixedMaps[73]!.representative,
      directData.mixedMaps[73]!.pairNumbers,
      directData.mixedMaps[73]!.signs) =
        (3,mixedNumbers073,mixedSigns073) := by
  exact projection_of_list_query directData.mixedMaps 73
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers073,mixedSigns073) (by decide +kernel)

theorem mixed_representative_code073 : directData.mixedMaps[73]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers073 mixedSigns073 mixed_map_data_code073

theorem mixed_numbers_code073 : directData.mixedMaps[73]!.pairNumbers = mixedNumbers073 :=
  map_numbers_of_tuple _ 3 mixedNumbers073 mixedSigns073 mixed_map_data_code073

theorem mixed_signs_code073 : directData.mixedMaps[73]!.signs = mixedSigns073 :=
  map_signs_of_tuple _ 3 mixedNumbers073 mixedSigns073 mixed_map_data_code073

theorem mixed_dimension_code073 :
    ((mixedCoordinates directData).gram 73).dimension = 18 :=
  mixed_dimension_of_queries directData 73 3 18
    mixed_representative_code073 mixed_gram_dimension003

theorem mixed_shape_code073 :
    directData.mixedMaps[73]!.representative < 5 ∧
      directData.mixedMaps[73]!.signs.size = directData.mixedMaps[73]!.pairNumbers.size ∧
      directData.mixedMaps[73]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 73).dimension := by
  apply mixed_shape_of_queries directData 73 3 18
    mixed_representative_code073 (by decide)
  · rw [mixed_signs_code073]
    decide
  · rw [mixed_numbers_code073]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers074 : Array Nat := #[88, 743, 796, 852, 903, 578, 341, 1344, 1539]
def holoSigns074 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code074 :
    (directData.holoMaps[74]!.representative,
      directData.holoMaps[74]!.pairNumbers,
      directData.holoMaps[74]!.signs) =
        (3,holoNumbers074,holoSigns074) := by
  exact projection_of_list_query directData.holoMaps 74
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers074,holoSigns074) (by decide +kernel)

theorem holo_representative_code074 : directData.holoMaps[74]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers074 holoSigns074 holo_map_data_code074

theorem holo_numbers_code074 : directData.holoMaps[74]!.pairNumbers = holoNumbers074 :=
  map_numbers_of_tuple _ 3 holoNumbers074 holoSigns074 holo_map_data_code074

theorem holo_signs_code074 : directData.holoMaps[74]!.signs = holoSigns074 :=
  map_signs_of_tuple _ 3 holoNumbers074 holoSigns074 holo_map_data_code074

theorem holo_dimension_code074 :
    ((holoCoordinates directData).gram 74).dimension = 9 :=
  holo_dimension_of_queries directData 74 3 9
    holo_representative_code074 holo_gram_dimension003

theorem holo_shape_code074 :
    directData.holoMaps[74]!.representative < 5 ∧
      directData.holoMaps[74]!.signs.size = directData.holoMaps[74]!.pairNumbers.size ∧
      directData.holoMaps[74]!.pairNumbers.size =
        ((holoCoordinates directData).gram 74).dimension := by
  apply holo_shape_of_queries directData 74 3 9
    holo_representative_code074 (by decide)
  · rw [holo_signs_code074]
    decide
  · rw [holo_numbers_code074]
    decide
  · exact holo_gram_dimension003

def mixedNumbers074 : Array Nat := #[89, 821, 887, 957, 1023, 623, 356, 1085, 1151, 1221, 1287, 1475, 1412, 1349, 1644, 1974, 2106, 2436]
def mixedSigns074 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code074 :
    (directData.mixedMaps[74]!.representative,
      directData.mixedMaps[74]!.pairNumbers,
      directData.mixedMaps[74]!.signs) =
        (3,mixedNumbers074,mixedSigns074) := by
  exact projection_of_list_query directData.mixedMaps 74
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers074,mixedSigns074) (by decide +kernel)

theorem mixed_representative_code074 : directData.mixedMaps[74]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers074 mixedSigns074 mixed_map_data_code074

theorem mixed_numbers_code074 : directData.mixedMaps[74]!.pairNumbers = mixedNumbers074 :=
  map_numbers_of_tuple _ 3 mixedNumbers074 mixedSigns074 mixed_map_data_code074

theorem mixed_signs_code074 : directData.mixedMaps[74]!.signs = mixedSigns074 :=
  map_signs_of_tuple _ 3 mixedNumbers074 mixedSigns074 mixed_map_data_code074

theorem mixed_dimension_code074 :
    ((mixedCoordinates directData).gram 74).dimension = 18 :=
  mixed_dimension_of_queries directData 74 3 18
    mixed_representative_code074 mixed_gram_dimension003

theorem mixed_shape_code074 :
    directData.mixedMaps[74]!.representative < 5 ∧
      directData.mixedMaps[74]!.signs.size = directData.mixedMaps[74]!.pairNumbers.size ∧
      directData.mixedMaps[74]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 74).dimension := by
  apply mixed_shape_of_queries directData 74 3 18
    mixed_representative_code074 (by decide)
  · rw [mixed_signs_code074]
    decide
  · rw [mixed_numbers_code074]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
