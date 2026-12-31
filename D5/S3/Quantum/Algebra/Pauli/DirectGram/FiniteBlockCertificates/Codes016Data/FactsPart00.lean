/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/FactsPart00.holo_map_data_code016
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers016 : Array Nat := #[57, 124, 190, 255, 319, 562, 789, 1000, 1330, 1611, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057]
def holoSigns016 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code016 :
    (directData.holoMaps[16]!.representative,
      directData.holoMaps[16]!.pairNumbers,
      directData.holoMaps[16]!.signs) =
        (1,holoNumbers016,holoSigns016) := by
  exact projection_of_list_query directData.holoMaps 16
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers016,holoSigns016) (by decide +kernel)

theorem holo_representative_code016 : directData.holoMaps[16]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers016 holoSigns016 holo_map_data_code016

theorem holo_numbers_code016 : directData.holoMaps[16]!.pairNumbers = holoNumbers016 :=
  map_numbers_of_tuple _ 1 holoNumbers016 holoSigns016 holo_map_data_code016

theorem holo_signs_code016 : directData.holoMaps[16]!.signs = holoSigns016 :=
  map_signs_of_tuple _ 1 holoNumbers016 holoSigns016 holo_map_data_code016

theorem holo_dimension_code016 :
    ((holoCoordinates directData).gram 16).dimension = 20 :=
  holo_dimension_of_queries directData 16 1 20
    holo_representative_code016 holo_gram_dimension001

theorem holo_shape_code016 :
    directData.holoMaps[16]!.representative < 5 ∧
      directData.holoMaps[16]!.signs.size = directData.holoMaps[16]!.pairNumbers.size ∧
      directData.holoMaps[16]!.pairNumbers.size =
        ((holoCoordinates directData).gram 16).dimension := by
  apply holo_shape_of_queries directData 16 1 20
    holo_representative_code016 (by decide)
  · rw [holo_signs_code016]
    decide
  · rw [holo_numbers_code016]
    decide
  · exact holo_gram_dimension001

def mixedNumbers016 : Array Nat := #[57, 125, 193, 261, 329, 598, 867, 1136, 1606, 2076, 3819, 3887, 3955, 4023, 4091, 4162, 4233, 4304, 4378, 4452, 3186, 3254, 3322, 3390, 3458, 3526, 3594, 3662, 3730, 3798, 2526, 2594, 2662, 2730, 2798, 2866, 2934, 3002, 3070, 3138]
def mixedSigns016 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code016 :
    (directData.mixedMaps[16]!.representative,
      directData.mixedMaps[16]!.pairNumbers,
      directData.mixedMaps[16]!.signs) =
        (1,mixedNumbers016,mixedSigns016) := by
  exact projection_of_list_query directData.mixedMaps 16
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers016,mixedSigns016) (by decide +kernel)

theorem mixed_representative_code016 : directData.mixedMaps[16]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers016 mixedSigns016 mixed_map_data_code016

theorem mixed_numbers_code016 : directData.mixedMaps[16]!.pairNumbers = mixedNumbers016 :=
  map_numbers_of_tuple _ 1 mixedNumbers016 mixedSigns016 mixed_map_data_code016

theorem mixed_signs_code016 : directData.mixedMaps[16]!.signs = mixedSigns016 :=
  map_signs_of_tuple _ 1 mixedNumbers016 mixedSigns016 mixed_map_data_code016

theorem mixed_dimension_code016 :
    ((mixedCoordinates directData).gram 16).dimension = 40 :=
  mixed_dimension_of_queries directData 16 1 40
    mixed_representative_code016 mixed_gram_dimension001

theorem mixed_shape_code016 :
    directData.mixedMaps[16]!.representative < 5 ∧
      directData.mixedMaps[16]!.signs.size = directData.mixedMaps[16]!.pairNumbers.size ∧
      directData.mixedMaps[16]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 16).dimension := by
  apply mixed_shape_of_queries directData 16 1 40
    mixed_representative_code016 (by decide)
  · rw [mixed_signs_code016]
    decide
  · rw [mixed_numbers_code016]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers017 : Array Nat := #[47, 114, 180, 245, 309, 552, 779, 990, 1320, 1601, 1833, 1863, 1892, 1920, 1947, 1973, 1998, 2022, 2045, 2067]
def holoSigns017 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code017 :
    (directData.holoMaps[17]!.representative,
      directData.holoMaps[17]!.pairNumbers,
      directData.holoMaps[17]!.signs) =
        (1,holoNumbers017,holoSigns017) := by
  exact projection_of_list_query directData.holoMaps 17
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers017,holoSigns017) (by decide +kernel)

theorem holo_representative_code017 : directData.holoMaps[17]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers017 holoSigns017 holo_map_data_code017

theorem holo_numbers_code017 : directData.holoMaps[17]!.pairNumbers = holoNumbers017 :=
  map_numbers_of_tuple _ 1 holoNumbers017 holoSigns017 holo_map_data_code017

theorem holo_signs_code017 : directData.holoMaps[17]!.signs = holoSigns017 :=
  map_signs_of_tuple _ 1 holoNumbers017 holoSigns017 holo_map_data_code017

theorem holo_dimension_code017 :
    ((holoCoordinates directData).gram 17).dimension = 20 :=
  holo_dimension_of_queries directData 17 1 20
    holo_representative_code017 holo_gram_dimension001

theorem holo_shape_code017 :
    directData.holoMaps[17]!.representative < 5 ∧
      directData.holoMaps[17]!.signs.size = directData.holoMaps[17]!.pairNumbers.size ∧
      directData.holoMaps[17]!.pairNumbers.size =
        ((holoCoordinates directData).gram 17).dimension := by
  apply holo_shape_of_queries directData 17 1 20
    holo_representative_code017 (by decide)
  · rw [holo_signs_code017]
    decide
  · rw [holo_numbers_code017]
    decide
  · exact holo_gram_dimension001

def mixedNumbers017 : Array Nat := #[47, 115, 183, 251, 319, 588, 857, 1126, 1596, 2066, 3149, 3217, 3285, 3353, 3421, 3492, 3563, 3634, 3708, 3782, 2536, 2604, 2672, 2740, 2808, 2876, 2944, 3012, 3080, 3148, 3856, 3924, 3992, 4060, 4128, 4196, 4264, 4332, 4400, 4468]
def mixedSigns017 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code017 :
    (directData.mixedMaps[17]!.representative,
      directData.mixedMaps[17]!.pairNumbers,
      directData.mixedMaps[17]!.signs) =
        (1,mixedNumbers017,mixedSigns017) := by
  exact projection_of_list_query directData.mixedMaps 17
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers017,mixedSigns017) (by decide +kernel)

theorem mixed_representative_code017 : directData.mixedMaps[17]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers017 mixedSigns017 mixed_map_data_code017

theorem mixed_numbers_code017 : directData.mixedMaps[17]!.pairNumbers = mixedNumbers017 :=
  map_numbers_of_tuple _ 1 mixedNumbers017 mixedSigns017 mixed_map_data_code017

theorem mixed_signs_code017 : directData.mixedMaps[17]!.signs = mixedSigns017 :=
  map_signs_of_tuple _ 1 mixedNumbers017 mixedSigns017 mixed_map_data_code017

theorem mixed_dimension_code017 :
    ((mixedCoordinates directData).gram 17).dimension = 40 :=
  mixed_dimension_of_queries directData 17 1 40
    mixed_representative_code017 mixed_gram_dimension001

theorem mixed_shape_code017 :
    directData.mixedMaps[17]!.representative < 5 ∧
      directData.mixedMaps[17]!.signs.size = directData.mixedMaps[17]!.pairNumbers.size ∧
      directData.mixedMaps[17]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 17).dimension := by
  apply mixed_shape_of_queries directData 17 1 40
    mixed_representative_code017 (by decide)
  · rw [mixed_signs_code017]
    decide
  · rw [mixed_numbers_code017]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers018 : Array Nat := #[64, 993, 1044, 1094, 1143, 1191, 1238, 1284, 1331, 1610, 2005, 1830, 2056, 2036]
def holoSigns018 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code018 :
    (directData.holoMaps[18]!.representative,
      directData.holoMaps[18]!.pairNumbers,
      directData.holoMaps[18]!.signs) =
        (2,holoNumbers018,holoSigns018) := by
  exact projection_of_list_query directData.holoMaps 18
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers018,holoSigns018) (by decide +kernel)

theorem holo_representative_code018 : directData.holoMaps[18]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers018 holoSigns018 holo_map_data_code018

theorem holo_numbers_code018 : directData.holoMaps[18]!.pairNumbers = holoNumbers018 :=
  map_numbers_of_tuple _ 2 holoNumbers018 holoSigns018 holo_map_data_code018

theorem holo_signs_code018 : directData.holoMaps[18]!.signs = holoSigns018 :=
  map_signs_of_tuple _ 2 holoNumbers018 holoSigns018 holo_map_data_code018

theorem holo_dimension_code018 :
    ((holoCoordinates directData).gram 18).dimension = 14 :=
  holo_dimension_of_queries directData 18 2 14
    holo_representative_code018 holo_gram_dimension002

theorem holo_shape_code018 :
    directData.holoMaps[18]!.representative < 5 ∧
      directData.holoMaps[18]!.signs.size = directData.holoMaps[18]!.pairNumbers.size ∧
      directData.holoMaps[18]!.pairNumbers.size =
        ((holoCoordinates directData).gram 18).dimension := by
  apply holo_shape_of_queries directData 18 2 14
    holo_representative_code018 (by decide)
  · rw [holo_signs_code018]
    decide
  · rw [holo_numbers_code018]
    decide
  · exact holo_gram_dimension002

def mixedNumbers018 : Array Nat := #[64, 1129, 1197, 1265, 1333, 1401, 1469, 1537, 1607, 2075, 3835, 3903, 3971, 4039, 4107, 4175, 4243, 4288, 4385, 4445, 3193, 3655, 3731, 3797, 2533, 2995, 3071, 3137]
def mixedSigns018 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code018 :
    (directData.mixedMaps[18]!.representative,
      directData.mixedMaps[18]!.pairNumbers,
      directData.mixedMaps[18]!.signs) =
        (2,mixedNumbers018,mixedSigns018) := by
  exact projection_of_list_query directData.mixedMaps 18
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers018,mixedSigns018) (by decide +kernel)

theorem mixed_representative_code018 : directData.mixedMaps[18]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers018 mixedSigns018 mixed_map_data_code018

theorem mixed_numbers_code018 : directData.mixedMaps[18]!.pairNumbers = mixedNumbers018 :=
  map_numbers_of_tuple _ 2 mixedNumbers018 mixedSigns018 mixed_map_data_code018

theorem mixed_signs_code018 : directData.mixedMaps[18]!.signs = mixedSigns018 :=
  map_signs_of_tuple _ 2 mixedNumbers018 mixedSigns018 mixed_map_data_code018

theorem mixed_dimension_code018 :
    ((mixedCoordinates directData).gram 18).dimension = 28 :=
  mixed_dimension_of_queries directData 18 2 28
    mixed_representative_code018 mixed_gram_dimension002

theorem mixed_shape_code018 :
    directData.mixedMaps[18]!.representative < 5 ∧
      directData.mixedMaps[18]!.signs.size = directData.mixedMaps[18]!.pairNumbers.size ∧
      directData.mixedMaps[18]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 18).dimension := by
  apply mixed_shape_of_queries directData 18 2 28
    mixed_representative_code018 (by decide)
  · rw [mixed_signs_code018]
    decide
  · rw [mixed_numbers_code018]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers019 : Array Nat := #[54, 983, 1034, 1084, 1133, 1181, 1228, 1274, 1321, 1600, 1840, 2015, 2046, 2066]
def holoSigns019 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code019 :
    (directData.holoMaps[19]!.representative,
      directData.holoMaps[19]!.pairNumbers,
      directData.holoMaps[19]!.signs) =
        (2,holoNumbers019,holoSigns019) := by
  exact projection_of_list_query directData.holoMaps 19
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers019,holoSigns019) (by decide +kernel)

theorem holo_representative_code019 : directData.holoMaps[19]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers019 holoSigns019 holo_map_data_code019

theorem holo_numbers_code019 : directData.holoMaps[19]!.pairNumbers = holoNumbers019 :=
  map_numbers_of_tuple _ 2 holoNumbers019 holoSigns019 holo_map_data_code019

theorem holo_signs_code019 : directData.holoMaps[19]!.signs = holoSigns019 :=
  map_signs_of_tuple _ 2 holoNumbers019 holoSigns019 holo_map_data_code019

theorem holo_dimension_code019 :
    ((holoCoordinates directData).gram 19).dimension = 14 :=
  holo_dimension_of_queries directData 19 2 14
    holo_representative_code019 holo_gram_dimension002

theorem holo_shape_code019 :
    directData.holoMaps[19]!.representative < 5 ∧
      directData.holoMaps[19]!.signs.size = directData.holoMaps[19]!.pairNumbers.size ∧
      directData.holoMaps[19]!.pairNumbers.size =
        ((holoCoordinates directData).gram 19).dimension := by
  apply holo_shape_of_queries directData 19 2 14
    holo_representative_code019 (by decide)
  · rw [holo_signs_code019]
    decide
  · rw [holo_numbers_code019]
    decide
  · exact holo_gram_dimension002

def mixedNumbers019 : Array Nat := #[54, 1119, 1187, 1255, 1323, 1391, 1459, 1527, 1597, 2065, 3165, 3233, 3301, 3369, 3437, 3505, 3573, 3618, 3715, 3775, 2543, 3005, 3081, 3147, 3863, 4325, 4401, 4467]
def mixedSigns019 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code019 :
    (directData.mixedMaps[19]!.representative,
      directData.mixedMaps[19]!.pairNumbers,
      directData.mixedMaps[19]!.signs) =
        (2,mixedNumbers019,mixedSigns019) := by
  exact projection_of_list_query directData.mixedMaps 19
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers019,mixedSigns019) (by decide +kernel)

theorem mixed_representative_code019 : directData.mixedMaps[19]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers019 mixedSigns019 mixed_map_data_code019

theorem mixed_numbers_code019 : directData.mixedMaps[19]!.pairNumbers = mixedNumbers019 :=
  map_numbers_of_tuple _ 2 mixedNumbers019 mixedSigns019 mixed_map_data_code019

theorem mixed_signs_code019 : directData.mixedMaps[19]!.signs = mixedSigns019 :=
  map_signs_of_tuple _ 2 mixedNumbers019 mixedSigns019 mixed_map_data_code019

theorem mixed_dimension_code019 :
    ((mixedCoordinates directData).gram 19).dimension = 28 :=
  mixed_dimension_of_queries directData 19 2 28
    mixed_representative_code019 mixed_gram_dimension002

theorem mixed_shape_code019 :
    directData.mixedMaps[19]!.representative < 5 ∧
      directData.mixedMaps[19]!.signs.size = directData.mixedMaps[19]!.pairNumbers.size ∧
      directData.mixedMaps[19]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 19).dimension := by
  apply mixed_shape_of_queries directData 19 2 28
    mixed_representative_code019 (by decide)
  · rw [mixed_signs_code019]
    decide
  · rw [mixed_numbers_code019]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers020 : Array Nat := #[61, 315, 378, 440, 501, 1194, 1496, 1749, 563, 788, 1933, 1827, 1987, 1964]
def holoSigns020 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code020 :
    (directData.holoMaps[20]!.representative,
      directData.holoMaps[20]!.pairNumbers,
      directData.holoMaps[20]!.signs) =
        (2,holoNumbers020,holoSigns020) := by
  exact projection_of_list_query directData.holoMaps 20
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers020,holoSigns020) (by decide +kernel)

theorem holo_representative_code020 : directData.holoMaps[20]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers020 holoSigns020 holo_map_data_code020

theorem holo_numbers_code020 : directData.holoMaps[20]!.pairNumbers = holoNumbers020 :=
  map_numbers_of_tuple _ 2 holoNumbers020 holoSigns020 holo_map_data_code020

theorem holo_signs_code020 : directData.holoMaps[20]!.signs = holoSigns020 :=
  map_signs_of_tuple _ 2 holoNumbers020 holoSigns020 holo_map_data_code020

theorem holo_dimension_code020 :
    ((holoCoordinates directData).gram 20).dimension = 14 :=
  holo_dimension_of_queries directData 20 2 14
    holo_representative_code020 holo_gram_dimension002

theorem holo_shape_code020 :
    directData.holoMaps[20]!.representative < 5 ∧
      directData.holoMaps[20]!.signs.size = directData.holoMaps[20]!.pairNumbers.size ∧
      directData.holoMaps[20]!.pairNumbers.size =
        ((holoCoordinates directData).gram 20).dimension := by
  apply holo_shape_of_queries directData 20 2 14
    holo_representative_code020 (by decide)
  · rw [holo_signs_code020]
    decide
  · rw [holo_numbers_code020]
    decide
  · exact holo_gram_dimension002

def mixedNumbers020 : Array Nat := #[61, 325, 393, 461, 529, 1404, 1874, 2344, 599, 866, 3823, 3891, 3959, 4027, 4308, 4382, 4456, 4087, 4166, 4229, 3190, 3454, 3527, 3593, 2530, 2794, 2867, 2933]
def mixedSigns020 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code020 :
    (directData.mixedMaps[20]!.representative,
      directData.mixedMaps[20]!.pairNumbers,
      directData.mixedMaps[20]!.signs) =
        (2,mixedNumbers020,mixedSigns020) := by
  exact projection_of_list_query directData.mixedMaps 20
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers020,mixedSigns020) (by decide +kernel)

theorem mixed_representative_code020 : directData.mixedMaps[20]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers020 mixedSigns020 mixed_map_data_code020

theorem mixed_numbers_code020 : directData.mixedMaps[20]!.pairNumbers = mixedNumbers020 :=
  map_numbers_of_tuple _ 2 mixedNumbers020 mixedSigns020 mixed_map_data_code020

theorem mixed_signs_code020 : directData.mixedMaps[20]!.signs = mixedSigns020 :=
  map_signs_of_tuple _ 2 mixedNumbers020 mixedSigns020 mixed_map_data_code020

theorem mixed_dimension_code020 :
    ((mixedCoordinates directData).gram 20).dimension = 28 :=
  mixed_dimension_of_queries directData 20 2 28
    mixed_representative_code020 mixed_gram_dimension002

theorem mixed_shape_code020 :
    directData.mixedMaps[20]!.representative < 5 ∧
      directData.mixedMaps[20]!.signs.size = directData.mixedMaps[20]!.pairNumbers.size ∧
      directData.mixedMaps[20]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 20).dimension := by
  apply mixed_shape_of_queries directData 20 2 28
    mixed_representative_code020 (by decide)
  · rw [mixed_signs_code020]
    decide
  · rw [mixed_numbers_code020]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers021 : Array Nat := #[51, 305, 368, 430, 491, 1184, 1486, 1739, 553, 778, 1837, 1943, 1974, 1997]
def holoSigns021 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code021 :
    (directData.holoMaps[21]!.representative,
      directData.holoMaps[21]!.pairNumbers,
      directData.holoMaps[21]!.signs) =
        (2,holoNumbers021,holoSigns021) := by
  exact projection_of_list_query directData.holoMaps 21
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers021,holoSigns021) (by decide +kernel)

theorem holo_representative_code021 : directData.holoMaps[21]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers021 holoSigns021 holo_map_data_code021

theorem holo_numbers_code021 : directData.holoMaps[21]!.pairNumbers = holoNumbers021 :=
  map_numbers_of_tuple _ 2 holoNumbers021 holoSigns021 holo_map_data_code021

theorem holo_signs_code021 : directData.holoMaps[21]!.signs = holoSigns021 :=
  map_signs_of_tuple _ 2 holoNumbers021 holoSigns021 holo_map_data_code021

theorem holo_dimension_code021 :
    ((holoCoordinates directData).gram 21).dimension = 14 :=
  holo_dimension_of_queries directData 21 2 14
    holo_representative_code021 holo_gram_dimension002

theorem holo_shape_code021 :
    directData.holoMaps[21]!.representative < 5 ∧
      directData.holoMaps[21]!.signs.size = directData.holoMaps[21]!.pairNumbers.size ∧
      directData.holoMaps[21]!.pairNumbers.size =
        ((holoCoordinates directData).gram 21).dimension := by
  apply holo_shape_of_queries directData 21 2 14
    holo_representative_code021 (by decide)
  · rw [holo_signs_code021]
    decide
  · rw [holo_numbers_code021]
    decide
  · exact holo_gram_dimension002

def mixedNumbers021 : Array Nat := #[51, 315, 383, 451, 519, 1394, 1864, 2334, 589, 856, 3153, 3221, 3289, 3357, 3638, 3712, 3786, 3417, 3496, 3559, 2540, 2804, 2877, 2943, 3860, 4124, 4197, 4263]
def mixedSigns021 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code021 :
    (directData.mixedMaps[21]!.representative,
      directData.mixedMaps[21]!.pairNumbers,
      directData.mixedMaps[21]!.signs) =
        (2,mixedNumbers021,mixedSigns021) := by
  exact projection_of_list_query directData.mixedMaps 21
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers021,mixedSigns021) (by decide +kernel)

theorem mixed_representative_code021 : directData.mixedMaps[21]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers021 mixedSigns021 mixed_map_data_code021

theorem mixed_numbers_code021 : directData.mixedMaps[21]!.pairNumbers = mixedNumbers021 :=
  map_numbers_of_tuple _ 2 mixedNumbers021 mixedSigns021 mixed_map_data_code021

theorem mixed_signs_code021 : directData.mixedMaps[21]!.signs = mixedSigns021 :=
  map_signs_of_tuple _ 2 mixedNumbers021 mixedSigns021 mixed_map_data_code021

theorem mixed_dimension_code021 :
    ((mixedCoordinates directData).gram 21).dimension = 28 :=
  mixed_dimension_of_queries directData 21 2 28
    mixed_representative_code021 mixed_gram_dimension002

theorem mixed_shape_code021 :
    directData.mixedMaps[21]!.representative < 5 ∧
      directData.mixedMaps[21]!.signs.size = directData.mixedMaps[21]!.pairNumbers.size ∧
      directData.mixedMaps[21]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 21).dimension := by
  apply mixed_shape_of_queries directData 21 2 28
    mixed_representative_code021 (by decide)
  · rw [mixed_signs_code021]
    decide
  · rw [mixed_numbers_code021]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers022 : Array Nat := #[322, 997, 1187, 1239, 1283, 1497, 1748, 2009, 1940]
def holoSigns022 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code022 :
    (directData.holoMaps[22]!.representative,
      directData.holoMaps[22]!.pairNumbers,
      directData.holoMaps[22]!.signs) =
        (3,holoNumbers022,holoSigns022) := by
  exact projection_of_list_query directData.holoMaps 22
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers022,holoSigns022) (by decide +kernel)

theorem holo_representative_code022 : directData.holoMaps[22]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers022 holoSigns022 holo_map_data_code022

theorem holo_numbers_code022 : directData.holoMaps[22]!.pairNumbers = holoNumbers022 :=
  map_numbers_of_tuple _ 3 holoNumbers022 holoSigns022 holo_map_data_code022

theorem holo_signs_code022 : directData.holoMaps[22]!.signs = holoSigns022 :=
  map_signs_of_tuple _ 3 holoNumbers022 holoSigns022 holo_map_data_code022

theorem holo_dimension_code022 :
    ((holoCoordinates directData).gram 22).dimension = 9 :=
  holo_dimension_of_queries directData 22 3 9
    holo_representative_code022 holo_gram_dimension003

theorem holo_shape_code022 :
    directData.holoMaps[22]!.representative < 5 ∧
      directData.holoMaps[22]!.signs.size = directData.holoMaps[22]!.pairNumbers.size ∧
      directData.holoMaps[22]!.pairNumbers.size =
        ((holoCoordinates directData).gram 22).dimension := by
  apply holo_shape_of_queries directData 22 3 9
    holo_representative_code022 (by decide)
  · rw [holo_signs_code022]
    decide
  · rw [holo_numbers_code022]
    decide
  · exact holo_gram_dimension003

def mixedNumbers022 : Array Nat := #[332, 1133, 1397, 1470, 1536, 1875, 2343, 3839, 4103, 4176, 4242, 4292, 4389, 4449, 3461, 3659, 2801, 2999]
def mixedSigns022 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code022 :
    (directData.mixedMaps[22]!.representative,
      directData.mixedMaps[22]!.pairNumbers,
      directData.mixedMaps[22]!.signs) =
        (3,mixedNumbers022,mixedSigns022) := by
  exact projection_of_list_query directData.mixedMaps 22
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers022,mixedSigns022) (by decide +kernel)

theorem mixed_representative_code022 : directData.mixedMaps[22]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers022 mixedSigns022 mixed_map_data_code022

theorem mixed_numbers_code022 : directData.mixedMaps[22]!.pairNumbers = mixedNumbers022 :=
  map_numbers_of_tuple _ 3 mixedNumbers022 mixedSigns022 mixed_map_data_code022

theorem mixed_signs_code022 : directData.mixedMaps[22]!.signs = mixedSigns022 :=
  map_signs_of_tuple _ 3 mixedNumbers022 mixedSigns022 mixed_map_data_code022

theorem mixed_dimension_code022 :
    ((mixedCoordinates directData).gram 22).dimension = 18 :=
  mixed_dimension_of_queries directData 22 3 18
    mixed_representative_code022 mixed_gram_dimension003

theorem mixed_shape_code022 :
    directData.mixedMaps[22]!.representative < 5 ∧
      directData.mixedMaps[22]!.signs.size = directData.mixedMaps[22]!.pairNumbers.size ∧
      directData.mixedMaps[22]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 22).dimension := by
  apply mixed_shape_of_queries directData 22 3 18
    mixed_representative_code022 (by decide)
  · rw [mixed_signs_code022]
    decide
  · rw [mixed_numbers_code022]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers023 : Array Nat := #[312, 987, 1177, 1229, 1273, 1487, 1738, 1950, 2019]
def holoSigns023 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code023 :
    (directData.holoMaps[23]!.representative,
      directData.holoMaps[23]!.pairNumbers,
      directData.holoMaps[23]!.signs) =
        (3,holoNumbers023,holoSigns023) := by
  exact projection_of_list_query directData.holoMaps 23
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers023,holoSigns023) (by decide +kernel)

theorem holo_representative_code023 : directData.holoMaps[23]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers023 holoSigns023 holo_map_data_code023

theorem holo_numbers_code023 : directData.holoMaps[23]!.pairNumbers = holoNumbers023 :=
  map_numbers_of_tuple _ 3 holoNumbers023 holoSigns023 holo_map_data_code023

theorem holo_signs_code023 : directData.holoMaps[23]!.signs = holoSigns023 :=
  map_signs_of_tuple _ 3 holoNumbers023 holoSigns023 holo_map_data_code023

theorem holo_dimension_code023 :
    ((holoCoordinates directData).gram 23).dimension = 9 :=
  holo_dimension_of_queries directData 23 3 9
    holo_representative_code023 holo_gram_dimension003

theorem holo_shape_code023 :
    directData.holoMaps[23]!.representative < 5 ∧
      directData.holoMaps[23]!.signs.size = directData.holoMaps[23]!.pairNumbers.size ∧
      directData.holoMaps[23]!.pairNumbers.size =
        ((holoCoordinates directData).gram 23).dimension := by
  apply holo_shape_of_queries directData 23 3 9
    holo_representative_code023 (by decide)
  · rw [holo_signs_code023]
    decide
  · rw [holo_numbers_code023]
    decide
  · exact holo_gram_dimension003

def mixedNumbers023 : Array Nat := #[322, 1123, 1387, 1460, 1526, 1865, 2333, 3169, 3433, 3506, 3572, 3622, 3719, 3779, 2811, 3009, 4131, 4329]
def mixedSigns023 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code023 :
    (directData.mixedMaps[23]!.representative,
      directData.mixedMaps[23]!.pairNumbers,
      directData.mixedMaps[23]!.signs) =
        (3,mixedNumbers023,mixedSigns023) := by
  exact projection_of_list_query directData.mixedMaps 23
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers023,mixedSigns023) (by decide +kernel)

theorem mixed_representative_code023 : directData.mixedMaps[23]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers023 mixedSigns023 mixed_map_data_code023

theorem mixed_numbers_code023 : directData.mixedMaps[23]!.pairNumbers = mixedNumbers023 :=
  map_numbers_of_tuple _ 3 mixedNumbers023 mixedSigns023 mixed_map_data_code023

theorem mixed_signs_code023 : directData.mixedMaps[23]!.signs = mixedSigns023 :=
  map_signs_of_tuple _ 3 mixedNumbers023 mixedSigns023 mixed_map_data_code023

theorem mixed_dimension_code023 :
    ((mixedCoordinates directData).gram 23).dimension = 18 :=
  mixed_dimension_of_queries directData 23 3 18
    mixed_representative_code023 mixed_gram_dimension003

theorem mixed_shape_code023 :
    directData.mixedMaps[23]!.representative < 5 ∧
      directData.mixedMaps[23]!.signs.size = directData.mixedMaps[23]!.pairNumbers.size ∧
      directData.mixedMaps[23]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 23).dimension := by
  apply mixed_shape_of_queries directData 23 3 18
    mixed_representative_code023 (by decide)
  · rw [mixed_signs_code023]
    decide
  · rw [mixed_numbers_code023]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers024 : Array Nat := #[58, 123, 381, 620, 843, 1050, 1373, 1647, 191, 254, 1852, 1824, 1909, 1883]
def holoSigns024 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code024 :
    (directData.holoMaps[24]!.representative,
      directData.holoMaps[24]!.pairNumbers,
      directData.holoMaps[24]!.signs) =
        (2,holoNumbers024,holoSigns024) := by
  exact projection_of_list_query directData.holoMaps 24
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers024,holoSigns024) (by decide +kernel)

theorem holo_representative_code024 : directData.holoMaps[24]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers024 holoSigns024 holo_map_data_code024

theorem holo_numbers_code024 : directData.holoMaps[24]!.pairNumbers = holoNumbers024 :=
  map_numbers_of_tuple _ 2 holoNumbers024 holoSigns024 holo_map_data_code024

theorem holo_signs_code024 : directData.holoMaps[24]!.signs = holoSigns024 :=
  map_signs_of_tuple _ 2 holoNumbers024 holoSigns024 holo_map_data_code024

theorem holo_dimension_code024 :
    ((holoCoordinates directData).gram 24).dimension = 14 :=
  holo_dimension_of_queries directData 24 2 14
    holo_representative_code024 holo_gram_dimension002

theorem holo_shape_code024 :
    directData.holoMaps[24]!.representative < 5 ∧
      directData.holoMaps[24]!.signs.size = directData.holoMaps[24]!.pairNumbers.size ∧
      directData.holoMaps[24]!.pairNumbers.size =
        ((holoCoordinates directData).gram 24).dimension := by
  apply holo_shape_of_queries directData 24 2 14
    holo_representative_code024 (by decide)
  · rw [holo_signs_code024]
    decide
  · rw [holo_numbers_code024]
    decide
  · exact holo_gram_dimension002

def mixedNumbers024 : Array Nat := #[58, 124, 396, 665, 934, 1203, 1673, 2143, 194, 260, 3820, 4092, 4163, 4234, 4305, 4379, 4453, 3886, 3956, 4022, 3187, 3253, 3323, 3389, 2527, 2593, 2663, 2729]
def mixedSigns024 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code024 :
    (directData.mixedMaps[24]!.representative,
      directData.mixedMaps[24]!.pairNumbers,
      directData.mixedMaps[24]!.signs) =
        (2,mixedNumbers024,mixedSigns024) := by
  exact projection_of_list_query directData.mixedMaps 24
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers024,mixedSigns024) (by decide +kernel)

theorem mixed_representative_code024 : directData.mixedMaps[24]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers024 mixedSigns024 mixed_map_data_code024

theorem mixed_numbers_code024 : directData.mixedMaps[24]!.pairNumbers = mixedNumbers024 :=
  map_numbers_of_tuple _ 2 mixedNumbers024 mixedSigns024 mixed_map_data_code024

theorem mixed_signs_code024 : directData.mixedMaps[24]!.signs = mixedSigns024 :=
  map_signs_of_tuple _ 2 mixedNumbers024 mixedSigns024 mixed_map_data_code024

theorem mixed_dimension_code024 :
    ((mixedCoordinates directData).gram 24).dimension = 28 :=
  mixed_dimension_of_queries directData 24 2 28
    mixed_representative_code024 mixed_gram_dimension002

theorem mixed_shape_code024 :
    directData.mixedMaps[24]!.representative < 5 ∧
      directData.mixedMaps[24]!.signs.size = directData.mixedMaps[24]!.pairNumbers.size ∧
      directData.mixedMaps[24]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 24).dimension := by
  apply mixed_shape_of_queries directData 24 2 28
    mixed_representative_code024 (by decide)
  · rw [mixed_signs_code024]
    decide
  · rw [mixed_numbers_code024]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers025 : Array Nat := #[48, 113, 371, 610, 833, 1040, 1363, 1637, 181, 244, 1834, 1862, 1893, 1919]
def holoSigns025 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code025 :
    (directData.holoMaps[25]!.representative,
      directData.holoMaps[25]!.pairNumbers,
      directData.holoMaps[25]!.signs) =
        (2,holoNumbers025,holoSigns025) := by
  exact projection_of_list_query directData.holoMaps 25
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers025,holoSigns025) (by decide +kernel)

theorem holo_representative_code025 : directData.holoMaps[25]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers025 holoSigns025 holo_map_data_code025

theorem holo_numbers_code025 : directData.holoMaps[25]!.pairNumbers = holoNumbers025 :=
  map_numbers_of_tuple _ 2 holoNumbers025 holoSigns025 holo_map_data_code025

theorem holo_signs_code025 : directData.holoMaps[25]!.signs = holoSigns025 :=
  map_signs_of_tuple _ 2 holoNumbers025 holoSigns025 holo_map_data_code025

theorem holo_dimension_code025 :
    ((holoCoordinates directData).gram 25).dimension = 14 :=
  holo_dimension_of_queries directData 25 2 14
    holo_representative_code025 holo_gram_dimension002

theorem holo_shape_code025 :
    directData.holoMaps[25]!.representative < 5 ∧
      directData.holoMaps[25]!.signs.size = directData.holoMaps[25]!.pairNumbers.size ∧
      directData.holoMaps[25]!.pairNumbers.size =
        ((holoCoordinates directData).gram 25).dimension := by
  apply holo_shape_of_queries directData 25 2 14
    holo_representative_code025 (by decide)
  · rw [holo_signs_code025]
    decide
  · rw [holo_numbers_code025]
    decide
  · exact holo_gram_dimension002

def mixedNumbers025 : Array Nat := #[48, 114, 386, 655, 924, 1193, 1663, 2133, 184, 250, 3150, 3422, 3493, 3564, 3635, 3709, 3783, 3216, 3286, 3352, 2537, 2603, 2673, 2739, 3857, 3923, 3993, 4059]
def mixedSigns025 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code025 :
    (directData.mixedMaps[25]!.representative,
      directData.mixedMaps[25]!.pairNumbers,
      directData.mixedMaps[25]!.signs) =
        (2,mixedNumbers025,mixedSigns025) := by
  exact projection_of_list_query directData.mixedMaps 25
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers025,mixedSigns025) (by decide +kernel)

theorem mixed_representative_code025 : directData.mixedMaps[25]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers025 mixedSigns025 mixed_map_data_code025

theorem mixed_numbers_code025 : directData.mixedMaps[25]!.pairNumbers = mixedNumbers025 :=
  map_numbers_of_tuple _ 2 mixedNumbers025 mixedSigns025 mixed_map_data_code025

theorem mixed_signs_code025 : directData.mixedMaps[25]!.signs = mixedSigns025 :=
  map_signs_of_tuple _ 2 mixedNumbers025 mixedSigns025 mixed_map_data_code025

theorem mixed_dimension_code025 :
    ((mixedCoordinates directData).gram 25).dimension = 28 :=
  mixed_dimension_of_queries directData 25 2 28
    mixed_representative_code025 mixed_gram_dimension002

theorem mixed_shape_code025 :
    directData.mixedMaps[25]!.representative < 5 ∧
      directData.mixedMaps[25]!.signs.size = directData.mixedMaps[25]!.pairNumbers.size ∧
      directData.mixedMaps[25]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 25).dimension := by
  apply mixed_shape_of_queries directData 25 2 28
    mixed_representative_code025 (by decide)
  · rw [mixed_signs_code025]
    decide
  · rw [mixed_numbers_code025]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers026 : Array Nat := #[130, 994, 1043, 1095, 1142, 1374, 1646, 2006, 1859]
def holoSigns026 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code026 :
    (directData.holoMaps[26]!.representative,
      directData.holoMaps[26]!.pairNumbers,
      directData.holoMaps[26]!.signs) =
        (3,holoNumbers026,holoSigns026) := by
  exact projection_of_list_query directData.holoMaps 26
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers026,holoSigns026) (by decide +kernel)

theorem holo_representative_code026 : directData.holoMaps[26]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers026 holoSigns026 holo_map_data_code026

theorem holo_numbers_code026 : directData.holoMaps[26]!.pairNumbers = holoNumbers026 :=
  map_numbers_of_tuple _ 3 holoNumbers026 holoSigns026 holo_map_data_code026

theorem holo_signs_code026 : directData.holoMaps[26]!.signs = holoSigns026 :=
  map_signs_of_tuple _ 3 holoNumbers026 holoSigns026 holo_map_data_code026

theorem holo_dimension_code026 :
    ((holoCoordinates directData).gram 26).dimension = 9 :=
  holo_dimension_of_queries directData 26 3 9
    holo_representative_code026 holo_gram_dimension003

theorem holo_shape_code026 :
    directData.holoMaps[26]!.representative < 5 ∧
      directData.holoMaps[26]!.signs.size = directData.holoMaps[26]!.pairNumbers.size ∧
      directData.holoMaps[26]!.pairNumbers.size =
        ((holoCoordinates directData).gram 26).dimension := by
  apply holo_shape_of_queries directData 26 3 9
    holo_representative_code026 (by decide)
  · rw [holo_signs_code026]
    decide
  · rw [holo_numbers_code026]
    decide
  · exact holo_gram_dimension003

def mixedNumbers026 : Array Nat := #[131, 1130, 1196, 1266, 1332, 1674, 2142, 3836, 3902, 3972, 4038, 4289, 4386, 4446, 3260, 3656, 2600, 2996]
def mixedSigns026 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code026 :
    (directData.mixedMaps[26]!.representative,
      directData.mixedMaps[26]!.pairNumbers,
      directData.mixedMaps[26]!.signs) =
        (3,mixedNumbers026,mixedSigns026) := by
  exact projection_of_list_query directData.mixedMaps 26
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers026,mixedSigns026) (by decide +kernel)

theorem mixed_representative_code026 : directData.mixedMaps[26]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers026 mixedSigns026 mixed_map_data_code026

theorem mixed_numbers_code026 : directData.mixedMaps[26]!.pairNumbers = mixedNumbers026 :=
  map_numbers_of_tuple _ 3 mixedNumbers026 mixedSigns026 mixed_map_data_code026

theorem mixed_signs_code026 : directData.mixedMaps[26]!.signs = mixedSigns026 :=
  map_signs_of_tuple _ 3 mixedNumbers026 mixedSigns026 mixed_map_data_code026

theorem mixed_dimension_code026 :
    ((mixedCoordinates directData).gram 26).dimension = 18 :=
  mixed_dimension_of_queries directData 26 3 18
    mixed_representative_code026 mixed_gram_dimension003

theorem mixed_shape_code026 :
    directData.mixedMaps[26]!.representative < 5 ∧
      directData.mixedMaps[26]!.signs.size = directData.mixedMaps[26]!.pairNumbers.size ∧
      directData.mixedMaps[26]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 26).dimension := by
  apply mixed_shape_of_queries directData 26 3 18
    mixed_representative_code026 (by decide)
  · rw [mixed_signs_code026]
    decide
  · rw [mixed_numbers_code026]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
