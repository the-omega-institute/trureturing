/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/FactsPart00.holo_map_data_code224
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers224 : Array Nat := #[231, 759, 915, 864, 812, 705, 476, 1247, 1112]
def holoSigns224 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code224 :
    (directData.holoMaps[224]!.representative,
      directData.holoMaps[224]!.pairNumbers,
      directData.holoMaps[224]!.signs) =
        (3,holoNumbers224,holoSigns224) := by
  exact projection_of_list_query directData.holoMaps 224
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers224,holoSigns224) (by decide +kernel)

theorem holo_representative_code224 : directData.holoMaps[224]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers224 holoSigns224 holo_map_data_code224

theorem holo_numbers_code224 : directData.holoMaps[224]!.pairNumbers = holoNumbers224 :=
  map_numbers_of_tuple _ 3 holoNumbers224 holoSigns224 holo_map_data_code224

theorem holo_signs_code224 : directData.holoMaps[224]!.signs = holoSigns224 :=
  map_signs_of_tuple _ 3 holoNumbers224 holoSigns224 holo_map_data_code224

theorem holo_dimension_code224 :
    ((holoCoordinates directData).gram 224).dimension = 9 :=
  holo_dimension_of_queries directData 224 3 9
    holo_representative_code224 holo_gram_dimension003

theorem holo_shape_code224 :
    directData.holoMaps[224]!.representative < 5 ∧
      directData.holoMaps[224]!.signs.size = directData.holoMaps[224]!.pairNumbers.size ∧
      directData.holoMaps[224]!.pairNumbers.size =
        ((holoCoordinates directData).gram 224).dimension := by
  apply holo_shape_of_queries directData 224 3 9
    holo_representative_code224 (by decide)
  · rw [holo_signs_code224]
    decide
  · rw [holo_numbers_code224]
    decide
  · exact holo_gram_dimension003

def mixedNumbers224 : Array Nat := #[237, 837, 1035, 969, 903, 771, 504, 2025, 2223, 2157, 2091, 2415, 2352, 2289, 1764, 1962, 1302, 1500]
def mixedSigns224 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code224 :
    (directData.mixedMaps[224]!.representative,
      directData.mixedMaps[224]!.pairNumbers,
      directData.mixedMaps[224]!.signs) =
        (3,mixedNumbers224,mixedSigns224) := by
  exact projection_of_list_query directData.mixedMaps 224
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers224,mixedSigns224) (by decide +kernel)

theorem mixed_representative_code224 : directData.mixedMaps[224]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers224 mixedSigns224 mixed_map_data_code224

theorem mixed_numbers_code224 : directData.mixedMaps[224]!.pairNumbers = mixedNumbers224 :=
  map_numbers_of_tuple _ 3 mixedNumbers224 mixedSigns224 mixed_map_data_code224

theorem mixed_signs_code224 : directData.mixedMaps[224]!.signs = mixedSigns224 :=
  map_signs_of_tuple _ 3 mixedNumbers224 mixedSigns224 mixed_map_data_code224

theorem mixed_dimension_code224 :
    ((mixedCoordinates directData).gram 224).dimension = 18 :=
  mixed_dimension_of_queries directData 224 3 18
    mixed_representative_code224 mixed_gram_dimension003

theorem mixed_shape_code224 :
    directData.mixedMaps[224]!.representative < 5 ∧
      directData.mixedMaps[224]!.signs.size = directData.mixedMaps[224]!.pairNumbers.size ∧
      directData.mixedMaps[224]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 224).dimension := by
  apply mixed_shape_of_queries directData 224 3 18
    mixed_representative_code224 (by decide)
  · rw [mixed_signs_code224]
    decide
  · rw [mixed_numbers_code224]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers225 : Array Nat := #[931, 1693, 1786]
def holoSigns225 : Array Int := #[1, 1, 1]

theorem holo_map_data_code225 :
    (directData.holoMaps[225]!.representative,
      directData.holoMaps[225]!.pairNumbers,
      directData.holoMaps[225]!.signs) =
        (4,holoNumbers225,holoSigns225) := by
  exact projection_of_list_query directData.holoMaps 225
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers225,holoSigns225) (by decide +kernel)

theorem holo_representative_code225 : directData.holoMaps[225]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers225 holoSigns225 holo_map_data_code225

theorem holo_numbers_code225 : directData.holoMaps[225]!.pairNumbers = holoNumbers225 :=
  map_numbers_of_tuple _ 4 holoNumbers225 holoSigns225 holo_map_data_code225

theorem holo_signs_code225 : directData.holoMaps[225]!.signs = holoSigns225 :=
  map_signs_of_tuple _ 4 holoNumbers225 holoSigns225 holo_map_data_code225

theorem holo_dimension_code225 :
    ((holoCoordinates directData).gram 225).dimension = 3 :=
  holo_dimension_of_queries directData 225 4 3
    holo_representative_code225 holo_gram_dimension004

theorem holo_shape_code225 :
    directData.holoMaps[225]!.representative < 5 ∧
      directData.holoMaps[225]!.signs.size = directData.holoMaps[225]!.pairNumbers.size ∧
      directData.holoMaps[225]!.pairNumbers.size =
        ((holoCoordinates directData).gram 225).dimension := by
  apply holo_shape_of_queries directData 225 4 3
    holo_representative_code225 (by decide)
  · rw [holo_signs_code225]
    decide
  · rw [holo_numbers_code225]
    decide
  · exact holo_gram_dimension004

def mixedNumbers225 : Array Nat := #[1051, 2254, 2452, 2716, 2914, 3097]
def mixedSigns225 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code225 :
    (directData.mixedMaps[225]!.representative,
      directData.mixedMaps[225]!.pairNumbers,
      directData.mixedMaps[225]!.signs) =
        (4,mixedNumbers225,mixedSigns225) := by
  exact projection_of_list_query directData.mixedMaps 225
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers225,mixedSigns225) (by decide +kernel)

theorem mixed_representative_code225 : directData.mixedMaps[225]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers225 mixedSigns225 mixed_map_data_code225

theorem mixed_numbers_code225 : directData.mixedMaps[225]!.pairNumbers = mixedNumbers225 :=
  map_numbers_of_tuple _ 4 mixedNumbers225 mixedSigns225 mixed_map_data_code225

theorem mixed_signs_code225 : directData.mixedMaps[225]!.signs = mixedSigns225 :=
  map_signs_of_tuple _ 4 mixedNumbers225 mixedSigns225 mixed_map_data_code225

theorem mixed_dimension_code225 :
    ((mixedCoordinates directData).gram 225).dimension = 6 :=
  mixed_dimension_of_queries directData 225 4 6
    mixed_representative_code225 mixed_gram_dimension004

theorem mixed_shape_code225 :
    directData.mixedMaps[225]!.representative < 5 ∧
      directData.mixedMaps[225]!.signs.size = directData.mixedMaps[225]!.pairNumbers.size ∧
      directData.mixedMaps[225]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 225).dimension := by
  apply mixed_shape_of_queries directData 225 4 6
    mixed_representative_code225 (by decide)
  · rw [mixed_signs_code225]
    decide
  · rw [mixed_numbers_code225]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers226 : Array Nat := #[224, 752, 908, 857, 805, 698, 469, 1119, 1254]
def holoSigns226 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code226 :
    (directData.holoMaps[226]!.representative,
      directData.holoMaps[226]!.pairNumbers,
      directData.holoMaps[226]!.signs) =
        (3,holoNumbers226,holoSigns226) := by
  exact projection_of_list_query directData.holoMaps 226
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers226,holoSigns226) (by decide +kernel)

theorem holo_representative_code226 : directData.holoMaps[226]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers226 holoSigns226 holo_map_data_code226

theorem holo_numbers_code226 : directData.holoMaps[226]!.pairNumbers = holoNumbers226 :=
  map_numbers_of_tuple _ 3 holoNumbers226 holoSigns226 holo_map_data_code226

theorem holo_signs_code226 : directData.holoMaps[226]!.signs = holoSigns226 :=
  map_signs_of_tuple _ 3 holoNumbers226 holoSigns226 holo_map_data_code226

theorem holo_dimension_code226 :
    ((holoCoordinates directData).gram 226).dimension = 9 :=
  holo_dimension_of_queries directData 226 3 9
    holo_representative_code226 holo_gram_dimension003

theorem holo_shape_code226 :
    directData.holoMaps[226]!.representative < 5 ∧
      directData.holoMaps[226]!.signs.size = directData.holoMaps[226]!.pairNumbers.size ∧
      directData.holoMaps[226]!.pairNumbers.size =
        ((holoCoordinates directData).gram 226).dimension := by
  apply holo_shape_of_queries directData 226 3 9
    holo_representative_code226 (by decide)
  · rw [holo_signs_code226]
    decide
  · rw [holo_numbers_code226]
    decide
  · exact holo_gram_dimension003

def mixedNumbers226 : Array Nat := #[230, 830, 1028, 962, 896, 764, 497, 1556, 1754, 1688, 1622, 1946, 1883, 1820, 1309, 1507, 2233, 2431]
def mixedSigns226 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code226 :
    (directData.mixedMaps[226]!.representative,
      directData.mixedMaps[226]!.pairNumbers,
      directData.mixedMaps[226]!.signs) =
        (3,mixedNumbers226,mixedSigns226) := by
  exact projection_of_list_query directData.mixedMaps 226
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers226,mixedSigns226) (by decide +kernel)

theorem mixed_representative_code226 : directData.mixedMaps[226]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers226 mixedSigns226 mixed_map_data_code226

theorem mixed_numbers_code226 : directData.mixedMaps[226]!.pairNumbers = mixedNumbers226 :=
  map_numbers_of_tuple _ 3 mixedNumbers226 mixedSigns226 mixed_map_data_code226

theorem mixed_signs_code226 : directData.mixedMaps[226]!.signs = mixedSigns226 :=
  map_signs_of_tuple _ 3 mixedNumbers226 mixedSigns226 mixed_map_data_code226

theorem mixed_dimension_code226 :
    ((mixedCoordinates directData).gram 226).dimension = 18 :=
  mixed_dimension_of_queries directData 226 3 18
    mixed_representative_code226 mixed_gram_dimension003

theorem mixed_shape_code226 :
    directData.mixedMaps[226]!.representative < 5 ∧
      directData.mixedMaps[226]!.signs.size = directData.mixedMaps[226]!.pairNumbers.size ∧
      directData.mixedMaps[226]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 226).dimension := by
  apply mixed_shape_of_queries directData 226 3 18
    mixed_representative_code226 (by decide)
  · rw [mixed_signs_code226]
    decide
  · rw [mixed_numbers_code226]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers227 : Array Nat := #[930, 1434, 1548]
def holoSigns227 : Array Int := #[1, 1, 1]

theorem holo_map_data_code227 :
    (directData.holoMaps[227]!.representative,
      directData.holoMaps[227]!.pairNumbers,
      directData.holoMaps[227]!.signs) =
        (4,holoNumbers227,holoSigns227) := by
  exact projection_of_list_query directData.holoMaps 227
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers227,holoSigns227) (by decide +kernel)

theorem holo_representative_code227 : directData.holoMaps[227]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers227 holoSigns227 holo_map_data_code227

theorem holo_numbers_code227 : directData.holoMaps[227]!.pairNumbers = holoNumbers227 :=
  map_numbers_of_tuple _ 4 holoNumbers227 holoSigns227 holo_map_data_code227

theorem holo_signs_code227 : directData.holoMaps[227]!.signs = holoSigns227 :=
  map_signs_of_tuple _ 4 holoNumbers227 holoSigns227 holo_map_data_code227

theorem holo_dimension_code227 :
    ((holoCoordinates directData).gram 227).dimension = 3 :=
  holo_dimension_of_queries directData 227 4 3
    holo_representative_code227 holo_gram_dimension004

theorem holo_shape_code227 :
    directData.holoMaps[227]!.representative < 5 ∧
      directData.holoMaps[227]!.signs.size = directData.holoMaps[227]!.pairNumbers.size ∧
      directData.holoMaps[227]!.pairNumbers.size =
        ((holoCoordinates directData).gram 227).dimension := by
  apply holo_shape_of_queries directData 227 4 3
    holo_representative_code227 (by decide)
  · rw [holo_signs_code227]
    decide
  · rw [holo_numbers_code227]
    decide
  · exact holo_gram_dimension004

def mixedNumbers227 : Array Nat := #[1050, 1785, 1983, 2709, 2907, 3030]
def mixedSigns227 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code227 :
    (directData.mixedMaps[227]!.representative,
      directData.mixedMaps[227]!.pairNumbers,
      directData.mixedMaps[227]!.signs) =
        (4,mixedNumbers227,mixedSigns227) := by
  exact projection_of_list_query directData.mixedMaps 227
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers227,mixedSigns227) (by decide +kernel)

theorem mixed_representative_code227 : directData.mixedMaps[227]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers227 mixedSigns227 mixed_map_data_code227

theorem mixed_numbers_code227 : directData.mixedMaps[227]!.pairNumbers = mixedNumbers227 :=
  map_numbers_of_tuple _ 4 mixedNumbers227 mixedSigns227 mixed_map_data_code227

theorem mixed_signs_code227 : directData.mixedMaps[227]!.signs = mixedSigns227 :=
  map_signs_of_tuple _ 4 mixedNumbers227 mixedSigns227 mixed_map_data_code227

theorem mixed_dimension_code227 :
    ((mixedCoordinates directData).gram 227).dimension = 6 :=
  mixed_dimension_of_queries directData 227 4 6
    mixed_representative_code227 mixed_gram_dimension004

theorem mixed_shape_code227 :
    directData.mixedMaps[227]!.representative < 5 ∧
      directData.mixedMaps[227]!.signs.size = directData.mixedMaps[227]!.pairNumbers.size ∧
      directData.mixedMaps[227]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 227).dimension := by
  apply mixed_shape_of_queries directData 227 4 6
    mixed_representative_code227 (by decide)
  · rw [mixed_signs_code227]
    decide
  · rw [mixed_numbers_code227]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers228 : Array Nat := #[230, 533, 701, 646, 590, 477, 919, 1202, 1111]
def holoSigns228 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code228 :
    (directData.holoMaps[228]!.representative,
      directData.holoMaps[228]!.pairNumbers,
      directData.holoMaps[228]!.signs) =
        (3,holoNumbers228,holoSigns228) := by
  exact projection_of_list_query directData.holoMaps 228
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers228,holoSigns228) (by decide +kernel)

theorem holo_representative_code228 : directData.holoMaps[228]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers228 holoSigns228 holo_map_data_code228

theorem holo_numbers_code228 : directData.holoMaps[228]!.pairNumbers = holoNumbers228 :=
  map_numbers_of_tuple _ 3 holoNumbers228 holoSigns228 holo_map_data_code228

theorem holo_signs_code228 : directData.holoMaps[228]!.signs = holoSigns228 :=
  map_signs_of_tuple _ 3 holoNumbers228 holoSigns228 holo_map_data_code228

theorem holo_dimension_code228 :
    ((holoCoordinates directData).gram 228).dimension = 9 :=
  holo_dimension_of_queries directData 228 3 9
    holo_representative_code228 holo_gram_dimension003

theorem holo_shape_code228 :
    directData.holoMaps[228]!.representative < 5 ∧
      directData.holoMaps[228]!.signs.size = directData.holoMaps[228]!.pairNumbers.size ∧
      directData.holoMaps[228]!.pairNumbers.size =
        ((holoCoordinates directData).gram 228).dimension := by
  apply holo_shape_of_queries directData 228 3 9
    holo_representative_code228 (by decide)
  · rw [holo_signs_code228]
    decide
  · rw [holo_numbers_code228]
    decide
  · exact holo_gram_dimension003

def mixedNumbers228 : Array Nat := #[236, 569, 767, 701, 635, 505, 1039, 2021, 2219, 2153, 2087, 2348, 2293, 2419, 1763, 1895, 1301, 1433]
def mixedSigns228 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code228 :
    (directData.mixedMaps[228]!.representative,
      directData.mixedMaps[228]!.pairNumbers,
      directData.mixedMaps[228]!.signs) =
        (3,mixedNumbers228,mixedSigns228) := by
  exact projection_of_list_query directData.mixedMaps 228
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers228,mixedSigns228) (by decide +kernel)

theorem mixed_representative_code228 : directData.mixedMaps[228]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers228 mixedSigns228 mixed_map_data_code228

theorem mixed_numbers_code228 : directData.mixedMaps[228]!.pairNumbers = mixedNumbers228 :=
  map_numbers_of_tuple _ 3 mixedNumbers228 mixedSigns228 mixed_map_data_code228

theorem mixed_signs_code228 : directData.mixedMaps[228]!.signs = mixedSigns228 :=
  map_signs_of_tuple _ 3 mixedNumbers228 mixedSigns228 mixed_map_data_code228

theorem mixed_dimension_code228 :
    ((mixedCoordinates directData).gram 228).dimension = 18 :=
  mixed_dimension_of_queries directData 228 3 18
    mixed_representative_code228 mixed_gram_dimension003

theorem mixed_shape_code228 :
    directData.mixedMaps[228]!.representative < 5 ∧
      directData.mixedMaps[228]!.signs.size = directData.mixedMaps[228]!.pairNumbers.size ∧
      directData.mixedMaps[228]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 228).dimension := by
  apply mixed_shape_of_queries directData 228 3 18
    mixed_representative_code228 (by decide)
  · rw [mixed_signs_code228]
    decide
  · rw [mixed_numbers_code228]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers229 : Array Nat := #[717, 1692, 1755]
def holoSigns229 : Array Int := #[1, 1, 1]

theorem holo_map_data_code229 :
    (directData.holoMaps[229]!.representative,
      directData.holoMaps[229]!.pairNumbers,
      directData.holoMaps[229]!.signs) =
        (4,holoNumbers229,holoSigns229) := by
  exact projection_of_list_query directData.holoMaps 229
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers229,holoSigns229) (by decide +kernel)

theorem holo_representative_code229 : directData.holoMaps[229]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers229 holoSigns229 holo_map_data_code229

theorem holo_numbers_code229 : directData.holoMaps[229]!.pairNumbers = holoNumbers229 :=
  map_numbers_of_tuple _ 4 holoNumbers229 holoSigns229 holo_map_data_code229

theorem holo_signs_code229 : directData.holoMaps[229]!.signs = holoSigns229 :=
  map_signs_of_tuple _ 4 holoNumbers229 holoSigns229 holo_map_data_code229

theorem holo_dimension_code229 :
    ((holoCoordinates directData).gram 229).dimension = 3 :=
  holo_dimension_of_queries directData 229 4 3
    holo_representative_code229 holo_gram_dimension004

theorem holo_shape_code229 :
    directData.holoMaps[229]!.representative < 5 ∧
      directData.holoMaps[229]!.signs.size = directData.holoMaps[229]!.pairNumbers.size ∧
      directData.holoMaps[229]!.pairNumbers.size =
        ((holoCoordinates directData).gram 229).dimension := by
  apply holo_shape_of_queries directData 229 4 3
    holo_representative_code229 (by decide)
  · rw [holo_signs_code229]
    decide
  · rw [holo_numbers_code229]
    decide
  · exact holo_gram_dimension004

def mixedNumbers229 : Array Nat := #[783, 2253, 2385, 2715, 2847, 3093]
def mixedSigns229 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code229 :
    (directData.mixedMaps[229]!.representative,
      directData.mixedMaps[229]!.pairNumbers,
      directData.mixedMaps[229]!.signs) =
        (4,mixedNumbers229,mixedSigns229) := by
  exact projection_of_list_query directData.mixedMaps 229
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers229,mixedSigns229) (by decide +kernel)

theorem mixed_representative_code229 : directData.mixedMaps[229]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers229 mixedSigns229 mixed_map_data_code229

theorem mixed_numbers_code229 : directData.mixedMaps[229]!.pairNumbers = mixedNumbers229 :=
  map_numbers_of_tuple _ 4 mixedNumbers229 mixedSigns229 mixed_map_data_code229

theorem mixed_signs_code229 : directData.mixedMaps[229]!.signs = mixedSigns229 :=
  map_signs_of_tuple _ 4 mixedNumbers229 mixedSigns229 mixed_map_data_code229

theorem mixed_dimension_code229 :
    ((mixedCoordinates directData).gram 229).dimension = 6 :=
  mixed_dimension_of_queries directData 229 4 6
    mixed_representative_code229 mixed_gram_dimension004

theorem mixed_shape_code229 :
    directData.mixedMaps[229]!.representative < 5 ∧
      directData.mixedMaps[229]!.signs.size = directData.mixedMaps[229]!.pairNumbers.size ∧
      directData.mixedMaps[229]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 229).dimension := by
  apply mixed_shape_of_queries directData 229 4 6
    mixed_representative_code229 (by decide)
  · rw [mixed_signs_code229]
    decide
  · rw [mixed_numbers_code229]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers230 : Array Nat := #[223, 526, 694, 639, 583, 470, 912, 1118, 1209]
def holoSigns230 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code230 :
    (directData.holoMaps[230]!.representative,
      directData.holoMaps[230]!.pairNumbers,
      directData.holoMaps[230]!.signs) =
        (3,holoNumbers230,holoSigns230) := by
  exact projection_of_list_query directData.holoMaps 230
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers230,holoSigns230) (by decide +kernel)

theorem holo_representative_code230 : directData.holoMaps[230]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers230 holoSigns230 holo_map_data_code230

theorem holo_numbers_code230 : directData.holoMaps[230]!.pairNumbers = holoNumbers230 :=
  map_numbers_of_tuple _ 3 holoNumbers230 holoSigns230 holo_map_data_code230

theorem holo_signs_code230 : directData.holoMaps[230]!.signs = holoSigns230 :=
  map_signs_of_tuple _ 3 holoNumbers230 holoSigns230 holo_map_data_code230

theorem holo_dimension_code230 :
    ((holoCoordinates directData).gram 230).dimension = 9 :=
  holo_dimension_of_queries directData 230 3 9
    holo_representative_code230 holo_gram_dimension003

theorem holo_shape_code230 :
    directData.holoMaps[230]!.representative < 5 ∧
      directData.holoMaps[230]!.signs.size = directData.holoMaps[230]!.pairNumbers.size ∧
      directData.holoMaps[230]!.pairNumbers.size =
        ((holoCoordinates directData).gram 230).dimension := by
  apply holo_shape_of_queries directData 230 3 9
    holo_representative_code230 (by decide)
  · rw [holo_signs_code230]
    decide
  · rw [holo_numbers_code230]
    decide
  · exact holo_gram_dimension003

def mixedNumbers230 : Array Nat := #[229, 562, 760, 694, 628, 498, 1032, 1552, 1750, 1684, 1618, 1879, 1824, 1950, 1308, 1440, 2232, 2364]
def mixedSigns230 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code230 :
    (directData.mixedMaps[230]!.representative,
      directData.mixedMaps[230]!.pairNumbers,
      directData.mixedMaps[230]!.signs) =
        (3,mixedNumbers230,mixedSigns230) := by
  exact projection_of_list_query directData.mixedMaps 230
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers230,mixedSigns230) (by decide +kernel)

theorem mixed_representative_code230 : directData.mixedMaps[230]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers230 mixedSigns230 mixed_map_data_code230

theorem mixed_numbers_code230 : directData.mixedMaps[230]!.pairNumbers = mixedNumbers230 :=
  map_numbers_of_tuple _ 3 mixedNumbers230 mixedSigns230 mixed_map_data_code230

theorem mixed_signs_code230 : directData.mixedMaps[230]!.signs = mixedSigns230 :=
  map_signs_of_tuple _ 3 mixedNumbers230 mixedSigns230 mixed_map_data_code230

theorem mixed_dimension_code230 :
    ((mixedCoordinates directData).gram 230).dimension = 18 :=
  mixed_dimension_of_queries directData 230 3 18
    mixed_representative_code230 mixed_gram_dimension003

theorem mixed_shape_code230 :
    directData.mixedMaps[230]!.representative < 5 ∧
      directData.mixedMaps[230]!.signs.size = directData.mixedMaps[230]!.pairNumbers.size ∧
      directData.mixedMaps[230]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 230).dimension := by
  apply mixed_shape_of_queries directData 230 3 18
    mixed_representative_code230 (by decide)
  · rw [mixed_signs_code230]
    decide
  · rw [mixed_numbers_code230]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers231 : Array Nat := #[716, 1433, 1510]
def holoSigns231 : Array Int := #[1, 1, 1]

theorem holo_map_data_code231 :
    (directData.holoMaps[231]!.representative,
      directData.holoMaps[231]!.pairNumbers,
      directData.holoMaps[231]!.signs) =
        (4,holoNumbers231,holoSigns231) := by
  exact projection_of_list_query directData.holoMaps 231
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers231,holoSigns231) (by decide +kernel)

theorem holo_representative_code231 : directData.holoMaps[231]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers231 holoSigns231 holo_map_data_code231

theorem holo_numbers_code231 : directData.holoMaps[231]!.pairNumbers = holoNumbers231 :=
  map_numbers_of_tuple _ 4 holoNumbers231 holoSigns231 holo_map_data_code231

theorem holo_signs_code231 : directData.holoMaps[231]!.signs = holoSigns231 :=
  map_signs_of_tuple _ 4 holoNumbers231 holoSigns231 holo_map_data_code231

theorem holo_dimension_code231 :
    ((holoCoordinates directData).gram 231).dimension = 3 :=
  holo_dimension_of_queries directData 231 4 3
    holo_representative_code231 holo_gram_dimension004

theorem holo_shape_code231 :
    directData.holoMaps[231]!.representative < 5 ∧
      directData.holoMaps[231]!.signs.size = directData.holoMaps[231]!.pairNumbers.size ∧
      directData.holoMaps[231]!.pairNumbers.size =
        ((holoCoordinates directData).gram 231).dimension := by
  apply holo_shape_of_queries directData 231 4 3
    holo_representative_code231 (by decide)
  · rw [holo_signs_code231]
    decide
  · rw [holo_numbers_code231]
    decide
  · exact holo_gram_dimension004

def mixedNumbers231 : Array Nat := #[782, 1784, 1916, 2708, 2840, 3026]
def mixedSigns231 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code231 :
    (directData.mixedMaps[231]!.representative,
      directData.mixedMaps[231]!.pairNumbers,
      directData.mixedMaps[231]!.signs) =
        (4,mixedNumbers231,mixedSigns231) := by
  exact projection_of_list_query directData.mixedMaps 231
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers231,mixedSigns231) (by decide +kernel)

theorem mixed_representative_code231 : directData.mixedMaps[231]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers231 mixedSigns231 mixed_map_data_code231

theorem mixed_numbers_code231 : directData.mixedMaps[231]!.pairNumbers = mixedNumbers231 :=
  map_numbers_of_tuple _ 4 mixedNumbers231 mixedSigns231 mixed_map_data_code231

theorem mixed_signs_code231 : directData.mixedMaps[231]!.signs = mixedSigns231 :=
  map_signs_of_tuple _ 4 mixedNumbers231 mixedSigns231 mixed_map_data_code231

theorem mixed_dimension_code231 :
    ((mixedCoordinates directData).gram 231).dimension = 6 :=
  mixed_dimension_of_queries directData 231 4 6
    mixed_representative_code231 mixed_gram_dimension004

theorem mixed_shape_code231 :
    directData.mixedMaps[231]!.representative < 5 ∧
      directData.mixedMaps[231]!.signs.size = directData.mixedMaps[231]!.pairNumbers.size ∧
      directData.mixedMaps[231]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 231).dimension := by
  apply mixed_shape_of_queries directData 231 4 6
    mixed_representative_code231 (by decide)
  · rw [mixed_signs_code231]
    decide
  · rw [mixed_numbers_code231]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers232 : Array Nat := #[167, 758, 863, 813, 916, 649, 416, 1246, 1064]
def holoSigns232 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code232 :
    (directData.holoMaps[232]!.representative,
      directData.holoMaps[232]!.pairNumbers,
      directData.holoMaps[232]!.signs) =
        (3,holoNumbers232,holoSigns232) := by
  exact projection_of_list_query directData.holoMaps 232
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers232,holoSigns232) (by decide +kernel)

theorem holo_representative_code232 : directData.holoMaps[232]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers232 holoSigns232 holo_map_data_code232

theorem holo_numbers_code232 : directData.holoMaps[232]!.pairNumbers = holoNumbers232 :=
  map_numbers_of_tuple _ 3 holoNumbers232 holoSigns232 holo_map_data_code232

theorem holo_signs_code232 : directData.holoMaps[232]!.signs = holoSigns232 :=
  map_signs_of_tuple _ 3 holoNumbers232 holoSigns232 holo_map_data_code232

theorem holo_dimension_code232 :
    ((holoCoordinates directData).gram 232).dimension = 9 :=
  holo_dimension_of_queries directData 232 3 9
    holo_representative_code232 holo_gram_dimension003

theorem holo_shape_code232 :
    directData.holoMaps[232]!.representative < 5 ∧
      directData.holoMaps[232]!.signs.size = directData.holoMaps[232]!.pairNumbers.size ∧
      directData.holoMaps[232]!.pairNumbers.size =
        ((holoCoordinates directData).gram 232).dimension := by
  apply holo_shape_of_queries directData 232 3 9
    holo_representative_code232 (by decide)
  · rw [holo_signs_code232]
    decide
  · rw [holo_numbers_code232]
    decide
  · exact holo_gram_dimension003

def mixedNumbers232 : Array Nat := #[170, 836, 968, 904, 1036, 704, 437, 2024, 2156, 2092, 2224, 2414, 2351, 2288, 1697, 1961, 1235, 1499]
def mixedSigns232 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code232 :
    (directData.mixedMaps[232]!.representative,
      directData.mixedMaps[232]!.pairNumbers,
      directData.mixedMaps[232]!.signs) =
        (3,mixedNumbers232,mixedSigns232) := by
  exact projection_of_list_query directData.mixedMaps 232
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers232,mixedSigns232) (by decide +kernel)

theorem mixed_representative_code232 : directData.mixedMaps[232]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers232 mixedSigns232 mixed_map_data_code232

theorem mixed_numbers_code232 : directData.mixedMaps[232]!.pairNumbers = mixedNumbers232 :=
  map_numbers_of_tuple _ 3 mixedNumbers232 mixedSigns232 mixed_map_data_code232

theorem mixed_signs_code232 : directData.mixedMaps[232]!.signs = mixedSigns232 :=
  map_signs_of_tuple _ 3 mixedNumbers232 mixedSigns232 mixed_map_data_code232

theorem mixed_dimension_code232 :
    ((mixedCoordinates directData).gram 232).dimension = 18 :=
  mixed_dimension_of_queries directData 232 3 18
    mixed_representative_code232 mixed_gram_dimension003

theorem mixed_shape_code232 :
    directData.mixedMaps[232]!.representative < 5 ∧
      directData.mixedMaps[232]!.signs.size = directData.mixedMaps[232]!.pairNumbers.size ∧
      directData.mixedMaps[232]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 232).dimension := by
  apply mixed_shape_of_queries directData 232 3 18
    mixed_representative_code232 (by decide)
  · rw [mixed_signs_code232]
    decide
  · rw [mixed_numbers_code232]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers233 : Array Nat := #[879, 1659, 1785]
def holoSigns233 : Array Int := #[1, 1, 1]

theorem holo_map_data_code233 :
    (directData.holoMaps[233]!.representative,
      directData.holoMaps[233]!.pairNumbers,
      directData.holoMaps[233]!.signs) =
        (4,holoNumbers233,holoSigns233) := by
  exact projection_of_list_query directData.holoMaps 233
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers233,holoSigns233) (by decide +kernel)

theorem holo_representative_code233 : directData.holoMaps[233]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers233 holoSigns233 holo_map_data_code233

theorem holo_numbers_code233 : directData.holoMaps[233]!.pairNumbers = holoNumbers233 :=
  map_numbers_of_tuple _ 4 holoNumbers233 holoSigns233 holo_map_data_code233

theorem holo_signs_code233 : directData.holoMaps[233]!.signs = holoSigns233 :=
  map_signs_of_tuple _ 4 holoNumbers233 holoSigns233 holo_map_data_code233

theorem holo_dimension_code233 :
    ((holoCoordinates directData).gram 233).dimension = 3 :=
  holo_dimension_of_queries directData 233 4 3
    holo_representative_code233 holo_gram_dimension004

theorem holo_shape_code233 :
    directData.holoMaps[233]!.representative < 5 ∧
      directData.holoMaps[233]!.signs.size = directData.holoMaps[233]!.pairNumbers.size ∧
      directData.holoMaps[233]!.pairNumbers.size =
        ((holoCoordinates directData).gram 233).dimension := by
  apply holo_shape_of_queries directData 233 4 3
    holo_representative_code233 (by decide)
  · rw [holo_signs_code233]
    decide
  · rw [holo_numbers_code233]
    decide
  · exact holo_gram_dimension004

def mixedNumbers233 : Array Nat := #[984, 2187, 2451, 2649, 2913, 3096]
def mixedSigns233 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code233 :
    (directData.mixedMaps[233]!.representative,
      directData.mixedMaps[233]!.pairNumbers,
      directData.mixedMaps[233]!.signs) =
        (4,mixedNumbers233,mixedSigns233) := by
  exact projection_of_list_query directData.mixedMaps 233
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers233,mixedSigns233) (by decide +kernel)

theorem mixed_representative_code233 : directData.mixedMaps[233]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers233 mixedSigns233 mixed_map_data_code233

theorem mixed_numbers_code233 : directData.mixedMaps[233]!.pairNumbers = mixedNumbers233 :=
  map_numbers_of_tuple _ 4 mixedNumbers233 mixedSigns233 mixed_map_data_code233

theorem mixed_signs_code233 : directData.mixedMaps[233]!.signs = mixedSigns233 :=
  map_signs_of_tuple _ 4 mixedNumbers233 mixedSigns233 mixed_map_data_code233

theorem mixed_dimension_code233 :
    ((mixedCoordinates directData).gram 233).dimension = 6 :=
  mixed_dimension_of_queries directData 233 4 6
    mixed_representative_code233 mixed_gram_dimension004

theorem mixed_shape_code233 :
    directData.mixedMaps[233]!.representative < 5 ∧
      directData.mixedMaps[233]!.signs.size = directData.mixedMaps[233]!.pairNumbers.size ∧
      directData.mixedMaps[233]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 233).dimension := by
  apply mixed_shape_of_queries directData 233 4 6
    mixed_representative_code233 (by decide)
  · rw [mixed_signs_code233]
    decide
  · rw [mixed_numbers_code233]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers234 : Array Nat := #[160, 751, 856, 806, 909, 642, 409, 1071, 1253]
def holoSigns234 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code234 :
    (directData.holoMaps[234]!.representative,
      directData.holoMaps[234]!.pairNumbers,
      directData.holoMaps[234]!.signs) =
        (3,holoNumbers234,holoSigns234) := by
  exact projection_of_list_query directData.holoMaps 234
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers234,holoSigns234) (by decide +kernel)

theorem holo_representative_code234 : directData.holoMaps[234]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers234 holoSigns234 holo_map_data_code234

theorem holo_numbers_code234 : directData.holoMaps[234]!.pairNumbers = holoNumbers234 :=
  map_numbers_of_tuple _ 3 holoNumbers234 holoSigns234 holo_map_data_code234

theorem holo_signs_code234 : directData.holoMaps[234]!.signs = holoSigns234 :=
  map_signs_of_tuple _ 3 holoNumbers234 holoSigns234 holo_map_data_code234

theorem holo_dimension_code234 :
    ((holoCoordinates directData).gram 234).dimension = 9 :=
  holo_dimension_of_queries directData 234 3 9
    holo_representative_code234 holo_gram_dimension003

theorem holo_shape_code234 :
    directData.holoMaps[234]!.representative < 5 ∧
      directData.holoMaps[234]!.signs.size = directData.holoMaps[234]!.pairNumbers.size ∧
      directData.holoMaps[234]!.pairNumbers.size =
        ((holoCoordinates directData).gram 234).dimension := by
  apply holo_shape_of_queries directData 234 3 9
    holo_representative_code234 (by decide)
  · rw [holo_signs_code234]
    decide
  · rw [holo_numbers_code234]
    decide
  · exact holo_gram_dimension003

def mixedNumbers234 : Array Nat := #[163, 829, 961, 897, 1029, 697, 430, 1555, 1687, 1623, 1755, 1945, 1882, 1819, 1242, 1506, 2166, 2430]
def mixedSigns234 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code234 :
    (directData.mixedMaps[234]!.representative,
      directData.mixedMaps[234]!.pairNumbers,
      directData.mixedMaps[234]!.signs) =
        (3,mixedNumbers234,mixedSigns234) := by
  exact projection_of_list_query directData.mixedMaps 234
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers234,mixedSigns234) (by decide +kernel)

theorem mixed_representative_code234 : directData.mixedMaps[234]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers234 mixedSigns234 mixed_map_data_code234

theorem mixed_numbers_code234 : directData.mixedMaps[234]!.pairNumbers = mixedNumbers234 :=
  map_numbers_of_tuple _ 3 mixedNumbers234 mixedSigns234 mixed_map_data_code234

theorem mixed_signs_code234 : directData.mixedMaps[234]!.signs = mixedSigns234 :=
  map_signs_of_tuple _ 3 mixedNumbers234 mixedSigns234 mixed_map_data_code234

theorem mixed_dimension_code234 :
    ((mixedCoordinates directData).gram 234).dimension = 18 :=
  mixed_dimension_of_queries directData 234 3 18
    mixed_representative_code234 mixed_gram_dimension003

theorem mixed_shape_code234 :
    directData.mixedMaps[234]!.representative < 5 ∧
      directData.mixedMaps[234]!.signs.size = directData.mixedMaps[234]!.pairNumbers.size ∧
      directData.mixedMaps[234]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 234).dimension := by
  apply mixed_shape_of_queries directData 234 3 18
    mixed_representative_code234 (by decide)
  · rw [mixed_signs_code234]
    decide
  · rw [mixed_numbers_code234]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
