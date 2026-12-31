/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/FactsPart01.holo_map_data_code075
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers075 : Array Nat := #[824, 1029, 1259]
def holoSigns075 : Array Int := #[1, 1, 1]

theorem holo_map_data_code075 :
    (directData.holoMaps[75]!.representative,
      directData.holoMaps[75]!.pairNumbers,
      directData.holoMaps[75]!.signs) =
        (4,holoNumbers075,holoSigns075) := by
  exact projection_of_list_query directData.holoMaps 75
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers075,holoSigns075) (by decide +kernel)

theorem holo_representative_code075 : directData.holoMaps[75]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers075 holoSigns075 holo_map_data_code075

theorem holo_numbers_code075 : directData.holoMaps[75]!.pairNumbers = holoNumbers075 :=
  map_numbers_of_tuple _ 4 holoNumbers075 holoSigns075 holo_map_data_code075

theorem holo_signs_code075 : directData.holoMaps[75]!.signs = holoSigns075 :=
  map_signs_of_tuple _ 4 holoNumbers075 holoSigns075 holo_map_data_code075

theorem holo_dimension_code075 :
    ((holoCoordinates directData).gram 75).dimension = 3 :=
  holo_dimension_of_queries directData 75 4 3
    holo_representative_code075 holo_gram_dimension004

theorem holo_shape_code075 :
    directData.holoMaps[75]!.representative < 5 ∧
      directData.holoMaps[75]!.signs.size = directData.holoMaps[75]!.pairNumbers.size ∧
      directData.holoMaps[75]!.pairNumbers.size =
        ((holoCoordinates directData).gram 75).dimension := by
  apply holo_shape_of_queries directData 75 4 3
    holo_representative_code075 (by decide)
  · rw [holo_signs_code075]
    decide
  · rw [holo_numbers_code075]
    decide
  · exact holo_gram_dimension004

def mixedNumbers075 : Array Nat := #[915, 1182, 1512, 2568, 2898, 2961]
def mixedSigns075 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code075 :
    (directData.mixedMaps[75]!.representative,
      directData.mixedMaps[75]!.pairNumbers,
      directData.mixedMaps[75]!.signs) =
        (4,mixedNumbers075,mixedSigns075) := by
  exact projection_of_list_query directData.mixedMaps 75
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers075,mixedSigns075) (by decide +kernel)

theorem mixed_representative_code075 : directData.mixedMaps[75]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers075 mixedSigns075 mixed_map_data_code075

theorem mixed_numbers_code075 : directData.mixedMaps[75]!.pairNumbers = mixedNumbers075 :=
  map_numbers_of_tuple _ 4 mixedNumbers075 mixedSigns075 mixed_map_data_code075

theorem mixed_signs_code075 : directData.mixedMaps[75]!.signs = mixedSigns075 :=
  map_signs_of_tuple _ 4 mixedNumbers075 mixedSigns075 mixed_map_data_code075

theorem mixed_dimension_code075 :
    ((mixedCoordinates directData).gram 75).dimension = 6 :=
  mixed_dimension_of_queries directData 75 4 6
    mixed_representative_code075 mixed_gram_dimension004

theorem mixed_shape_code075 :
    directData.mixedMaps[75]!.representative < 5 ∧
      directData.mixedMaps[75]!.signs.size = directData.mixedMaps[75]!.pairNumbers.size ∧
      directData.mixedMaps[75]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 75).dimension := by
  apply mixed_shape_of_queries directData 75 4 6
    mixed_representative_code075 (by decide)
  · rw [mixed_signs_code075]
    decide
  · rw [mixed_numbers_code075]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers076 : Array Nat := #[9, 74, 1007, 1336, 1616, 1847, 2092, 2237, 142, 205, 271, 332, 396, 455]
def holoSigns076 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code076 :
    (directData.holoMaps[76]!.representative,
      directData.holoMaps[76]!.pairNumbers,
      directData.holoMaps[76]!.signs) =
        (2,holoNumbers076,holoSigns076) := by
  exact projection_of_list_query directData.holoMaps 76
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers076,holoSigns076) (by decide +kernel)

theorem holo_representative_code076 : directData.holoMaps[76]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers076 holoSigns076 holo_map_data_code076

theorem holo_numbers_code076 : directData.holoMaps[76]!.pairNumbers = holoNumbers076 :=
  map_numbers_of_tuple _ 2 holoNumbers076 holoSigns076 holo_map_data_code076

theorem holo_signs_code076 : directData.holoMaps[76]!.signs = holoSigns076 :=
  map_signs_of_tuple _ 2 holoNumbers076 holoSigns076 holo_map_data_code076

theorem holo_dimension_code076 :
    ((holoCoordinates directData).gram 76).dimension = 14 :=
  holo_dimension_of_queries directData 76 2 14
    holo_representative_code076 holo_gram_dimension002

theorem holo_shape_code076 :
    directData.holoMaps[76]!.representative < 5 ∧
      directData.holoMaps[76]!.signs.size = directData.holoMaps[76]!.pairNumbers.size ∧
      directData.holoMaps[76]!.pairNumbers.size =
        ((holoCoordinates directData).gram 76).dimension := by
  apply holo_shape_of_queries directData 76 2 14
    holo_representative_code076 (by decide)
  · rw [holo_signs_code076]
    decide
  · rw [holo_numbers_code076]
    decide
  · exact holo_gram_dimension002

def mixedNumbers076 : Array Nat := #[9, 75, 1160, 1636, 2112, 2588, 3268, 3948, 145, 211, 537, 1424, 1900, 2376, 2852, 3532, 4212, 603, 673, 739, 281, 347, 417, 483, 809, 875, 945, 1011]
def mixedSigns076 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code076 :
    (directData.mixedMaps[76]!.representative,
      directData.mixedMaps[76]!.pairNumbers,
      directData.mixedMaps[76]!.signs) =
        (2,mixedNumbers076,mixedSigns076) := by
  exact projection_of_list_query directData.mixedMaps 76
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers076,mixedSigns076) (by decide +kernel)

theorem mixed_representative_code076 : directData.mixedMaps[76]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers076 mixedSigns076 mixed_map_data_code076

theorem mixed_numbers_code076 : directData.mixedMaps[76]!.pairNumbers = mixedNumbers076 :=
  map_numbers_of_tuple _ 2 mixedNumbers076 mixedSigns076 mixed_map_data_code076

theorem mixed_signs_code076 : directData.mixedMaps[76]!.signs = mixedSigns076 :=
  map_signs_of_tuple _ 2 mixedNumbers076 mixedSigns076 mixed_map_data_code076

theorem mixed_dimension_code076 :
    ((mixedCoordinates directData).gram 76).dimension = 28 :=
  mixed_dimension_of_queries directData 76 2 28
    mixed_representative_code076 mixed_gram_dimension002

theorem mixed_shape_code076 :
    directData.mixedMaps[76]!.representative < 5 ∧
      directData.mixedMaps[76]!.signs.size = directData.mixedMaps[76]!.pairNumbers.size ∧
      directData.mixedMaps[76]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 76).dimension := by
  apply mixed_shape_of_queries directData 76 2 28
    mixed_representative_code076 (by decide)
  · rw [mixed_signs_code076]
    decide
  · rw [mixed_numbers_code076]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers077 : Array Nat := #[108, 538, 595, 655, 710, 363, 821, 2102, 2164]
def holoSigns077 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code077 :
    (directData.holoMaps[77]!.representative,
      directData.holoMaps[77]!.pairNumbers,
      directData.holoMaps[77]!.signs) =
        (3,holoNumbers077,holoSigns077) := by
  exact projection_of_list_query directData.holoMaps 77
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers077,holoSigns077) (by decide +kernel)

theorem holo_representative_code077 : directData.holoMaps[77]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers077 holoSigns077 holo_map_data_code077

theorem holo_numbers_code077 : directData.holoMaps[77]!.pairNumbers = holoNumbers077 :=
  map_numbers_of_tuple _ 3 holoNumbers077 holoSigns077 holo_map_data_code077

theorem holo_signs_code077 : directData.holoMaps[77]!.signs = holoSigns077 :=
  map_signs_of_tuple _ 3 holoNumbers077 holoSigns077 holo_map_data_code077

theorem holo_dimension_code077 :
    ((holoCoordinates directData).gram 77).dimension = 9 :=
  holo_dimension_of_queries directData 77 3 9
    holo_representative_code077 holo_gram_dimension003

theorem holo_shape_code077 :
    directData.holoMaps[77]!.representative < 5 ∧
      directData.holoMaps[77]!.signs.size = directData.holoMaps[77]!.pairNumbers.size ∧
      directData.holoMaps[77]!.pairNumbers.size =
        ((holoCoordinates directData).gram 77).dimension := by
  apply holo_shape_of_queries directData 77 3 9
    holo_representative_code077 (by decide)
  · rw [holo_signs_code077]
    decide
  · rw [holo_numbers_code077]
    decide
  · exact holo_gram_dimension003

def mixedNumbers077 : Array Nat := #[109, 574, 640, 710, 776, 378, 912, 2488, 2554, 2624, 2690, 2815, 2760, 2886, 3278, 3542, 3938, 4202]
def mixedSigns077 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code077 :
    (directData.mixedMaps[77]!.representative,
      directData.mixedMaps[77]!.pairNumbers,
      directData.mixedMaps[77]!.signs) =
        (3,mixedNumbers077,mixedSigns077) := by
  exact projection_of_list_query directData.mixedMaps 77
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers077,mixedSigns077) (by decide +kernel)

theorem mixed_representative_code077 : directData.mixedMaps[77]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers077 mixedSigns077 mixed_map_data_code077

theorem mixed_numbers_code077 : directData.mixedMaps[77]!.pairNumbers = mixedNumbers077 :=
  map_numbers_of_tuple _ 3 mixedNumbers077 mixedSigns077 mixed_map_data_code077

theorem mixed_signs_code077 : directData.mixedMaps[77]!.signs = mixedSigns077 :=
  map_signs_of_tuple _ 3 mixedNumbers077 mixedSigns077 mixed_map_data_code077

theorem mixed_dimension_code077 :
    ((mixedCoordinates directData).gram 77).dimension = 18 :=
  mixed_dimension_of_queries directData 77 3 18
    mixed_representative_code077 mixed_gram_dimension003

theorem mixed_shape_code077 :
    directData.mixedMaps[77]!.representative < 5 ∧
      directData.mixedMaps[77]!.signs.size = directData.mixedMaps[77]!.pairNumbers.size ∧
      directData.mixedMaps[77]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 77).dimension := by
  apply mixed_shape_of_queries directData 77 3 18
    mixed_representative_code077 (by decide)
  · rw [mixed_signs_code077]
    decide
  · rw [mixed_numbers_code077]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers078 : Array Nat := #[87, 517, 574, 634, 689, 342, 800, 1343, 1501]
def holoSigns078 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code078 :
    (directData.holoMaps[78]!.representative,
      directData.holoMaps[78]!.pairNumbers,
      directData.holoMaps[78]!.signs) =
        (3,holoNumbers078,holoSigns078) := by
  exact projection_of_list_query directData.holoMaps 78
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers078,holoSigns078) (by decide +kernel)

theorem holo_representative_code078 : directData.holoMaps[78]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers078 holoSigns078 holo_map_data_code078

theorem holo_numbers_code078 : directData.holoMaps[78]!.pairNumbers = holoNumbers078 :=
  map_numbers_of_tuple _ 3 holoNumbers078 holoSigns078 holo_map_data_code078

theorem holo_signs_code078 : directData.holoMaps[78]!.signs = holoSigns078 :=
  map_signs_of_tuple _ 3 holoNumbers078 holoSigns078 holo_map_data_code078

theorem holo_dimension_code078 :
    ((holoCoordinates directData).gram 78).dimension = 9 :=
  holo_dimension_of_queries directData 78 3 9
    holo_representative_code078 holo_gram_dimension003

theorem holo_shape_code078 :
    directData.holoMaps[78]!.representative < 5 ∧
      directData.holoMaps[78]!.signs.size = directData.holoMaps[78]!.pairNumbers.size ∧
      directData.holoMaps[78]!.pairNumbers.size =
        ((holoCoordinates directData).gram 78).dimension := by
  apply holo_shape_of_queries directData 78 3 9
    holo_representative_code078 (by decide)
  · rw [holo_signs_code078]
    decide
  · rw [holo_numbers_code078]
    decide
  · exact holo_gram_dimension003

def mixedNumbers078 : Array Nat := #[88, 553, 619, 689, 755, 357, 891, 1081, 1147, 1217, 1283, 1408, 1353, 1479, 1643, 1907, 2105, 2369]
def mixedSigns078 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code078 :
    (directData.mixedMaps[78]!.representative,
      directData.mixedMaps[78]!.pairNumbers,
      directData.mixedMaps[78]!.signs) =
        (3,mixedNumbers078,mixedSigns078) := by
  exact projection_of_list_query directData.mixedMaps 78
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers078,mixedSigns078) (by decide +kernel)

theorem mixed_representative_code078 : directData.mixedMaps[78]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers078 mixedSigns078 mixed_map_data_code078

theorem mixed_numbers_code078 : directData.mixedMaps[78]!.pairNumbers = mixedNumbers078 :=
  map_numbers_of_tuple _ 3 mixedNumbers078 mixedSigns078 mixed_map_data_code078

theorem mixed_signs_code078 : directData.mixedMaps[78]!.signs = mixedSigns078 :=
  map_signs_of_tuple _ 3 mixedNumbers078 mixedSigns078 mixed_map_data_code078

theorem mixed_dimension_code078 :
    ((mixedCoordinates directData).gram 78).dimension = 18 :=
  mixed_dimension_of_queries directData 78 3 18
    mixed_representative_code078 mixed_gram_dimension003

theorem mixed_shape_code078 :
    directData.mixedMaps[78]!.representative < 5 ∧
      directData.mixedMaps[78]!.signs.size = directData.mixedMaps[78]!.pairNumbers.size ∧
      directData.mixedMaps[78]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 78).dimension := by
  apply mixed_shape_of_queries directData 78 3 18
    mixed_representative_code078 (by decide)
  · rw [mixed_signs_code078]
    decide
  · rw [mixed_numbers_code078]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers079 : Array Nat := #[602, 1028, 1214]
def holoSigns079 : Array Int := #[1, 1, 1]

theorem holo_map_data_code079 :
    (directData.holoMaps[79]!.representative,
      directData.holoMaps[79]!.pairNumbers,
      directData.holoMaps[79]!.signs) =
        (4,holoNumbers079,holoSigns079) := by
  exact projection_of_list_query directData.holoMaps 79
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers079,holoSigns079) (by decide +kernel)

theorem holo_representative_code079 : directData.holoMaps[79]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers079 holoSigns079 holo_map_data_code079

theorem holo_numbers_code079 : directData.holoMaps[79]!.pairNumbers = holoNumbers079 :=
  map_numbers_of_tuple _ 4 holoNumbers079 holoSigns079 holo_map_data_code079

theorem holo_signs_code079 : directData.holoMaps[79]!.signs = holoSigns079 :=
  map_signs_of_tuple _ 4 holoNumbers079 holoSigns079 holo_map_data_code079

theorem holo_dimension_code079 :
    ((holoCoordinates directData).gram 79).dimension = 3 :=
  holo_dimension_of_queries directData 79 4 3
    holo_representative_code079 holo_gram_dimension004

theorem holo_shape_code079 :
    directData.holoMaps[79]!.representative < 5 ∧
      directData.holoMaps[79]!.signs.size = directData.holoMaps[79]!.pairNumbers.size ∧
      directData.holoMaps[79]!.pairNumbers.size =
        ((holoCoordinates directData).gram 79).dimension := by
  apply holo_shape_of_queries directData 79 4 3
    holo_representative_code079 (by decide)
  · rw [holo_signs_code079]
    decide
  · rw [holo_numbers_code079]
    decide
  · exact holo_gram_dimension004

def mixedNumbers079 : Array Nat := #[647, 1181, 1445, 2567, 2831, 2957]
def mixedSigns079 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code079 :
    (directData.mixedMaps[79]!.representative,
      directData.mixedMaps[79]!.pairNumbers,
      directData.mixedMaps[79]!.signs) =
        (4,mixedNumbers079,mixedSigns079) := by
  exact projection_of_list_query directData.mixedMaps 79
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers079,mixedSigns079) (by decide +kernel)

theorem mixed_representative_code079 : directData.mixedMaps[79]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers079 mixedSigns079 mixed_map_data_code079

theorem mixed_numbers_code079 : directData.mixedMaps[79]!.pairNumbers = mixedNumbers079 :=
  map_numbers_of_tuple _ 4 mixedNumbers079 mixedSigns079 mixed_map_data_code079

theorem mixed_signs_code079 : directData.mixedMaps[79]!.signs = mixedSigns079 :=
  map_signs_of_tuple _ 4 mixedNumbers079 mixedSigns079 mixed_map_data_code079

theorem mixed_dimension_code079 :
    ((mixedCoordinates directData).gram 79).dimension = 6 :=
  mixed_dimension_of_queries directData 79 4 6
    mixed_representative_code079 mixed_gram_dimension004

theorem mixed_shape_code079 :
    directData.mixedMaps[79]!.representative < 5 ∧
      directData.mixedMaps[79]!.signs.size = directData.mixedMaps[79]!.pairNumbers.size ∧
      directData.mixedMaps[79]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 79).dimension := by
  apply mixed_shape_of_queries directData 79 4 6
    mixed_representative_code079 (by decide)
  · rw [mixed_signs_code079]
    decide
  · rw [mixed_numbers_code079]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
