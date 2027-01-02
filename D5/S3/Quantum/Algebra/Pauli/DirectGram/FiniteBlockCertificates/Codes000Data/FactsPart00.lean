/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/FactsPart00.holo_representative_code001
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code001 :
    directData.holoMaps[1]!.representative = 1 := by
  exact projection_of_list_query directData.holoMaps 1 BlockMap.representative 1
    (by decide +kernel)

theorem holo_dimension_code001 :
    ((holoCoordinates directData).gram 1).dimension = 20 :=
  holo_dimension_of_queries directData 1 1 20
    holo_representative_code001 holo_gram_dimension001

theorem holo_shape_code001 :
    directData.holoMaps[1]!.representative < 5 ∧
      directData.holoMaps[1]!.signs.size = directData.holoMaps[1]!.pairNumbers.size ∧
      directData.holoMaps[1]!.pairNumbers.size =
        ((holoCoordinates directData).gram 1).dimension := by
  apply holo_shape_of_queries directData 1 1 20
    holo_representative_code001 (by decide)
  · exact projection_of_list_query directData.holoMaps 1
      (fun m : BlockMap => m.signs.size) 20 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 1
      (fun m : BlockMap => m.pairNumbers.size) 20 (by decide +kernel)
  · exact holo_gram_dimension001

theorem mixed_representative_code001 :
    directData.mixedMaps[1]!.representative = 1 := by
  exact projection_of_list_query directData.mixedMaps 1 BlockMap.representative 1
    (by decide +kernel)

theorem mixed_dimension_code001 :
    ((mixedCoordinates directData).gram 1).dimension = 40 :=
  mixed_dimension_of_queries directData 1 1 40
    mixed_representative_code001 mixed_gram_dimension001

theorem mixed_shape_code001 :
    directData.mixedMaps[1]!.representative < 5 ∧
      directData.mixedMaps[1]!.signs.size = directData.mixedMaps[1]!.pairNumbers.size ∧
      directData.mixedMaps[1]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 1).dimension := by
  apply mixed_shape_of_queries directData 1 1 40
    mixed_representative_code001 (by decide)
  · exact projection_of_list_query directData.mixedMaps 1
      (fun m : BlockMap => m.signs.size) 40 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 1
      (fun m : BlockMap => m.pairNumbers.size) 40 (by decide +kernel)
  · exact mixed_gram_dimension001


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code002 :
    directData.holoMaps[2]!.representative = 1 := by
  exact projection_of_list_query directData.holoMaps 2 BlockMap.representative 1
    (by decide +kernel)

theorem holo_dimension_code002 :
    ((holoCoordinates directData).gram 2).dimension = 20 :=
  holo_dimension_of_queries directData 2 1 20
    holo_representative_code002 holo_gram_dimension001

theorem holo_shape_code002 :
    directData.holoMaps[2]!.representative < 5 ∧
      directData.holoMaps[2]!.signs.size = directData.holoMaps[2]!.pairNumbers.size ∧
      directData.holoMaps[2]!.pairNumbers.size =
        ((holoCoordinates directData).gram 2).dimension := by
  apply holo_shape_of_queries directData 2 1 20
    holo_representative_code002 (by decide)
  · exact projection_of_list_query directData.holoMaps 2
      (fun m : BlockMap => m.signs.size) 20 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 2
      (fun m : BlockMap => m.pairNumbers.size) 20 (by decide +kernel)
  · exact holo_gram_dimension001

theorem mixed_representative_code002 :
    directData.mixedMaps[2]!.representative = 1 := by
  exact projection_of_list_query directData.mixedMaps 2 BlockMap.representative 1
    (by decide +kernel)

theorem mixed_dimension_code002 :
    ((mixedCoordinates directData).gram 2).dimension = 40 :=
  mixed_dimension_of_queries directData 2 1 40
    mixed_representative_code002 mixed_gram_dimension001

theorem mixed_shape_code002 :
    directData.mixedMaps[2]!.representative < 5 ∧
      directData.mixedMaps[2]!.signs.size = directData.mixedMaps[2]!.pairNumbers.size ∧
      directData.mixedMaps[2]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 2).dimension := by
  apply mixed_shape_of_queries directData 2 1 40
    mixed_representative_code002 (by decide)
  · exact projection_of_list_query directData.mixedMaps 2
      (fun m : BlockMap => m.signs.size) 40 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 2
      (fun m : BlockMap => m.pairNumbers.size) 40 (by decide +kernel)
  · exact mixed_gram_dimension001


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code003 :
    directData.holoMaps[3]!.representative = 2 := by
  exact projection_of_list_query directData.holoMaps 3 BlockMap.representative 2
    (by decide +kernel)

theorem holo_dimension_code003 :
    ((holoCoordinates directData).gram 3).dimension = 14 :=
  holo_dimension_of_queries directData 3 2 14
    holo_representative_code003 holo_gram_dimension002

theorem holo_shape_code003 :
    directData.holoMaps[3]!.representative < 5 ∧
      directData.holoMaps[3]!.signs.size = directData.holoMaps[3]!.pairNumbers.size ∧
      directData.holoMaps[3]!.pairNumbers.size =
        ((holoCoordinates directData).gram 3).dimension := by
  apply holo_shape_of_queries directData 3 2 14
    holo_representative_code003 (by decide)
  · exact projection_of_list_query directData.holoMaps 3
      (fun m : BlockMap => m.signs.size) 14 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 3
      (fun m : BlockMap => m.pairNumbers.size) 14 (by decide +kernel)
  · exact holo_gram_dimension002

theorem mixed_representative_code003 :
    directData.mixedMaps[3]!.representative = 2 := by
  exact projection_of_list_query directData.mixedMaps 3 BlockMap.representative 2
    (by decide +kernel)

theorem mixed_dimension_code003 :
    ((mixedCoordinates directData).gram 3).dimension = 28 :=
  mixed_dimension_of_queries directData 3 2 28
    mixed_representative_code003 mixed_gram_dimension002

theorem mixed_shape_code003 :
    directData.mixedMaps[3]!.representative < 5 ∧
      directData.mixedMaps[3]!.signs.size = directData.mixedMaps[3]!.pairNumbers.size ∧
      directData.mixedMaps[3]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 3).dimension := by
  apply mixed_shape_of_queries directData 3 2 28
    mixed_representative_code003 (by decide)
  · exact projection_of_list_query directData.mixedMaps 3
      (fun m : BlockMap => m.signs.size) 28 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 3
      (fun m : BlockMap => m.pairNumbers.size) 28 (by decide +kernel)
  · exact mixed_gram_dimension002


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code004 :
    directData.holoMaps[4]!.representative = 1 := by
  exact projection_of_list_query directData.holoMaps 4 BlockMap.representative 1
    (by decide +kernel)

theorem holo_dimension_code004 :
    ((holoCoordinates directData).gram 4).dimension = 20 :=
  holo_dimension_of_queries directData 4 1 20
    holo_representative_code004 holo_gram_dimension001

theorem holo_shape_code004 :
    directData.holoMaps[4]!.representative < 5 ∧
      directData.holoMaps[4]!.signs.size = directData.holoMaps[4]!.pairNumbers.size ∧
      directData.holoMaps[4]!.pairNumbers.size =
        ((holoCoordinates directData).gram 4).dimension := by
  apply holo_shape_of_queries directData 4 1 20
    holo_representative_code004 (by decide)
  · exact projection_of_list_query directData.holoMaps 4
      (fun m : BlockMap => m.signs.size) 20 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 4
      (fun m : BlockMap => m.pairNumbers.size) 20 (by decide +kernel)
  · exact holo_gram_dimension001

theorem mixed_representative_code004 :
    directData.mixedMaps[4]!.representative = 1 := by
  exact projection_of_list_query directData.mixedMaps 4 BlockMap.representative 1
    (by decide +kernel)

theorem mixed_dimension_code004 :
    ((mixedCoordinates directData).gram 4).dimension = 40 :=
  mixed_dimension_of_queries directData 4 1 40
    mixed_representative_code004 mixed_gram_dimension001

theorem mixed_shape_code004 :
    directData.mixedMaps[4]!.representative < 5 ∧
      directData.mixedMaps[4]!.signs.size = directData.mixedMaps[4]!.pairNumbers.size ∧
      directData.mixedMaps[4]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 4).dimension := by
  apply mixed_shape_of_queries directData 4 1 40
    mixed_representative_code004 (by decide)
  · exact projection_of_list_query directData.mixedMaps 4
      (fun m : BlockMap => m.signs.size) 40 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 4
      (fun m : BlockMap => m.pairNumbers.size) 40 (by decide +kernel)
  · exact mixed_gram_dimension001


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code005 :
    directData.holoMaps[5]!.representative = 2 := by
  exact projection_of_list_query directData.holoMaps 5 BlockMap.representative 2
    (by decide +kernel)

theorem holo_dimension_code005 :
    ((holoCoordinates directData).gram 5).dimension = 14 :=
  holo_dimension_of_queries directData 5 2 14
    holo_representative_code005 holo_gram_dimension002

theorem holo_shape_code005 :
    directData.holoMaps[5]!.representative < 5 ∧
      directData.holoMaps[5]!.signs.size = directData.holoMaps[5]!.pairNumbers.size ∧
      directData.holoMaps[5]!.pairNumbers.size =
        ((holoCoordinates directData).gram 5).dimension := by
  apply holo_shape_of_queries directData 5 2 14
    holo_representative_code005 (by decide)
  · exact projection_of_list_query directData.holoMaps 5
      (fun m : BlockMap => m.signs.size) 14 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 5
      (fun m : BlockMap => m.pairNumbers.size) 14 (by decide +kernel)
  · exact holo_gram_dimension002

theorem mixed_representative_code005 :
    directData.mixedMaps[5]!.representative = 2 := by
  exact projection_of_list_query directData.mixedMaps 5 BlockMap.representative 2
    (by decide +kernel)

theorem mixed_dimension_code005 :
    ((mixedCoordinates directData).gram 5).dimension = 28 :=
  mixed_dimension_of_queries directData 5 2 28
    mixed_representative_code005 mixed_gram_dimension002

theorem mixed_shape_code005 :
    directData.mixedMaps[5]!.representative < 5 ∧
      directData.mixedMaps[5]!.signs.size = directData.mixedMaps[5]!.pairNumbers.size ∧
      directData.mixedMaps[5]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 5).dimension := by
  apply mixed_shape_of_queries directData 5 2 28
    mixed_representative_code005 (by decide)
  · exact projection_of_list_query directData.mixedMaps 5
      (fun m : BlockMap => m.signs.size) 28 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 5
      (fun m : BlockMap => m.pairNumbers.size) 28 (by decide +kernel)
  · exact mixed_gram_dimension002


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code006 :
    directData.holoMaps[6]!.representative = 2 := by
  exact projection_of_list_query directData.holoMaps 6 BlockMap.representative 2
    (by decide +kernel)

theorem holo_dimension_code006 :
    ((holoCoordinates directData).gram 6).dimension = 14 :=
  holo_dimension_of_queries directData 6 2 14
    holo_representative_code006 holo_gram_dimension002

theorem holo_shape_code006 :
    directData.holoMaps[6]!.representative < 5 ∧
      directData.holoMaps[6]!.signs.size = directData.holoMaps[6]!.pairNumbers.size ∧
      directData.holoMaps[6]!.pairNumbers.size =
        ((holoCoordinates directData).gram 6).dimension := by
  apply holo_shape_of_queries directData 6 2 14
    holo_representative_code006 (by decide)
  · exact projection_of_list_query directData.holoMaps 6
      (fun m : BlockMap => m.signs.size) 14 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 6
      (fun m : BlockMap => m.pairNumbers.size) 14 (by decide +kernel)
  · exact holo_gram_dimension002

theorem mixed_representative_code006 :
    directData.mixedMaps[6]!.representative = 2 := by
  exact projection_of_list_query directData.mixedMaps 6 BlockMap.representative 2
    (by decide +kernel)

theorem mixed_dimension_code006 :
    ((mixedCoordinates directData).gram 6).dimension = 28 :=
  mixed_dimension_of_queries directData 6 2 28
    mixed_representative_code006 mixed_gram_dimension002

theorem mixed_shape_code006 :
    directData.mixedMaps[6]!.representative < 5 ∧
      directData.mixedMaps[6]!.signs.size = directData.mixedMaps[6]!.pairNumbers.size ∧
      directData.mixedMaps[6]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 6).dimension := by
  apply mixed_shape_of_queries directData 6 2 28
    mixed_representative_code006 (by decide)
  · exact projection_of_list_query directData.mixedMaps 6
      (fun m : BlockMap => m.signs.size) 28 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 6
      (fun m : BlockMap => m.pairNumbers.size) 28 (by decide +kernel)
  · exact mixed_gram_dimension002


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code007 :
    directData.holoMaps[7]!.representative = 3 := by
  exact projection_of_list_query directData.holoMaps 7 BlockMap.representative 3
    (by decide +kernel)

theorem holo_dimension_code007 :
    ((holoCoordinates directData).gram 7).dimension = 9 :=
  holo_dimension_of_queries directData 7 3 9
    holo_representative_code007 holo_gram_dimension003

theorem holo_shape_code007 :
    directData.holoMaps[7]!.representative < 5 ∧
      directData.holoMaps[7]!.signs.size = directData.holoMaps[7]!.pairNumbers.size ∧
      directData.holoMaps[7]!.pairNumbers.size =
        ((holoCoordinates directData).gram 7).dimension := by
  apply holo_shape_of_queries directData 7 3 9
    holo_representative_code007 (by decide)
  · exact projection_of_list_query directData.holoMaps 7
      (fun m : BlockMap => m.signs.size) 9 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 7
      (fun m : BlockMap => m.pairNumbers.size) 9 (by decide +kernel)
  · exact holo_gram_dimension003

theorem mixed_representative_code007 :
    directData.mixedMaps[7]!.representative = 3 := by
  exact projection_of_list_query directData.mixedMaps 7 BlockMap.representative 3
    (by decide +kernel)

theorem mixed_dimension_code007 :
    ((mixedCoordinates directData).gram 7).dimension = 18 :=
  mixed_dimension_of_queries directData 7 3 18
    mixed_representative_code007 mixed_gram_dimension003

theorem mixed_shape_code007 :
    directData.mixedMaps[7]!.representative < 5 ∧
      directData.mixedMaps[7]!.signs.size = directData.mixedMaps[7]!.pairNumbers.size ∧
      directData.mixedMaps[7]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 7).dimension := by
  apply mixed_shape_of_queries directData 7 3 18
    mixed_representative_code007 (by decide)
  · exact projection_of_list_query directData.mixedMaps 7
      (fun m : BlockMap => m.signs.size) 18 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 7
      (fun m : BlockMap => m.pairNumbers.size) 18 (by decide +kernel)
  · exact mixed_gram_dimension003


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code008 :
    directData.holoMaps[8]!.representative = 1 := by
  exact projection_of_list_query directData.holoMaps 8 BlockMap.representative 1
    (by decide +kernel)

theorem holo_dimension_code008 :
    ((holoCoordinates directData).gram 8).dimension = 20 :=
  holo_dimension_of_queries directData 8 1 20
    holo_representative_code008 holo_gram_dimension001

theorem holo_shape_code008 :
    directData.holoMaps[8]!.representative < 5 ∧
      directData.holoMaps[8]!.signs.size = directData.holoMaps[8]!.pairNumbers.size ∧
      directData.holoMaps[8]!.pairNumbers.size =
        ((holoCoordinates directData).gram 8).dimension := by
  apply holo_shape_of_queries directData 8 1 20
    holo_representative_code008 (by decide)
  · exact projection_of_list_query directData.holoMaps 8
      (fun m : BlockMap => m.signs.size) 20 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 8
      (fun m : BlockMap => m.pairNumbers.size) 20 (by decide +kernel)
  · exact holo_gram_dimension001

theorem mixed_representative_code008 :
    directData.mixedMaps[8]!.representative = 1 := by
  exact projection_of_list_query directData.mixedMaps 8 BlockMap.representative 1
    (by decide +kernel)

theorem mixed_dimension_code008 :
    ((mixedCoordinates directData).gram 8).dimension = 40 :=
  mixed_dimension_of_queries directData 8 1 40
    mixed_representative_code008 mixed_gram_dimension001

theorem mixed_shape_code008 :
    directData.mixedMaps[8]!.representative < 5 ∧
      directData.mixedMaps[8]!.signs.size = directData.mixedMaps[8]!.pairNumbers.size ∧
      directData.mixedMaps[8]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 8).dimension := by
  apply mixed_shape_of_queries directData 8 1 40
    mixed_representative_code008 (by decide)
  · exact projection_of_list_query directData.mixedMaps 8
      (fun m : BlockMap => m.signs.size) 40 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 8
      (fun m : BlockMap => m.pairNumbers.size) 40 (by decide +kernel)
  · exact mixed_gram_dimension001


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code009 :
    directData.holoMaps[9]!.representative = 2 := by
  exact projection_of_list_query directData.holoMaps 9 BlockMap.representative 2
    (by decide +kernel)

theorem holo_dimension_code009 :
    ((holoCoordinates directData).gram 9).dimension = 14 :=
  holo_dimension_of_queries directData 9 2 14
    holo_representative_code009 holo_gram_dimension002

theorem holo_shape_code009 :
    directData.holoMaps[9]!.representative < 5 ∧
      directData.holoMaps[9]!.signs.size = directData.holoMaps[9]!.pairNumbers.size ∧
      directData.holoMaps[9]!.pairNumbers.size =
        ((holoCoordinates directData).gram 9).dimension := by
  apply holo_shape_of_queries directData 9 2 14
    holo_representative_code009 (by decide)
  · exact projection_of_list_query directData.holoMaps 9
      (fun m : BlockMap => m.signs.size) 14 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 9
      (fun m : BlockMap => m.pairNumbers.size) 14 (by decide +kernel)
  · exact holo_gram_dimension002

theorem mixed_representative_code009 :
    directData.mixedMaps[9]!.representative = 2 := by
  exact projection_of_list_query directData.mixedMaps 9 BlockMap.representative 2
    (by decide +kernel)

theorem mixed_dimension_code009 :
    ((mixedCoordinates directData).gram 9).dimension = 28 :=
  mixed_dimension_of_queries directData 9 2 28
    mixed_representative_code009 mixed_gram_dimension002

theorem mixed_shape_code009 :
    directData.mixedMaps[9]!.representative < 5 ∧
      directData.mixedMaps[9]!.signs.size = directData.mixedMaps[9]!.pairNumbers.size ∧
      directData.mixedMaps[9]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 9).dimension := by
  apply mixed_shape_of_queries directData 9 2 28
    mixed_representative_code009 (by decide)
  · exact projection_of_list_query directData.mixedMaps 9
      (fun m : BlockMap => m.signs.size) 28 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 9
      (fun m : BlockMap => m.pairNumbers.size) 28 (by decide +kernel)
  · exact mixed_gram_dimension002


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code010 :
    directData.holoMaps[10]!.representative = 2 := by
  exact projection_of_list_query directData.holoMaps 10 BlockMap.representative 2
    (by decide +kernel)

theorem holo_dimension_code010 :
    ((holoCoordinates directData).gram 10).dimension = 14 :=
  holo_dimension_of_queries directData 10 2 14
    holo_representative_code010 holo_gram_dimension002

theorem holo_shape_code010 :
    directData.holoMaps[10]!.representative < 5 ∧
      directData.holoMaps[10]!.signs.size = directData.holoMaps[10]!.pairNumbers.size ∧
      directData.holoMaps[10]!.pairNumbers.size =
        ((holoCoordinates directData).gram 10).dimension := by
  apply holo_shape_of_queries directData 10 2 14
    holo_representative_code010 (by decide)
  · exact projection_of_list_query directData.holoMaps 10
      (fun m : BlockMap => m.signs.size) 14 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 10
      (fun m : BlockMap => m.pairNumbers.size) 14 (by decide +kernel)
  · exact holo_gram_dimension002

theorem mixed_representative_code010 :
    directData.mixedMaps[10]!.representative = 2 := by
  exact projection_of_list_query directData.mixedMaps 10 BlockMap.representative 2
    (by decide +kernel)

theorem mixed_dimension_code010 :
    ((mixedCoordinates directData).gram 10).dimension = 28 :=
  mixed_dimension_of_queries directData 10 2 28
    mixed_representative_code010 mixed_gram_dimension002

theorem mixed_shape_code010 :
    directData.mixedMaps[10]!.representative < 5 ∧
      directData.mixedMaps[10]!.signs.size = directData.mixedMaps[10]!.pairNumbers.size ∧
      directData.mixedMaps[10]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 10).dimension := by
  apply mixed_shape_of_queries directData 10 2 28
    mixed_representative_code010 (by decide)
  · exact projection_of_list_query directData.mixedMaps 10
      (fun m : BlockMap => m.signs.size) 28 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 10
      (fun m : BlockMap => m.pairNumbers.size) 28 (by decide +kernel)
  · exact mixed_gram_dimension002


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code011 :
    directData.holoMaps[11]!.representative = 3 := by
  exact projection_of_list_query directData.holoMaps 11 BlockMap.representative 3
    (by decide +kernel)

theorem holo_dimension_code011 :
    ((holoCoordinates directData).gram 11).dimension = 9 :=
  holo_dimension_of_queries directData 11 3 9
    holo_representative_code011 holo_gram_dimension003

theorem holo_shape_code011 :
    directData.holoMaps[11]!.representative < 5 ∧
      directData.holoMaps[11]!.signs.size = directData.holoMaps[11]!.pairNumbers.size ∧
      directData.holoMaps[11]!.pairNumbers.size =
        ((holoCoordinates directData).gram 11).dimension := by
  apply holo_shape_of_queries directData 11 3 9
    holo_representative_code011 (by decide)
  · exact projection_of_list_query directData.holoMaps 11
      (fun m : BlockMap => m.signs.size) 9 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 11
      (fun m : BlockMap => m.pairNumbers.size) 9 (by decide +kernel)
  · exact holo_gram_dimension003

theorem mixed_representative_code011 :
    directData.mixedMaps[11]!.representative = 3 := by
  exact projection_of_list_query directData.mixedMaps 11 BlockMap.representative 3
    (by decide +kernel)

theorem mixed_dimension_code011 :
    ((mixedCoordinates directData).gram 11).dimension = 18 :=
  mixed_dimension_of_queries directData 11 3 18
    mixed_representative_code011 mixed_gram_dimension003

theorem mixed_shape_code011 :
    directData.mixedMaps[11]!.representative < 5 ∧
      directData.mixedMaps[11]!.signs.size = directData.mixedMaps[11]!.pairNumbers.size ∧
      directData.mixedMaps[11]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 11).dimension := by
  apply mixed_shape_of_queries directData 11 3 18
    mixed_representative_code011 (by decide)
  · exact projection_of_list_query directData.mixedMaps 11
      (fun m : BlockMap => m.signs.size) 18 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 11
      (fun m : BlockMap => m.pairNumbers.size) 18 (by decide +kernel)
  · exact mixed_gram_dimension003


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code012 :
    directData.holoMaps[12]!.representative = 2 := by
  exact projection_of_list_query directData.holoMaps 12 BlockMap.representative 2
    (by decide +kernel)

theorem holo_dimension_code012 :
    ((holoCoordinates directData).gram 12).dimension = 14 :=
  holo_dimension_of_queries directData 12 2 14
    holo_representative_code012 holo_gram_dimension002

theorem holo_shape_code012 :
    directData.holoMaps[12]!.representative < 5 ∧
      directData.holoMaps[12]!.signs.size = directData.holoMaps[12]!.pairNumbers.size ∧
      directData.holoMaps[12]!.pairNumbers.size =
        ((holoCoordinates directData).gram 12).dimension := by
  apply holo_shape_of_queries directData 12 2 14
    holo_representative_code012 (by decide)
  · exact projection_of_list_query directData.holoMaps 12
      (fun m : BlockMap => m.signs.size) 14 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 12
      (fun m : BlockMap => m.pairNumbers.size) 14 (by decide +kernel)
  · exact holo_gram_dimension002

theorem mixed_representative_code012 :
    directData.mixedMaps[12]!.representative = 2 := by
  exact projection_of_list_query directData.mixedMaps 12 BlockMap.representative 2
    (by decide +kernel)

theorem mixed_dimension_code012 :
    ((mixedCoordinates directData).gram 12).dimension = 28 :=
  mixed_dimension_of_queries directData 12 2 28
    mixed_representative_code012 mixed_gram_dimension002

theorem mixed_shape_code012 :
    directData.mixedMaps[12]!.representative < 5 ∧
      directData.mixedMaps[12]!.signs.size = directData.mixedMaps[12]!.pairNumbers.size ∧
      directData.mixedMaps[12]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 12).dimension := by
  apply mixed_shape_of_queries directData 12 2 28
    mixed_representative_code012 (by decide)
  · exact projection_of_list_query directData.mixedMaps 12
      (fun m : BlockMap => m.signs.size) 28 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 12
      (fun m : BlockMap => m.pairNumbers.size) 28 (by decide +kernel)
  · exact mixed_gram_dimension002


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code013 :
    directData.holoMaps[13]!.representative = 3 := by
  exact projection_of_list_query directData.holoMaps 13 BlockMap.representative 3
    (by decide +kernel)

theorem holo_dimension_code013 :
    ((holoCoordinates directData).gram 13).dimension = 9 :=
  holo_dimension_of_queries directData 13 3 9
    holo_representative_code013 holo_gram_dimension003

theorem holo_shape_code013 :
    directData.holoMaps[13]!.representative < 5 ∧
      directData.holoMaps[13]!.signs.size = directData.holoMaps[13]!.pairNumbers.size ∧
      directData.holoMaps[13]!.pairNumbers.size =
        ((holoCoordinates directData).gram 13).dimension := by
  apply holo_shape_of_queries directData 13 3 9
    holo_representative_code013 (by decide)
  · exact projection_of_list_query directData.holoMaps 13
      (fun m : BlockMap => m.signs.size) 9 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 13
      (fun m : BlockMap => m.pairNumbers.size) 9 (by decide +kernel)
  · exact holo_gram_dimension003

theorem mixed_representative_code013 :
    directData.mixedMaps[13]!.representative = 3 := by
  exact projection_of_list_query directData.mixedMaps 13 BlockMap.representative 3
    (by decide +kernel)

theorem mixed_dimension_code013 :
    ((mixedCoordinates directData).gram 13).dimension = 18 :=
  mixed_dimension_of_queries directData 13 3 18
    mixed_representative_code013 mixed_gram_dimension003

theorem mixed_shape_code013 :
    directData.mixedMaps[13]!.representative < 5 ∧
      directData.mixedMaps[13]!.signs.size = directData.mixedMaps[13]!.pairNumbers.size ∧
      directData.mixedMaps[13]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 13).dimension := by
  apply mixed_shape_of_queries directData 13 3 18
    mixed_representative_code013 (by decide)
  · exact projection_of_list_query directData.mixedMaps 13
      (fun m : BlockMap => m.signs.size) 18 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 13
      (fun m : BlockMap => m.pairNumbers.size) 18 (by decide +kernel)
  · exact mixed_gram_dimension003


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code014 :
    directData.holoMaps[14]!.representative = 3 := by
  exact projection_of_list_query directData.holoMaps 14 BlockMap.representative 3
    (by decide +kernel)

theorem holo_dimension_code014 :
    ((holoCoordinates directData).gram 14).dimension = 9 :=
  holo_dimension_of_queries directData 14 3 9
    holo_representative_code014 holo_gram_dimension003

theorem holo_shape_code014 :
    directData.holoMaps[14]!.representative < 5 ∧
      directData.holoMaps[14]!.signs.size = directData.holoMaps[14]!.pairNumbers.size ∧
      directData.holoMaps[14]!.pairNumbers.size =
        ((holoCoordinates directData).gram 14).dimension := by
  apply holo_shape_of_queries directData 14 3 9
    holo_representative_code014 (by decide)
  · exact projection_of_list_query directData.holoMaps 14
      (fun m : BlockMap => m.signs.size) 9 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 14
      (fun m : BlockMap => m.pairNumbers.size) 9 (by decide +kernel)
  · exact holo_gram_dimension003

theorem mixed_representative_code014 :
    directData.mixedMaps[14]!.representative = 3 := by
  exact projection_of_list_query directData.mixedMaps 14 BlockMap.representative 3
    (by decide +kernel)

theorem mixed_dimension_code014 :
    ((mixedCoordinates directData).gram 14).dimension = 18 :=
  mixed_dimension_of_queries directData 14 3 18
    mixed_representative_code014 mixed_gram_dimension003

theorem mixed_shape_code014 :
    directData.mixedMaps[14]!.representative < 5 ∧
      directData.mixedMaps[14]!.signs.size = directData.mixedMaps[14]!.pairNumbers.size ∧
      directData.mixedMaps[14]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 14).dimension := by
  apply mixed_shape_of_queries directData 14 3 18
    mixed_representative_code014 (by decide)
  · exact projection_of_list_query directData.mixedMaps 14
      (fun m : BlockMap => m.signs.size) 18 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 14
      (fun m : BlockMap => m.pairNumbers.size) 18 (by decide +kernel)
  · exact mixed_gram_dimension003


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code015 :
    directData.holoMaps[15]!.representative = 4 := by
  exact projection_of_list_query directData.holoMaps 15 BlockMap.representative 4
    (by decide +kernel)

theorem holo_dimension_code015 :
    ((holoCoordinates directData).gram 15).dimension = 3 :=
  holo_dimension_of_queries directData 15 4 3
    holo_representative_code015 holo_gram_dimension004

theorem holo_shape_code015 :
    directData.holoMaps[15]!.representative < 5 ∧
      directData.holoMaps[15]!.signs.size = directData.holoMaps[15]!.pairNumbers.size ∧
      directData.holoMaps[15]!.pairNumbers.size =
        ((holoCoordinates directData).gram 15).dimension := by
  apply holo_shape_of_queries directData 15 4 3
    holo_representative_code015 (by decide)
  · exact projection_of_list_query directData.holoMaps 15
      (fun m : BlockMap => m.signs.size) 3 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 15
      (fun m : BlockMap => m.pairNumbers.size) 3 (by decide +kernel)
  · exact holo_gram_dimension004

theorem mixed_representative_code015 :
    directData.mixedMaps[15]!.representative = 4 := by
  exact projection_of_list_query directData.mixedMaps 15 BlockMap.representative 4
    (by decide +kernel)

theorem mixed_dimension_code015 :
    ((mixedCoordinates directData).gram 15).dimension = 6 :=
  mixed_dimension_of_queries directData 15 4 6
    mixed_representative_code015 mixed_gram_dimension004

theorem mixed_shape_code015 :
    directData.mixedMaps[15]!.representative < 5 ∧
      directData.mixedMaps[15]!.signs.size = directData.mixedMaps[15]!.pairNumbers.size ∧
      directData.mixedMaps[15]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 15).dimension := by
  apply mixed_shape_of_queries directData 15 4 6
    mixed_representative_code015 (by decide)
  · exact projection_of_list_query directData.mixedMaps 15
      (fun m : BlockMap => m.signs.size) 6 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 15
      (fun m : BlockMap => m.pairNumbers.size) 6 (by decide +kernel)
  · exact mixed_gram_dimension004


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
