/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Residual/Row65
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Residual/Row65.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_residual_row65_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow65 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 7610595391399, (-16436775105465),
    (-12521764389420), (-17323904269386), 9865910125357,
    2355481472058, 3937124367033, 2813153777577,
    2771865730348, 4829077208670, 11400302808180,
    11340842736366, 19244660588985, (-17766053266104),
    (-19004352302793), (-13454477192013), (-1757238947607),
    2350425545325, 8037848324649, 22996217799852,
    (-25089622040262), (-29044385919042), (-15880053705009),
    85732871445, 793659340695, 14642125559568,
    (-22018650698499), (-6633325270143), (-5181340761597),
    2980759055703, (-3858679129305), 3296980271442,
    8639880113865, 9143835356058, (-7841669958408),
    1704589547661, (-7599069261069), 9341546921850,
    (-5698394533689), (-13481348681229), (-11591307137553),
    (-197698719262), 23434183638723, 12383500516647,
    1191937669065, 8187257715780, (-4751423774955),
    9060211095507, 2047758940656, (-5614070282106),
    (-29058605275986), (-16899140243029), 2603326976679,
    (-1452337715961), (-17440442509698), (-1547678284932),
    (-6687358655757), 38697804412059, 16728929828832,
    11151209290728, (-10172264763133), 1917193059219948939,
    17238765075488]

def fullResidualRow65List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 7610595391399, (-16436775105465),
    (-12521764389420), (-17323904269386), 9865910125357,
    2355481472058, 3937124367033, 2813153777577,
    2771865730348, 4829077208670, 11400302808180,
    11340842736366, 19244660588985, (-17766053266104),
    (-19004352302793), (-13454477192013), (-1757238947607),
    2350425545325, 8037848324649, 22996217799852,
    (-25089622040262), (-29044385919042), (-15880053705009),
    85732871445, 793659340695, 14642125559568,
    (-22018650698499), (-6633325270143), (-5181340761597),
    2980759055703, (-3858679129305), 3296980271442,
    8639880113865, 9143835356058, (-7841669958408),
    1704589547661, (-7599069261069), 9341546921850,
    (-5698394533689), (-13481348681229), (-11591307137553),
    (-197698719262), 23434183638723, 12383500516647,
    1191937669065, 8187257715780, (-4751423774955),
    9060211095507, 2047758940656, (-5614070282106),
    (-29058605275986), (-16899140243029), 2603326976679,
    (-1452337715961), (-17440442509698), (-1547678284932),
    (-6687358655757), 38697804412059, 16728929828832,
    11151209290728, (-10172264763133), 1917193059219948939,
    17238765075488]

theorem full_residual_row65_slice :
    (completeResidualFlat.drop 4355).take 67 = fullResidualRow65List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row65_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 65 j = fullResidualRow65 j := by
  fin_cases j
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((0 : Index)).val]! = fullResidualRow65 ((0 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((0 : Index)) (fullResidualRow65 ((0 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((1 : Index)).val]! = fullResidualRow65 ((1 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((1 : Index)) (fullResidualRow65 ((1 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((2 : Index)).val]! = fullResidualRow65 ((2 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((2 : Index)) (fullResidualRow65 ((2 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((3 : Index)).val]! = fullResidualRow65 ((3 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((3 : Index)) (fullResidualRow65 ((3 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((4 : Index)).val]! = fullResidualRow65 ((4 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((4 : Index)) (fullResidualRow65 ((4 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((5 : Index)).val]! = fullResidualRow65 ((5 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((5 : Index)) (fullResidualRow65 ((5 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((6 : Index)).val]! = fullResidualRow65 ((6 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((6 : Index)) (fullResidualRow65 ((6 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((7 : Index)).val]! = fullResidualRow65 ((7 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((7 : Index)) (fullResidualRow65 ((7 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((8 : Index)).val]! = fullResidualRow65 ((8 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((8 : Index)) (fullResidualRow65 ((8 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((9 : Index)).val]! = fullResidualRow65 ((9 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((9 : Index)) (fullResidualRow65 ((9 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((10 : Index)).val]! = fullResidualRow65 ((10 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((10 : Index)) (fullResidualRow65 ((10 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((11 : Index)).val]! = fullResidualRow65 ((11 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((11 : Index)) (fullResidualRow65 ((11 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((12 : Index)).val]! = fullResidualRow65 ((12 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((12 : Index)) (fullResidualRow65 ((12 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((13 : Index)).val]! = fullResidualRow65 ((13 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((13 : Index)) (fullResidualRow65 ((13 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((14 : Index)).val]! = fullResidualRow65 ((14 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((14 : Index)) (fullResidualRow65 ((14 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((15 : Index)).val]! = fullResidualRow65 ((15 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((15 : Index)) (fullResidualRow65 ((15 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((16 : Index)).val]! = fullResidualRow65 ((16 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((16 : Index)) (fullResidualRow65 ((16 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((17 : Index)).val]! = fullResidualRow65 ((17 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((17 : Index)) (fullResidualRow65 ((17 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((18 : Index)).val]! = fullResidualRow65 ((18 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((18 : Index)) (fullResidualRow65 ((18 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((19 : Index)).val]! = fullResidualRow65 ((19 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((19 : Index)) (fullResidualRow65 ((19 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((20 : Index)).val]! = fullResidualRow65 ((20 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((20 : Index)) (fullResidualRow65 ((20 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((21 : Index)).val]! = fullResidualRow65 ((21 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((21 : Index)) (fullResidualRow65 ((21 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((22 : Index)).val]! = fullResidualRow65 ((22 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((22 : Index)) (fullResidualRow65 ((22 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((23 : Index)).val]! = fullResidualRow65 ((23 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((23 : Index)) (fullResidualRow65 ((23 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((24 : Index)).val]! = fullResidualRow65 ((24 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((24 : Index)) (fullResidualRow65 ((24 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((25 : Index)).val]! = fullResidualRow65 ((25 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((25 : Index)) (fullResidualRow65 ((25 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((26 : Index)).val]! = fullResidualRow65 ((26 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((26 : Index)) (fullResidualRow65 ((26 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((27 : Index)).val]! = fullResidualRow65 ((27 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((27 : Index)) (fullResidualRow65 ((27 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((28 : Index)).val]! = fullResidualRow65 ((28 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((28 : Index)) (fullResidualRow65 ((28 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((29 : Index)).val]! = fullResidualRow65 ((29 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((29 : Index)) (fullResidualRow65 ((29 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((30 : Index)).val]! = fullResidualRow65 ((30 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((30 : Index)) (fullResidualRow65 ((30 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((31 : Index)).val]! = fullResidualRow65 ((31 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((31 : Index)) (fullResidualRow65 ((31 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((32 : Index)).val]! = fullResidualRow65 ((32 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((32 : Index)) (fullResidualRow65 ((32 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((33 : Index)).val]! = fullResidualRow65 ((33 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((33 : Index)) (fullResidualRow65 ((33 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((34 : Index)).val]! = fullResidualRow65 ((34 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((34 : Index)) (fullResidualRow65 ((34 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((35 : Index)).val]! = fullResidualRow65 ((35 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((35 : Index)) (fullResidualRow65 ((35 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((36 : Index)).val]! = fullResidualRow65 ((36 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((36 : Index)) (fullResidualRow65 ((36 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((37 : Index)).val]! = fullResidualRow65 ((37 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((37 : Index)) (fullResidualRow65 ((37 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((38 : Index)).val]! = fullResidualRow65 ((38 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((38 : Index)) (fullResidualRow65 ((38 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((39 : Index)).val]! = fullResidualRow65 ((39 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((39 : Index)) (fullResidualRow65 ((39 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((40 : Index)).val]! = fullResidualRow65 ((40 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((40 : Index)) (fullResidualRow65 ((40 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((41 : Index)).val]! = fullResidualRow65 ((41 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((41 : Index)) (fullResidualRow65 ((41 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((42 : Index)).val]! = fullResidualRow65 ((42 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((42 : Index)) (fullResidualRow65 ((42 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((43 : Index)).val]! = fullResidualRow65 ((43 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((43 : Index)) (fullResidualRow65 ((43 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((44 : Index)).val]! = fullResidualRow65 ((44 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((44 : Index)) (fullResidualRow65 ((44 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((45 : Index)).val]! = fullResidualRow65 ((45 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((45 : Index)) (fullResidualRow65 ((45 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((46 : Index)).val]! = fullResidualRow65 ((46 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((46 : Index)) (fullResidualRow65 ((46 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((47 : Index)).val]! = fullResidualRow65 ((47 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((47 : Index)) (fullResidualRow65 ((47 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((48 : Index)).val]! = fullResidualRow65 ((48 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((48 : Index)) (fullResidualRow65 ((48 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((49 : Index)).val]! = fullResidualRow65 ((49 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((49 : Index)) (fullResidualRow65 ((49 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((50 : Index)).val]! = fullResidualRow65 ((50 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((50 : Index)) (fullResidualRow65 ((50 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((51 : Index)).val]! = fullResidualRow65 ((51 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((51 : Index)) (fullResidualRow65 ((51 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((52 : Index)).val]! = fullResidualRow65 ((52 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((52 : Index)) (fullResidualRow65 ((52 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((53 : Index)).val]! = fullResidualRow65 ((53 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((53 : Index)) (fullResidualRow65 ((53 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((54 : Index)).val]! = fullResidualRow65 ((54 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((54 : Index)) (fullResidualRow65 ((54 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((55 : Index)).val]! = fullResidualRow65 ((55 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((55 : Index)) (fullResidualRow65 ((55 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((56 : Index)).val]! = fullResidualRow65 ((56 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((56 : Index)) (fullResidualRow65 ((56 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((57 : Index)).val]! = fullResidualRow65 ((57 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((57 : Index)) (fullResidualRow65 ((57 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((58 : Index)).val]! = fullResidualRow65 ((58 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((58 : Index)) (fullResidualRow65 ((58 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((59 : Index)).val]! = fullResidualRow65 ((59 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((59 : Index)) (fullResidualRow65 ((59 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((60 : Index)).val]! = fullResidualRow65 ((60 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((60 : Index)) (fullResidualRow65 ((60 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((61 : Index)).val]! = fullResidualRow65 ((61 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((61 : Index)) (fullResidualRow65 ((61 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((62 : Index)).val]! = fullResidualRow65 ((62 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((62 : Index)) (fullResidualRow65 ((62 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((63 : Index)).val]! = fullResidualRow65 ((63 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((63 : Index)) (fullResidualRow65 ((63 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((64 : Index)).val]! = fullResidualRow65 ((64 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((64 : Index)) (fullResidualRow65 ((64 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · change IntegerResidualGenerated.H0.residualNumerators[4355 + ((65 : Index)).val]! = fullResidualRow65 ((65 : Index))
    refine array_entry_of_cached_list_row
      IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow65List
      4355 67 ((65 : Index)) (fullResidualRow65 ((65 : Index))) complete_residual_actual_toList full_residual_row65_slice ?_
    decide +kernel
  · exact residual_65_66
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow65 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-42982186236363), 2605258570563,
    15927371424261, 4645039376934, 45781869196107,
    28177384086324, 41494760768934, (-24411756141740),
    (-8131323391983), (-14157155311200), (-15118735217751),
    61666207513713, 21351269433087, 49894122164931,
    14680552364577, (-6733452826980), 13854870606654,
    4981307524182, (-6640823139390), (-18858996602523),
    (-24090487436961), (-52356455015931), 29859612854643,
    90186072264387, 55580667847848, 5294912803983,
    (-10739834820594), (-15007464300213), (-6307178928039),
    (-10315754096934), (-12463710397875), (-52143854360400),
    9645461376507, 57616448899977, 31515243979230,
    38943589001427, 8998844067081, 11448866814858,
    (-22026097582731), (-12184837810266), (-21939958471068),
    1822992920188, (-24509739431133), 34822340643321,
    (-14622729592878), 9486684352629, (-17146365146163),
    (-13329047348100), (-67077811576578), 7219681820822563884,
    (-78218231765817)]

def fullResidualRow65List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-42982186236363), 2605258570563,
    15927371424261, 4645039376934, 45781869196107,
    28177384086324, 41494760768934, (-24411756141740),
    (-8131323391983), (-14157155311200), (-15118735217751),
    61666207513713, 21351269433087, 49894122164931,
    14680552364577, (-6733452826980), 13854870606654,
    4981307524182, (-6640823139390), (-18858996602523),
    (-24090487436961), (-52356455015931), 29859612854643,
    90186072264387, 55580667847848, 5294912803983,
    (-10739834820594), (-15007464300213), (-6307178928039),
    (-10315754096934), (-12463710397875), (-52143854360400),
    9645461376507, 57616448899977, 31515243979230,
    38943589001427, 8998844067081, 11448866814858,
    (-22026097582731), (-12184837810266), (-21939958471068),
    1822992920188, (-24509739431133), 34822340643321,
    (-14622729592878), 9486684352629, (-17146365146163),
    (-13329047348100), (-67077811576578), 7219681820822563884,
    (-78218231765817)]

theorem full_residual_row65_slice :
    (completeResidualFlat.drop 4355).take 67 = fullResidualRow65List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row65_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 65 j = fullResidualRow65 j := by
  change IntegerResidualGenerated.K0.residualNumerators[4355 + j.val]! = fullResidualRow65 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow65List
    4355 67 j (fullResidualRow65 j) complete_residual_actual_toList full_residual_row65_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
