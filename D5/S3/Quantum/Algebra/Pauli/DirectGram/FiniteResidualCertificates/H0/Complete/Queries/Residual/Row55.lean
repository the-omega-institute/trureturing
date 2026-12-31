/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row55
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row55_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row55.full_residual_row55_query
   digest: Exact full_residual_row55_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow55 : Index → Int :=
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
    (-197698719262), 23434183638723, 5834302939905,
    2068266329922, 1883567019984, (-7059865058454),
    4882995392067, 3586116278823, (-6881329549731),
    (-13161229052158), 1917201520176892521, 17346176261513,
    6491623588281, (-13597521475824), (-6038588430732),
    (-15033246202689), 8931735622095, (-1133395162614),
    (-10426423091799), (-28341430229112), (-16899140243029),
    3337499927619]

def fullResidualRow55List : List Int :=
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
    (-197698719262), 23434183638723, 5834302939905,
    2068266329922, 1883567019984, (-7059865058454),
    4882995392067, 3586116278823, (-6881329549731),
    (-13161229052158), 1917201520176892521, 17346176261513,
    6491623588281, (-13597521475824), (-6038588430732),
    (-15033246202689), 8931735622095, (-1133395162614),
    (-10426423091799), (-28341430229112), (-16899140243029),
    3337499927619]

theorem full_residual_row55_slice :
    (completeResidualFlat.drop 3685).take 67 = fullResidualRow55List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row55_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 55 j = fullResidualRow55 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3685 + j.val]! = fullResidualRow55 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow55List
    3685 67 j (fullResidualRow55 j) complete_residual_actual_toList full_residual_row55_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
