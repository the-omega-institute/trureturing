/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row45
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row45_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row45.full_residual_row45_query
   digest: Exact full_residual_row45_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow45 : Index → Int :=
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
    8639880113865, 14936851198137, 1415844746823,
    7224505565784, (-3462764612229), (-8790413120697),
    (-20043880684035), (-15173269887555), (-6474288869092),
    1917196442013750183, 29774433661214, 1909191108513,
    (-205268572509), (-2171712880194), (-12703846987689),
    615843692178, 1775483806239, (-4083469029354),
    (-6209938657065), (-197698719262), 23940804002973,
    1909191108513, (-205268572509), (-2171712880194),
    (-12703846987689), 615843692178, 1775483806239,
    (-4083469029354), (-6209938657065), (-197698719262),
    23940804002973]

def fullResidualRow45List : List Int :=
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
    8639880113865, 14936851198137, 1415844746823,
    7224505565784, (-3462764612229), (-8790413120697),
    (-20043880684035), (-15173269887555), (-6474288869092),
    1917196442013750183, 29774433661214, 1909191108513,
    (-205268572509), (-2171712880194), (-12703846987689),
    615843692178, 1775483806239, (-4083469029354),
    (-6209938657065), (-197698719262), 23940804002973,
    1909191108513, (-205268572509), (-2171712880194),
    (-12703846987689), 615843692178, 1775483806239,
    (-4083469029354), (-6209938657065), (-197698719262),
    23940804002973]

theorem full_residual_row45_slice :
    (completeResidualFlat.drop 3015).take 67 = fullResidualRow45List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row45_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 45 j = fullResidualRow45 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3015 + j.val]! = fullResidualRow45 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow45List
    3015 67 j (fullResidualRow45 j) complete_residual_actual_toList full_residual_row45_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
