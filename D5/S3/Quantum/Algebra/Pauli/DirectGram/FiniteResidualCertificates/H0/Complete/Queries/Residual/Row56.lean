/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row56
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row56_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row56.full_residual_row56_query
   digest: Exact full_residual_row56_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow56 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 7610595391399, (-16436775105465),
    (-12521764389420), (-17323904269386), 9865910125357,
    2355481472058, 3937124367033, 2813153777577,
    2771865730348, 4829077208670, 11400302808180,
    11340842736366, 19244660588985, (-17766053266104),
    (-19004352302793), (-13454477192013), (-1757238947607),
    2350425545325, 8037848324649, 7996148990232,
    (-7913384779014), (-12445530993753), (-558068066127),
    699149910030, (-751803144378), 7088055446043,
    20268993625749, (-7347404947233), (-14787262555416),
    (-425091914598), (-15320127484155), (-2808477592557),
    6073778519172, (-2579279350245), (-6083449016931),
    8561541363804, (-2491360134120), 9007183233048,
    (-22796265294231), (-32885223052968), 13659596996760,
    23940804002973, 12706674459578, (-3808959267960),
    3111605196921, 8025636761649, (-2667038005983),
    3833749628787, (-14226636556197), (-27000085995948),
    9274942185608, 17346176261513, 1917209687520254556,
    (-1612513491186), (-8578642022808), 4079021896950,
    (-6664878564201), 11858030444832, (-14970607411617),
    (-26569638951999), (-7064097715389), 2603326976679,
    (-13056298724227)]

def fullResidualRow56List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 7610595391399, (-16436775105465),
    (-12521764389420), (-17323904269386), 9865910125357,
    2355481472058, 3937124367033, 2813153777577,
    2771865730348, 4829077208670, 11400302808180,
    11340842736366, 19244660588985, (-17766053266104),
    (-19004352302793), (-13454477192013), (-1757238947607),
    2350425545325, 8037848324649, 7996148990232,
    (-7913384779014), (-12445530993753), (-558068066127),
    699149910030, (-751803144378), 7088055446043,
    20268993625749, (-7347404947233), (-14787262555416),
    (-425091914598), (-15320127484155), (-2808477592557),
    6073778519172, (-2579279350245), (-6083449016931),
    8561541363804, (-2491360134120), 9007183233048,
    (-22796265294231), (-32885223052968), 13659596996760,
    23940804002973, 12706674459578, (-3808959267960),
    3111605196921, 8025636761649, (-2667038005983),
    3833749628787, (-14226636556197), (-27000085995948),
    9274942185608, 17346176261513, 1917209687520254556,
    (-1612513491186), (-8578642022808), 4079021896950,
    (-6664878564201), 11858030444832, (-14970607411617),
    (-26569638951999), (-7064097715389), 2603326976679,
    (-13056298724227)]

theorem full_residual_row56_slice :
    (completeResidualFlat.drop 3752).take 67 = fullResidualRow56List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row56_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 56 j = fullResidualRow56 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3752 + j.val]! = fullResidualRow56 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow56List
    3752 67 j (fullResidualRow56 j) complete_residual_actual_toList full_residual_row56_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
