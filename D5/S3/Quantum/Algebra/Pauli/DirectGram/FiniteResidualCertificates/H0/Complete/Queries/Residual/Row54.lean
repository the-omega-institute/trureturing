/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row54
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row54_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row54.full_residual_row54_query
   digest: Exact full_residual_row54_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow54 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 7610595391399, (-16436775105465),
    (-12521764389420), (-17323904269386), 9865910125357,
    2355481472058, 3937124367033, 2813153777577,
    2771865730348, 4829077208670, 11400302808180,
    11340842736366, 14570267029329, 16499381435901,
    7714754950695, 1285687888134, 23572443983166,
    1899324495003, 16510643074575, 19647393582648,
    7301039222334, (-668435576094), (-8988727482306),
    22885592297139, (-8459300094960), 7750072620147,
    58361689932, 4962663672252, 1145234652705,
    (-5767369674066), 27676100518638, (-2685455646159),
    10806468702744, 807038266437, (-14174081332554),
    549360913101, 4620309089682, (-11263998361473),
    (-3245094286863), (-21787198312308), (-22322435992186),
    (-6209938657065), 13543311087306, (-4110970189887),
    268083610158, 5260567039806, 9691741946679,
    (-11190321236874), 10571645180031, (-10654950526428),
    1917179707843688145, (-13161229052158), 9274942185608,
    (-518830843128), (-16635313039917), (-3899197255239),
    480751958115, (-8379189851175), 4614524894265,
    (-15437652912825), (-41463220539499), (-29058605275986),
    (-6622434038220)]

def fullResidualRow54List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 7610595391399, (-16436775105465),
    (-12521764389420), (-17323904269386), 9865910125357,
    2355481472058, 3937124367033, 2813153777577,
    2771865730348, 4829077208670, 11400302808180,
    11340842736366, 14570267029329, 16499381435901,
    7714754950695, 1285687888134, 23572443983166,
    1899324495003, 16510643074575, 19647393582648,
    7301039222334, (-668435576094), (-8988727482306),
    22885592297139, (-8459300094960), 7750072620147,
    58361689932, 4962663672252, 1145234652705,
    (-5767369674066), 27676100518638, (-2685455646159),
    10806468702744, 807038266437, (-14174081332554),
    549360913101, 4620309089682, (-11263998361473),
    (-3245094286863), (-21787198312308), (-22322435992186),
    (-6209938657065), 13543311087306, (-4110970189887),
    268083610158, 5260567039806, 9691741946679,
    (-11190321236874), 10571645180031, (-10654950526428),
    1917179707843688145, (-13161229052158), 9274942185608,
    (-518830843128), (-16635313039917), (-3899197255239),
    480751958115, (-8379189851175), 4614524894265,
    (-15437652912825), (-41463220539499), (-29058605275986),
    (-6622434038220)]

theorem full_residual_row54_slice :
    (completeResidualFlat.drop 3618).take 67 = fullResidualRow54List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row54_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 54 j = fullResidualRow54 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3618 + j.val]! = fullResidualRow54 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow54List
    3618 67 j (fullResidualRow54 j) complete_residual_actual_toList full_residual_row54_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
