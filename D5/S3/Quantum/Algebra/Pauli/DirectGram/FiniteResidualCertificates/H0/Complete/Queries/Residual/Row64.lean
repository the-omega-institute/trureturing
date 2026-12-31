/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row64
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row64_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row64.full_residual_row64_query
   digest: Exact full_residual_row64_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow64 : Index → Int :=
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
    (-6209938657065), 13543311087306, 2438227386855,
    (-608245050699), 11564257735602, 12000183230178,
    (-7013105533434), 9033287841864, (-9387691258803),
    (-41463220539499), (-28341430229112), (-7064097715389),
    (-10384782315468), (-19696924819065), 1373022145287,
    9607948759773, 22168188193515, 23258159140437,
    6921288724428, 1917181772418011814, (-10172264763133),
    11928379044824]

def fullResidualRow64List : List Int :=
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
    (-6209938657065), 13543311087306, 2438227386855,
    (-608245050699), 11564257735602, 12000183230178,
    (-7013105533434), 9033287841864, (-9387691258803),
    (-41463220539499), (-28341430229112), (-7064097715389),
    (-10384782315468), (-19696924819065), 1373022145287,
    9607948759773, 22168188193515, 23258159140437,
    6921288724428, 1917181772418011814, (-10172264763133),
    11928379044824]

theorem full_residual_row64_slice :
    (completeResidualFlat.drop 4288).take 67 = fullResidualRow64List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row64_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 64 j = fullResidualRow64 j := by
  change IntegerResidualGenerated.H0.residualNumerators[4288 + j.val]! = fullResidualRow64 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow64List
    4288 67 j (fullResidualRow64 j) complete_residual_actual_toList full_residual_row64_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
