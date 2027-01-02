/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row44
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row44_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row44.full_residual_row44_query
   digest: Exact full_residual_row44_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow44 : Index → Int :=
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
    10806468702744, 6600054108516, (-4916566627323),
    6069276931224, 8756613738522, (-29395958404020),
    (-17590580437209), (-23479119518634), 1917177582603373233,
    (-6474288869092), 18776615265221, (-9166979457948),
    977792068968, 4188530500869, 7031003378685,
    (-12474229575522), 11744256068688, (-4873846644810),
    (-22322435992186), (-11591307137553), 13659596996760,
    (-9166979457948), 977792068968, 4188530500869,
    7031003378685, (-12474229575522), 11744256068688,
    (-4873846644810), (-22322435992186), (-11591307137553),
    13659596996760]

def fullResidualRow44List : List Int :=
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
    10806468702744, 6600054108516, (-4916566627323),
    6069276931224, 8756613738522, (-29395958404020),
    (-17590580437209), (-23479119518634), 1917177582603373233,
    (-6474288869092), 18776615265221, (-9166979457948),
    977792068968, 4188530500869, 7031003378685,
    (-12474229575522), 11744256068688, (-4873846644810),
    (-22322435992186), (-11591307137553), 13659596996760,
    (-9166979457948), 977792068968, 4188530500869,
    7031003378685, (-12474229575522), 11744256068688,
    (-4873846644810), (-22322435992186), (-11591307137553),
    13659596996760]

theorem full_residual_row44_slice :
    (completeResidualFlat.drop 2948).take 67 = fullResidualRow44List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row44_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 44 j = fullResidualRow44 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2948 + j.val]! = fullResidualRow44 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow44List
    2948 67 j (fullResidualRow44 j) complete_residual_actual_toList full_residual_row44_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
