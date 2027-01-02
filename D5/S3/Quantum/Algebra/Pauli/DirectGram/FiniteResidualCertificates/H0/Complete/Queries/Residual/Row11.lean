/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row11
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row11_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row11.full_residual_row11_query
   digest: Exact full_residual_row11_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow11 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, 10692356686557, 8484885529263,
    (-11854404630783), 9286408964789, (-11945069508504),
    11273781438590, (-7672165639897), 1917208756239868806,
    183370863936, 19891100330673, (-25738057239609),
    (-18958118256979), 14799987943741, 18822997365315,
    8667919178490, (-8468313766692), (-25037572957683),
    (-12615808110399), 9131872234485, 14799987943741,
    18822997365315, 8667919178490, (-8468313766692),
    (-25037572957683), (-12615808110399), 9131872234485,
    14799987943741, 18822997365315, 8667919178490,
    (-8468313766692), (-25037572957683), (-12615808110399),
    9131872234485, 14799987943741, 18822997365315,
    8667919178490, (-8468313766692), (-25037572957683),
    (-12615808110399), 9131872234485, 2813153777577,
    2813153777577, 2813153777577, 14799987943741,
    18822997365315, 8667919178490, (-8468313766692),
    (-25037572957683), (-12615808110399), 9131872234485,
    2813153777577, 2813153777577, 2813153777577,
    14799987943741, 18822997365315, 8667919178490,
    (-8468313766692), (-25037572957683), (-12615808110399),
    9131872234485, 2813153777577, 2813153777577,
    2813153777577]

def fullResidualRow11List : List Int :=
  [(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, 10692356686557, 8484885529263,
    (-11854404630783), 9286408964789, (-11945069508504),
    11273781438590, (-7672165639897), 1917208756239868806,
    183370863936, 19891100330673, (-25738057239609),
    (-18958118256979), 14799987943741, 18822997365315,
    8667919178490, (-8468313766692), (-25037572957683),
    (-12615808110399), 9131872234485, 14799987943741,
    18822997365315, 8667919178490, (-8468313766692),
    (-25037572957683), (-12615808110399), 9131872234485,
    14799987943741, 18822997365315, 8667919178490,
    (-8468313766692), (-25037572957683), (-12615808110399),
    9131872234485, 14799987943741, 18822997365315,
    8667919178490, (-8468313766692), (-25037572957683),
    (-12615808110399), 9131872234485, 2813153777577,
    2813153777577, 2813153777577, 14799987943741,
    18822997365315, 8667919178490, (-8468313766692),
    (-25037572957683), (-12615808110399), 9131872234485,
    2813153777577, 2813153777577, 2813153777577,
    14799987943741, 18822997365315, 8667919178490,
    (-8468313766692), (-25037572957683), (-12615808110399),
    9131872234485, 2813153777577, 2813153777577,
    2813153777577]

theorem full_residual_row11_slice :
    (completeResidualFlat.drop 737).take 67 = fullResidualRow11List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row11_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 11 j = fullResidualRow11 j := by
  change IntegerResidualGenerated.H0.residualNumerators[737 + j.val]! = fullResidualRow11 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow11List
    737 67 j (fullResidualRow11 j) complete_residual_actual_toList full_residual_row11_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
