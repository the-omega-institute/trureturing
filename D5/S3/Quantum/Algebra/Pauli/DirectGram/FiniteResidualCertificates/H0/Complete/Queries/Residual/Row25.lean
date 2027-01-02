/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row25
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row25_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row25.full_residual_row25_query
   digest: Exact full_residual_row25_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow25 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-11230553646026), (-2849015897871),
    (-1844367056883), 880375251756, (-21088277792153),
    5277406726020, 1066845145587, 8667919178490,
    (-15447289621049), 1415088362259, 3181333797291,
    3875114150193, 8035371088290, 8400766418187,
    5499185446997, (-2018944939869), (-641042608206),
    (-472365347025), (-1284593302278), 3623005223706,
    5747719881431, 1917201533484184662, (-12079055361703),
    (-13339334844186), (-10015343514813), (-12264341071476),
    (-6867189495192), 26786963658312, 12194037918590,
    13050440888628, 3259520081103, 6583511410476,
    4334513853813, (-14525721775565), (-4495621231530),
    (-20078953959129), (-37629135621363), (-6283746406509),
    644452433196, 481714660713, (-668435576094),
    (-29044385919042), (-12445530993753), (-14525721775565),
    (-4495621231530), (-20078953959129), (-37629135621363),
    (-6283746406509), 644452433196, 481714660713,
    (-668435576094), (-29044385919042), (-12445530993753),
    (-14525721775565), (-4495621231530), (-20078953959129),
    (-37629135621363), (-6283746406509), 644452433196,
    481714660713, (-668435576094), (-29044385919042),
    (-12445530993753)]

def fullResidualRow25List : List Int :=
  [(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-11230553646026), (-2849015897871),
    (-1844367056883), 880375251756, (-21088277792153),
    5277406726020, 1066845145587, 8667919178490,
    (-15447289621049), 1415088362259, 3181333797291,
    3875114150193, 8035371088290, 8400766418187,
    5499185446997, (-2018944939869), (-641042608206),
    (-472365347025), (-1284593302278), 3623005223706,
    5747719881431, 1917201533484184662, (-12079055361703),
    (-13339334844186), (-10015343514813), (-12264341071476),
    (-6867189495192), 26786963658312, 12194037918590,
    13050440888628, 3259520081103, 6583511410476,
    4334513853813, (-14525721775565), (-4495621231530),
    (-20078953959129), (-37629135621363), (-6283746406509),
    644452433196, 481714660713, (-668435576094),
    (-29044385919042), (-12445530993753), (-14525721775565),
    (-4495621231530), (-20078953959129), (-37629135621363),
    (-6283746406509), 644452433196, 481714660713,
    (-668435576094), (-29044385919042), (-12445530993753),
    (-14525721775565), (-4495621231530), (-20078953959129),
    (-37629135621363), (-6283746406509), 644452433196,
    481714660713, (-668435576094), (-29044385919042),
    (-12445530993753)]

theorem full_residual_row25_slice :
    (completeResidualFlat.drop 1675).take 67 = fullResidualRow25List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row25_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 25 j = fullResidualRow25 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1675 + j.val]! = fullResidualRow25 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow25List
    1675 67 j (fullResidualRow25 j) complete_residual_actual_toList full_residual_row25_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
