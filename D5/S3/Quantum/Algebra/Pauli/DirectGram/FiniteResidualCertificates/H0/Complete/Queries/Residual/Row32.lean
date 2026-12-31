/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row32
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row32_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row32.full_residual_row32_query
   digest: Exact full_residual_row32_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow32 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-11230553646026), (-2849015897871),
    (-1844367056883), 880375251756, (-21088277792153),
    5277406726020, 1066845145587, 8667919178490,
    (-15447289621049), 1415088362259, 3181333797291,
    3875114150193, 8035371088290, 8400766418187,
    5499185446997, (-2018944939869), (-641042608206),
    (-472365347025), (-1284593302278), (-11377063585914),
    26389180877631, 12194037918590, 6363197787804,
    (-16827046560324), (-12475111487982), (-17493256653015),
    435685402020, 1790417628527, 1917194753966199708,
    (-10146027867448), 4162543848684, 7639642849917,
    4138072695120, 425675668990, 10421636614818,
    (-6560301911085), (-29018242056375), 4804276296534,
    11026310574708, 11880854990433, 1145234652705,
    (-5181340761597), (-14787262555416), 425675668990,
    10421636614818, (-6560301911085), (-29018242056375),
    4804276296534, 11026310574708, 11880854990433,
    1145234652705, (-5181340761597), (-14787262555416),
    425675668990, 10421636614818, (-6560301911085),
    (-29018242056375), 4804276296534, 11026310574708,
    11880854990433, 1145234652705, (-5181340761597),
    (-14787262555416)]

def fullResidualRow32List : List Int :=
  [(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-11230553646026), (-2849015897871),
    (-1844367056883), 880375251756, (-21088277792153),
    5277406726020, 1066845145587, 8667919178490,
    (-15447289621049), 1415088362259, 3181333797291,
    3875114150193, 8035371088290, 8400766418187,
    5499185446997, (-2018944939869), (-641042608206),
    (-472365347025), (-1284593302278), (-11377063585914),
    26389180877631, 12194037918590, 6363197787804,
    (-16827046560324), (-12475111487982), (-17493256653015),
    435685402020, 1790417628527, 1917194753966199708,
    (-10146027867448), 4162543848684, 7639642849917,
    4138072695120, 425675668990, 10421636614818,
    (-6560301911085), (-29018242056375), 4804276296534,
    11026310574708, 11880854990433, 1145234652705,
    (-5181340761597), (-14787262555416), 425675668990,
    10421636614818, (-6560301911085), (-29018242056375),
    4804276296534, 11026310574708, 11880854990433,
    1145234652705, (-5181340761597), (-14787262555416),
    425675668990, 10421636614818, (-6560301911085),
    (-29018242056375), 4804276296534, 11026310574708,
    11880854990433, 1145234652705, (-5181340761597),
    (-14787262555416)]

theorem full_residual_row32_slice :
    (completeResidualFlat.drop 2144).take 67 = fullResidualRow32List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row32_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 32 j = fullResidualRow32 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2144 + j.val]! = fullResidualRow32 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow32List
    2144 67 j (fullResidualRow32 j) complete_residual_actual_toList full_residual_row32_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
