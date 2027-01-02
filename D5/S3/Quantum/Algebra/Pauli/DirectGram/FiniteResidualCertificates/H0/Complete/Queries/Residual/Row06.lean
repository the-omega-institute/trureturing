/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row06
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row06_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row06.full_residual_row06_query
   digest: Exact full_residual_row06_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow06 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-2090215412274), 29484428251949,
    1917195940688695095, (-4850348685655), (-1288579375824),
    30623806255185, (-12824846550703), (-11854404630783),
    (-1288579375824), 30623806255185, (-12824846550703),
    (-11854404630783), 8061912175603, 14977504357530,
    (-1844367056883), (-663966580563), (-14510991974115),
    2675743879809, 2675743879809, 8061912175603,
    14977504357530, (-1844367056883), (-663966580563),
    (-14510991974115), 2675743879809, 2675743879809,
    8061912175603, 14977504357530, (-1844367056883),
    (-663966580563), (-14510991974115), 2675743879809,
    2675743879809, 8061912175603, 14977504357530,
    (-1844367056883), (-663966580563), (-14510991974115),
    2675743879809, 2675743879809, (-12521764389420),
    (-12521764389420), (-12521764389420), 8061912175603,
    14977504357530, (-1844367056883), (-663966580563),
    (-14510991974115), 2675743879809, 2675743879809,
    (-12521764389420), (-12521764389420), (-12521764389420),
    8061912175603, 14977504357530, (-1844367056883),
    (-663966580563), (-14510991974115), 2675743879809,
    2675743879809, (-12521764389420), (-12521764389420),
    (-12521764389420)]

def fullResidualRow06List : List Int :=
  [(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-2090215412274), 29484428251949,
    1917195940688695095, (-4850348685655), (-1288579375824),
    30623806255185, (-12824846550703), (-11854404630783),
    (-1288579375824), 30623806255185, (-12824846550703),
    (-11854404630783), 8061912175603, 14977504357530,
    (-1844367056883), (-663966580563), (-14510991974115),
    2675743879809, 2675743879809, 8061912175603,
    14977504357530, (-1844367056883), (-663966580563),
    (-14510991974115), 2675743879809, 2675743879809,
    8061912175603, 14977504357530, (-1844367056883),
    (-663966580563), (-14510991974115), 2675743879809,
    2675743879809, 8061912175603, 14977504357530,
    (-1844367056883), (-663966580563), (-14510991974115),
    2675743879809, 2675743879809, (-12521764389420),
    (-12521764389420), (-12521764389420), 8061912175603,
    14977504357530, (-1844367056883), (-663966580563),
    (-14510991974115), 2675743879809, 2675743879809,
    (-12521764389420), (-12521764389420), (-12521764389420),
    8061912175603, 14977504357530, (-1844367056883),
    (-663966580563), (-14510991974115), 2675743879809,
    2675743879809, (-12521764389420), (-12521764389420),
    (-12521764389420)]

theorem full_residual_row06_slice :
    (completeResidualFlat.drop 402).take 67 = fullResidualRow06List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row06_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 6 j = fullResidualRow06 j := by
  change IntegerResidualGenerated.H0.residualNumerators[402 + j.val]! = fullResidualRow06 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow06List
    402 67 j (fullResidualRow06 j) complete_residual_actual_toList full_residual_row06_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
