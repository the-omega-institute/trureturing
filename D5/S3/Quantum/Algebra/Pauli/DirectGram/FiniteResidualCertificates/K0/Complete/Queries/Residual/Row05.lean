/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row05
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row05_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row05.full_residual_row05_query
   digest: Exact full_residual_row05_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow05 : Index → Int :=
  ![(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-3976614631847), 7219793745974396862,
    (-66622951438032), (-50728664497170), (-51141367220031),
    14338911545079, 16274429973846, 32168716914708,
    (-51141367220031), 14338911545079, 16274429973846,
    32168716914708, (-9843152101893), 32000716179234,
    8398635458499, 24292922399361, (-11807884495638),
    (-29133571075191), (-29133571075191), (-9843152101893),
    32000716179234, 8398635458499, 24292922399361,
    (-11807884495638), (-29133571075191), (-29133571075191),
    (-9843152101893), 32000716179234, 8398635458499,
    24292922399361, (-11807884495638), (-29133571075191),
    (-29133571075191), (-9843152101893), 32000716179234,
    8398635458499, 24292922399361, (-11807884495638),
    (-29133571075191), (-29133571075191), 6317062247367,
    6317062247367, 6317062247367, (-9843152101893),
    32000716179234, 8398635458499, 24292922399361,
    (-11807884495638), (-29133571075191), (-29133571075191),
    6317062247367, 6317062247367, 6317062247367,
    (-9843152101893), 32000716179234, 8398635458499,
    24292922399361, (-11807884495638), (-29133571075191),
    (-29133571075191), 6317062247367, 6317062247367,
    6317062247367]

def fullResidualRow05List : List Int :=
  [(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-3976614631847), 7219793745974396862,
    (-66622951438032), (-50728664497170), (-51141367220031),
    14338911545079, 16274429973846, 32168716914708,
    (-51141367220031), 14338911545079, 16274429973846,
    32168716914708, (-9843152101893), 32000716179234,
    8398635458499, 24292922399361, (-11807884495638),
    (-29133571075191), (-29133571075191), (-9843152101893),
    32000716179234, 8398635458499, 24292922399361,
    (-11807884495638), (-29133571075191), (-29133571075191),
    (-9843152101893), 32000716179234, 8398635458499,
    24292922399361, (-11807884495638), (-29133571075191),
    (-29133571075191), (-9843152101893), 32000716179234,
    8398635458499, 24292922399361, (-11807884495638),
    (-29133571075191), (-29133571075191), 6317062247367,
    6317062247367, 6317062247367, (-9843152101893),
    32000716179234, 8398635458499, 24292922399361,
    (-11807884495638), (-29133571075191), (-29133571075191),
    6317062247367, 6317062247367, 6317062247367,
    (-9843152101893), 32000716179234, 8398635458499,
    24292922399361, (-11807884495638), (-29133571075191),
    (-29133571075191), 6317062247367, 6317062247367,
    6317062247367]

theorem full_residual_row05_slice :
    (completeResidualFlat.drop 335).take 67 = fullResidualRow05List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row05_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 5 j = fullResidualRow05 j := by
  change IntegerResidualGenerated.K0.residualNumerators[335 + j.val]! = fullResidualRow05 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow05List
    335 67 j (fullResidualRow05 j) complete_residual_actual_toList full_residual_row05_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
