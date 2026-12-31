/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row47
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row47_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row47.full_residual_row47_query
   digest: Exact full_residual_row47_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow47 : Index → Int :=
  ![(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 105188282911404, (-9843152101893),
    (-4712196606480), (-19200844282653), 56198996944695,
    14162766397659, 12781486647072, 9419527151892,
    96096913717068, (-42396249405906), (-40713103726416),
    (-46474143251085), 113603332650192, (-9874240444431),
    12505099297086, (-42681885285105), (-73318010121477),
    (-28581415924050), (-17583218043138), 69107395146174,
    14003317710954, 22945085988957, (-20885852663577),
    (-66069177535152), (-14229929495331), (-5180954808051),
    68231145736710, 15121068527268, 15540190789464,
    (-28831429443267), (-82270514201931), (-25529509580355),
    (-28590303464613), 39739902413904, (-46796413971582),
    (-27688050145899), (-15672153062907), (-10247020696836),
    (-7311331039122), (-19749693139209), (-48637665459999),
    (-36959285544984), (-4906778421699), 7219896302099005470,
    (-47617131771506), (-17434957382282), (-12892543342283),
    12280408144081, 10529035609741, 2809820372920,
    (-23219923234673), (-21845776619810), 2167318334104,
    50317534078020, (-77915209512096), (-47733035122872),
    (-43190621082873), (-18017669596509), (-19769042130849),
    (-27488257367670), (-53518000975263), (-52143854360400),
    (-28130759406486)]

def fullResidualRow47List : List Int :=
  [(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 105188282911404, (-9843152101893),
    (-4712196606480), (-19200844282653), 56198996944695,
    14162766397659, 12781486647072, 9419527151892,
    96096913717068, (-42396249405906), (-40713103726416),
    (-46474143251085), 113603332650192, (-9874240444431),
    12505099297086, (-42681885285105), (-73318010121477),
    (-28581415924050), (-17583218043138), 69107395146174,
    14003317710954, 22945085988957, (-20885852663577),
    (-66069177535152), (-14229929495331), (-5180954808051),
    68231145736710, 15121068527268, 15540190789464,
    (-28831429443267), (-82270514201931), (-25529509580355),
    (-28590303464613), 39739902413904, (-46796413971582),
    (-27688050145899), (-15672153062907), (-10247020696836),
    (-7311331039122), (-19749693139209), (-48637665459999),
    (-36959285544984), (-4906778421699), 7219896302099005470,
    (-47617131771506), (-17434957382282), (-12892543342283),
    12280408144081, 10529035609741, 2809820372920,
    (-23219923234673), (-21845776619810), 2167318334104,
    50317534078020, (-77915209512096), (-47733035122872),
    (-43190621082873), (-18017669596509), (-19769042130849),
    (-27488257367670), (-53518000975263), (-52143854360400),
    (-28130759406486)]

theorem full_residual_row47_slice :
    (completeResidualFlat.drop 3149).take 67 = fullResidualRow47List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row47_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 47 j = fullResidualRow47 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3149 + j.val]! = fullResidualRow47 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow47List
    3149 67 j (fullResidualRow47 j) complete_residual_actual_toList full_residual_row47_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
