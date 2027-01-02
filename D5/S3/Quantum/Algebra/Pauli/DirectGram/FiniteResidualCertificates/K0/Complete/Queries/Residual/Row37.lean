/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row37
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row37_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row37.full_residual_row37_query
   digest: Exact full_residual_row37_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow37 : Index → Int :=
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
    (-28590303464613), 7219877499514225656, (-62533673734070),
    (-19318877729129), (-23898423061667), 2510423606383,
    (-11754006799502), (-8979989518577), (-31711834676819),
    (-25371148457072), (-18009687411947), 39739902413904,
    (-89518980292929), (-46304184287988), (-50883729620526),
    (-24474882952476), (-38739313358361), (-35965296077436),
    (-58697141235678), (-52356455015931), (-44994993970806),
    39739902413904, (-89518980292929), (-46304184287988),
    (-50883729620526), (-24474882952476), (-38739313358361),
    (-35965296077436), (-58697141235678), (-52356455015931),
    (-44994993970806)]

def fullResidualRow37List : List Int :=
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
    (-28590303464613), 7219877499514225656, (-62533673734070),
    (-19318877729129), (-23898423061667), 2510423606383,
    (-11754006799502), (-8979989518577), (-31711834676819),
    (-25371148457072), (-18009687411947), 39739902413904,
    (-89518980292929), (-46304184287988), (-50883729620526),
    (-24474882952476), (-38739313358361), (-35965296077436),
    (-58697141235678), (-52356455015931), (-44994993970806),
    39739902413904, (-89518980292929), (-46304184287988),
    (-50883729620526), (-24474882952476), (-38739313358361),
    (-35965296077436), (-58697141235678), (-52356455015931),
    (-44994993970806)]

theorem full_residual_row37_slice :
    (completeResidualFlat.drop 2479).take 67 = fullResidualRow37List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row37_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 37 j = fullResidualRow37 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2479 + j.val]! = fullResidualRow37 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow37List
    2479 67 j (fullResidualRow37 j) complete_residual_actual_toList full_residual_row37_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
