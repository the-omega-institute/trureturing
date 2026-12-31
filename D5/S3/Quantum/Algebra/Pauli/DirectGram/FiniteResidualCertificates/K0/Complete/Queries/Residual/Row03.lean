/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row03
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row03_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row03.full_residual_row03_query
   digest: Exact full_residual_row03_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow03 : Index → Int :=
  ![(-24352614138204), 76088275549011, 98330143592835,
    7219857072054554235, 112730873621553, (-24282865869768),
    (-26563722116382), (-68053060236656), 112730873621553,
    (-24282865869768), (-26563722116382), (-68053060236656),
    112730873621553, (-24282865869768), (-26563722116382),
    (-68053060236656), 112730873621553, (-24282865869768),
    (-26563722116382), (-68053060236656), (-5260870475388),
    (-5260870475388), (-5260870475388), 112730873621553,
    (-24282865869768), (-26563722116382), (-68053060236656),
    (-5260870475388), (-5260870475388), (-5260870475388),
    112730873621553, (-24282865869768), (-26563722116382),
    (-68053060236656), (-5260870475388), (-5260870475388),
    (-5260870475388), 112730873621553, (-24282865869768),
    (-26563722116382), (-68053060236656), (-5260870475388),
    (-5260870475388), (-5260870475388), (-5260870475388),
    (-5260870475388), (-5260870475388), 112730873621553,
    (-24282865869768), (-26563722116382), (-68053060236656),
    (-5260870475388), (-5260870475388), (-5260870475388),
    (-5260870475388), (-5260870475388), (-5260870475388),
    112730873621553, (-24282865869768), (-26563722116382),
    (-68053060236656), (-5260870475388), (-5260870475388),
    (-5260870475388), (-5260870475388), (-5260870475388),
    (-5260870475388)]

def fullResidualRow03List : List Int :=
  [(-24352614138204), 76088275549011, 98330143592835,
    7219857072054554235, 112730873621553, (-24282865869768),
    (-26563722116382), (-68053060236656), 112730873621553,
    (-24282865869768), (-26563722116382), (-68053060236656),
    112730873621553, (-24282865869768), (-26563722116382),
    (-68053060236656), 112730873621553, (-24282865869768),
    (-26563722116382), (-68053060236656), (-5260870475388),
    (-5260870475388), (-5260870475388), 112730873621553,
    (-24282865869768), (-26563722116382), (-68053060236656),
    (-5260870475388), (-5260870475388), (-5260870475388),
    112730873621553, (-24282865869768), (-26563722116382),
    (-68053060236656), (-5260870475388), (-5260870475388),
    (-5260870475388), 112730873621553, (-24282865869768),
    (-26563722116382), (-68053060236656), (-5260870475388),
    (-5260870475388), (-5260870475388), (-5260870475388),
    (-5260870475388), (-5260870475388), 112730873621553,
    (-24282865869768), (-26563722116382), (-68053060236656),
    (-5260870475388), (-5260870475388), (-5260870475388),
    (-5260870475388), (-5260870475388), (-5260870475388),
    112730873621553, (-24282865869768), (-26563722116382),
    (-68053060236656), (-5260870475388), (-5260870475388),
    (-5260870475388), (-5260870475388), (-5260870475388),
    (-5260870475388)]

theorem full_residual_row03_slice :
    (completeResidualFlat.drop 201).take 67 = fullResidualRow03List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row03_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 3 j = fullResidualRow03 j := by
  change IntegerResidualGenerated.K0.residualNumerators[201 + j.val]! = fullResidualRow03 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow03List
    201 67 j (fullResidualRow03 j) complete_residual_actual_toList full_residual_row03_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
