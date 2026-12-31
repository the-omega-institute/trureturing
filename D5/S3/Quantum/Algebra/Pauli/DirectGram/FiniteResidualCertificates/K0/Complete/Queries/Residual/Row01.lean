/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row01_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row01.full_residual_row01_query
   digest: Exact full_residual_row01_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow01 : Index → Int :=
  ![(-24352614138204), 7219794649839438051, 76088275549011,
    76088275549011, 113057914898907, (-53237364063356),
    (-3236390081100), (-3236390081100), 113057914898907,
    (-53237364063356), (-3236390081100), (-3236390081100),
    113057914898907, (-53237364063356), (-3236390081100),
    (-3236390081100), 113057914898907, (-53237364063356),
    (-3236390081100), (-3236390081100), (-22615558659144),
    (-22615558659144), (-22615558659144), 113057914898907,
    (-53237364063356), (-3236390081100), (-3236390081100),
    (-22615558659144), (-22615558659144), (-22615558659144),
    113057914898907, (-53237364063356), (-3236390081100),
    (-3236390081100), (-22615558659144), (-22615558659144),
    (-22615558659144), 113057914898907, (-53237364063356),
    (-3236390081100), (-3236390081100), (-22615558659144),
    (-22615558659144), (-22615558659144), (-22615558659144),
    (-22615558659144), (-22615558659144), 113057914898907,
    (-53237364063356), (-3236390081100), (-3236390081100),
    (-22615558659144), (-22615558659144), (-22615558659144),
    (-22615558659144), (-22615558659144), (-22615558659144),
    113057914898907, (-53237364063356), (-3236390081100),
    (-3236390081100), (-22615558659144), (-22615558659144),
    (-22615558659144), (-22615558659144), (-22615558659144),
    (-22615558659144)]

def fullResidualRow01List : List Int :=
  [(-24352614138204), 7219794649839438051, 76088275549011,
    76088275549011, 113057914898907, (-53237364063356),
    (-3236390081100), (-3236390081100), 113057914898907,
    (-53237364063356), (-3236390081100), (-3236390081100),
    113057914898907, (-53237364063356), (-3236390081100),
    (-3236390081100), 113057914898907, (-53237364063356),
    (-3236390081100), (-3236390081100), (-22615558659144),
    (-22615558659144), (-22615558659144), 113057914898907,
    (-53237364063356), (-3236390081100), (-3236390081100),
    (-22615558659144), (-22615558659144), (-22615558659144),
    113057914898907, (-53237364063356), (-3236390081100),
    (-3236390081100), (-22615558659144), (-22615558659144),
    (-22615558659144), 113057914898907, (-53237364063356),
    (-3236390081100), (-3236390081100), (-22615558659144),
    (-22615558659144), (-22615558659144), (-22615558659144),
    (-22615558659144), (-22615558659144), 113057914898907,
    (-53237364063356), (-3236390081100), (-3236390081100),
    (-22615558659144), (-22615558659144), (-22615558659144),
    (-22615558659144), (-22615558659144), (-22615558659144),
    113057914898907, (-53237364063356), (-3236390081100),
    (-3236390081100), (-22615558659144), (-22615558659144),
    (-22615558659144), (-22615558659144), (-22615558659144),
    (-22615558659144)]

theorem full_residual_row01_slice :
    (completeResidualFlat.drop 67).take 67 = fullResidualRow01List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row01_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 1 j = fullResidualRow01 j := by
  change IntegerResidualGenerated.K0.residualNumerators[67 + j.val]! = fullResidualRow01 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow01List
    67 67 j (fullResidualRow01 j) complete_residual_actual_toList full_residual_row01_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
