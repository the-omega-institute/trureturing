/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row02_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row02.full_residual_row02_query
   digest: Exact full_residual_row02_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow02 : Index → Int :=
  ![(-24352614138204), 76088275549011, 7219828811321672139,
    98330143592835, 45407645560233, 17619252667632,
    (-55165346684822), 715684780008, 45407645560233,
    17619252667632, (-55165346684822), 715684780008,
    45407645560233, 17619252667632, (-55165346684822),
    715684780008, 45407645560233, 17619252667632,
    (-55165346684822), 715684780008, (-42170082796908),
    (-42170082796908), (-42170082796908), 45407645560233,
    17619252667632, (-55165346684822), 715684780008,
    (-42170082796908), (-42170082796908), (-42170082796908),
    45407645560233, 17619252667632, (-55165346684822),
    715684780008, (-42170082796908), (-42170082796908),
    (-42170082796908), 45407645560233, 17619252667632,
    (-55165346684822), 715684780008, (-42170082796908),
    (-42170082796908), (-42170082796908), (-42170082796908),
    (-42170082796908), (-42170082796908), 45407645560233,
    17619252667632, (-55165346684822), 715684780008,
    (-42170082796908), (-42170082796908), (-42170082796908),
    (-42170082796908), (-42170082796908), (-42170082796908),
    45407645560233, 17619252667632, (-55165346684822),
    715684780008, (-42170082796908), (-42170082796908),
    (-42170082796908), (-42170082796908), (-42170082796908),
    (-42170082796908)]

def fullResidualRow02List : List Int :=
  [(-24352614138204), 76088275549011, 7219828811321672139,
    98330143592835, 45407645560233, 17619252667632,
    (-55165346684822), 715684780008, 45407645560233,
    17619252667632, (-55165346684822), 715684780008,
    45407645560233, 17619252667632, (-55165346684822),
    715684780008, 45407645560233, 17619252667632,
    (-55165346684822), 715684780008, (-42170082796908),
    (-42170082796908), (-42170082796908), 45407645560233,
    17619252667632, (-55165346684822), 715684780008,
    (-42170082796908), (-42170082796908), (-42170082796908),
    45407645560233, 17619252667632, (-55165346684822),
    715684780008, (-42170082796908), (-42170082796908),
    (-42170082796908), 45407645560233, 17619252667632,
    (-55165346684822), 715684780008, (-42170082796908),
    (-42170082796908), (-42170082796908), (-42170082796908),
    (-42170082796908), (-42170082796908), 45407645560233,
    17619252667632, (-55165346684822), 715684780008,
    (-42170082796908), (-42170082796908), (-42170082796908),
    (-42170082796908), (-42170082796908), (-42170082796908),
    45407645560233, 17619252667632, (-55165346684822),
    715684780008, (-42170082796908), (-42170082796908),
    (-42170082796908), (-42170082796908), (-42170082796908),
    (-42170082796908)]

theorem full_residual_row02_slice :
    (completeResidualFlat.drop 134).take 67 = fullResidualRow02List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row02_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 2 j = fullResidualRow02 j := by
  change IntegerResidualGenerated.K0.residualNumerators[134 + j.val]! = fullResidualRow02 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow02List
    134 67 j (fullResidualRow02 j) complete_residual_actual_toList full_residual_row02_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
