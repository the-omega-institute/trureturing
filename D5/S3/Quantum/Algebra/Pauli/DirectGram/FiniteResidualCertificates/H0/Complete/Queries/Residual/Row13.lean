/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row13
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row13_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row13.full_residual_row13_query
   digest: Exact full_residual_row13_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow13 : Index → Int :=
  ![(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, 10905733489053, 18304655977850,
    30623806255185, 23566976648787, 4340589251115,
    21763382441900, 30106280851647, 19891100330673,
    (-15686471922396), 1917213956684008125, 12667762948082,
    5345765271374, 818086452469, (-7014252929463),
    1415088362259, (-7225123040421), (-22116435405636),
    (-6719827462062), 7490908313538, 818086452469,
    (-7014252929463), 1415088362259, (-7225123040421),
    (-22116435405636), (-6719827462062), 7490908313538,
    818086452469, (-7014252929463), 1415088362259,
    (-7225123040421), (-22116435405636), (-6719827462062),
    7490908313538, 818086452469, (-7014252929463),
    1415088362259, (-7225123040421), (-22116435405636),
    (-6719827462062), 7490908313538, 4829077208670,
    4829077208670, 4829077208670, 818086452469,
    (-7014252929463), 1415088362259, (-7225123040421),
    (-22116435405636), (-6719827462062), 7490908313538,
    4829077208670, 4829077208670, 4829077208670,
    818086452469, (-7014252929463), 1415088362259,
    (-7225123040421), (-22116435405636), (-6719827462062),
    7490908313538, 4829077208670, 4829077208670,
    4829077208670]

def fullResidualRow13List : List Int :=
  [(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, 10905733489053, 18304655977850,
    30623806255185, 23566976648787, 4340589251115,
    21763382441900, 30106280851647, 19891100330673,
    (-15686471922396), 1917213956684008125, 12667762948082,
    5345765271374, 818086452469, (-7014252929463),
    1415088362259, (-7225123040421), (-22116435405636),
    (-6719827462062), 7490908313538, 818086452469,
    (-7014252929463), 1415088362259, (-7225123040421),
    (-22116435405636), (-6719827462062), 7490908313538,
    818086452469, (-7014252929463), 1415088362259,
    (-7225123040421), (-22116435405636), (-6719827462062),
    7490908313538, 818086452469, (-7014252929463),
    1415088362259, (-7225123040421), (-22116435405636),
    (-6719827462062), 7490908313538, 4829077208670,
    4829077208670, 4829077208670, 818086452469,
    (-7014252929463), 1415088362259, (-7225123040421),
    (-22116435405636), (-6719827462062), 7490908313538,
    4829077208670, 4829077208670, 4829077208670,
    818086452469, (-7014252929463), 1415088362259,
    (-7225123040421), (-22116435405636), (-6719827462062),
    7490908313538, 4829077208670, 4829077208670,
    4829077208670]

theorem full_residual_row13_slice :
    (completeResidualFlat.drop 871).take 67 = fullResidualRow13List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row13_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 13 j = fullResidualRow13 j := by
  change IntegerResidualGenerated.H0.residualNumerators[871 + j.val]! = fullResidualRow13 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow13List
    871 67 j (fullResidualRow13 j) complete_residual_actual_toList full_residual_row13_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
