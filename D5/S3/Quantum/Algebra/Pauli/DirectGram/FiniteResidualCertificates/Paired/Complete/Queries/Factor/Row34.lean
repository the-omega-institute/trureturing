/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row34
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row34.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row34_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow34 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, 3007275, 1356962,
    567037, 365612, 12289696,
    (-2802998), (-1808811), 1284760,
    (-1237475), (-257894), (-153207),
    4756235, (-490490), (-292825),
    (-4530019), (-6131981), (-1189843),
    (-704202), 13301990, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow34List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, 3007275, 1356962,
    567037, 365612, 12289696,
    (-2802998), (-1808811), 1284760,
    (-1237475), (-257894), (-153207),
    4756235, (-490490), (-292825),
    (-4530019), (-6131981), (-1189843),
    (-704202), 13301990, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row34_slice :
    (completeFactorFlat.drop 2278).take 67 = fullFactorRow34List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row34_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 34 j = fullFactorRow34 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2278 + j.val]! = fullFactorRow34 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow34List
    2278 67 j (fullFactorRow34 j) complete_factor_actual_toList full_factor_row34_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow34 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), (-2738212), (-2368052),
    (-1382021), (-981235), 1157484,
    458811, 162059, 101360,
    1761134, 240148, 78241,
    48373, 1421987, (-982024),
    (-554441), (-388840), 3661456,
    (-2183951), (-1596705), 1914265,
    (-941566), (-339908), (-213327),
    1356943, (-816596), (-522812),
    (-2186837), (-3244129), (-1075140),
    (-666243), 7319641, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow34List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), (-2738212), (-2368052),
    (-1382021), (-981235), 1157484,
    458811, 162059, 101360,
    1761134, 240148, 78241,
    48373, 1421987, (-982024),
    (-554441), (-388840), 3661456,
    (-2183951), (-1596705), 1914265,
    (-941566), (-339908), (-213327),
    1356943, (-816596), (-522812),
    (-2186837), (-3244129), (-1075140),
    (-666243), 7319641, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row34_slice :
    (completeFactorFlat.drop 2278).take 67 = fullFactorRow34List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row34_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 34 j = fullFactorRow34 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2278 + j.val]! = fullFactorRow34 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow34List
    2278 67 j (fullFactorRow34 j) complete_factor_actual_toList full_factor_row34_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
