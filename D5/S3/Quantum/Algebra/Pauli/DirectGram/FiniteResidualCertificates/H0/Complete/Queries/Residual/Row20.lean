/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row20
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row20_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row20.full_residual_row20_query
   digest: Exact full_residual_row20_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow20 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 16750933625151, (-27568977048678),
    (-14510991974115), (-31454894239548), 8952282052545,
    (-33616955407035), (-12071511919467), (-25037572957683),
    59293449618, (-22116435405636), (-8042186176596),
    (-27503363769024), 15850466493873, (-12035500125714),
    (-23371886632302), (-15797196112191), 1917183691584142839,
    (-27296650413505), (-23201836918876), 17845195884633,
    9983299281384, (-641042608206), 6736640171547,
    (-60661026184), 1242599318532, 5337412813161,
    17845195884633, 9983299281384, (-641042608206),
    6736640171547, (-60661026184), 1242599318532,
    5337412813161, 35785062337024, (-11832902566914),
    (-19735827484230), (-9568847313597), (-8601875574357),
    (-24416664407421), (-20321850912792), 23572443983166,
    (-1757238947607), (-1757238947607), 35785062337024,
    (-11832902566914), (-19735827484230), (-9568847313597),
    (-8601875574357), (-24416664407421), (-20321850912792),
    23572443983166, (-1757238947607), (-1757238947607),
    35785062337024, (-11832902566914), (-19735827484230),
    (-9568847313597), (-8601875574357), (-24416664407421),
    (-20321850912792), 23572443983166, (-1757238947607),
    (-1757238947607)]

def fullResidualRow20List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 16750933625151, (-27568977048678),
    (-14510991974115), (-31454894239548), 8952282052545,
    (-33616955407035), (-12071511919467), (-25037572957683),
    59293449618, (-22116435405636), (-8042186176596),
    (-27503363769024), 15850466493873, (-12035500125714),
    (-23371886632302), (-15797196112191), 1917183691584142839,
    (-27296650413505), (-23201836918876), 17845195884633,
    9983299281384, (-641042608206), 6736640171547,
    (-60661026184), 1242599318532, 5337412813161,
    17845195884633, 9983299281384, (-641042608206),
    6736640171547, (-60661026184), 1242599318532,
    5337412813161, 35785062337024, (-11832902566914),
    (-19735827484230), (-9568847313597), (-8601875574357),
    (-24416664407421), (-20321850912792), 23572443983166,
    (-1757238947607), (-1757238947607), 35785062337024,
    (-11832902566914), (-19735827484230), (-9568847313597),
    (-8601875574357), (-24416664407421), (-20321850912792),
    23572443983166, (-1757238947607), (-1757238947607),
    35785062337024, (-11832902566914), (-19735827484230),
    (-9568847313597), (-8601875574357), (-24416664407421),
    (-20321850912792), 23572443983166, (-1757238947607),
    (-1757238947607)]

theorem full_residual_row20_slice :
    (completeResidualFlat.drop 1340).take 67 = fullResidualRow20List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row20_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 20 j = fullResidualRow20 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1340 + j.val]! = fullResidualRow20 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow20List
    1340 67 j (fullResidualRow20 j) complete_residual_actual_toList full_residual_row20_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
