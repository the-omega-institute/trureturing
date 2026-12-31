/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row44
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row44_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row44.full_residual_row44_query
   digest: Exact full_residual_row44_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow44 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-24836748079385), (-14509718486109),
    (-2702256249627), (-25279959254319), 26432711725266,
    36034583848659, 31543812844929, (-5763245653143),
    12240565462719, 31844971012140, 19519381766313,
    (-7170198555069), (-15388827149619), (-14379871092642),
    (-28454782818726), 29302462972233, 39950790653565,
    26397146899530, (-32375833953804), (-16249445750538),
    (-35006957487513), (-31711834676819), (-28707438189474),
    35020061346699, (-3969246993624), 55204460140302,
    (-8150354713611), 7726958540928, 7219725832399936878,
    (-33253998125700), (-32127309230412), (-48637665459999),
    7010598000384, 54649620361314, 19153902417507,
    67917332225457, (-4251850792101), 23738241679317,
    41773456923693, (-6307178928039), (-5180490032751),
    (-48637665459999), 7010598000384, 54649620361314,
    19153902417507, 67917332225457, (-4251850792101),
    23738241679317, 41773456923693, (-6307178928039),
    (-5180490032751)]

def fullResidualRow44List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), (-58560064912404), 6317062247367,
    (-22953002119902), (-35486058762657), (-11648427461451),
    24094229887764, 6677682688944, (-11180794034979),
    (-28129407595839), (-296784083835), (-24566419231758),
    (-19611561219588), (-24836748079385), (-14509718486109),
    (-2702256249627), (-25279959254319), 26432711725266,
    36034583848659, 31543812844929, (-5763245653143),
    12240565462719, 31844971012140, 19519381766313,
    (-7170198555069), (-15388827149619), (-14379871092642),
    (-28454782818726), 29302462972233, 39950790653565,
    26397146899530, (-32375833953804), (-16249445750538),
    (-35006957487513), (-31711834676819), (-28707438189474),
    35020061346699, (-3969246993624), 55204460140302,
    (-8150354713611), 7726958540928, 7219725832399936878,
    (-33253998125700), (-32127309230412), (-48637665459999),
    7010598000384, 54649620361314, 19153902417507,
    67917332225457, (-4251850792101), 23738241679317,
    41773456923693, (-6307178928039), (-5180490032751),
    (-48637665459999), 7010598000384, 54649620361314,
    19153902417507, 67917332225457, (-4251850792101),
    23738241679317, 41773456923693, (-6307178928039),
    (-5180490032751)]

theorem full_residual_row44_slice :
    (completeResidualFlat.drop 2948).take 67 = fullResidualRow44List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row44_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 44 j = fullResidualRow44 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2948 + j.val]! = fullResidualRow44 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow44List
    2948 67 j (fullResidualRow44 j) complete_residual_actual_toList full_residual_row44_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
