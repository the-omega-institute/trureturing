/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row64
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row64_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row64.full_residual_row64_query
   digest: Exact full_residual_row64_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow64 : Index → Int :=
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
    (-35006957487513), (-58697141235678), 7662139194996,
    42274445714523, 14883673819608, 14552062425945,
    (-6116349949578), (-709223697369), 41773456923693,
    (-19380238492329), (-14520291616017), (-53518000975263),
    (-1402740652203), 20854093981050, 1967521581927,
    59350010254326, 24771600569034, 36896379048639,
    16101893474403, (-20309011750368), (-42837808012758),
    (-3953330863922), (-33348618724113), 269308460124,
    (-41961129254451), 32102428341258, 835714091520,
    14327787621411, 7219784834919033201, (-67077811576578),
    (-76590526723194)]

def fullResidualRow64List : List Int :=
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
    (-35006957487513), (-58697141235678), 7662139194996,
    42274445714523, 14883673819608, 14552062425945,
    (-6116349949578), (-709223697369), 41773456923693,
    (-19380238492329), (-14520291616017), (-53518000975263),
    (-1402740652203), 20854093981050, 1967521581927,
    59350010254326, 24771600569034, 36896379048639,
    16101893474403, (-20309011750368), (-42837808012758),
    (-3953330863922), (-33348618724113), 269308460124,
    (-41961129254451), 32102428341258, 835714091520,
    14327787621411, 7219784834919033201, (-67077811576578),
    (-76590526723194)]

theorem full_residual_row64_slice :
    (completeResidualFlat.drop 4288).take 67 = fullResidualRow64List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row64_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 64 j = fullResidualRow64 j := by
  change IntegerResidualGenerated.K0.residualNumerators[4288 + j.val]! = fullResidualRow64 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow64List
    4288 67 j (fullResidualRow64 j) complete_residual_actual_toList full_residual_row64_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
