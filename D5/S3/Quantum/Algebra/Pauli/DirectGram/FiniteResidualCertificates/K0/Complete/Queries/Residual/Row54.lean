/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row54
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row54_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row54.full_residual_row54_query
   digest: Exact full_residual_row54_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow54 : Index → Int :=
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
    (-19380238492329), (-14520291616017), (-23219923234673),
    (-31626255237687), 20572255926387, (-6754996405674),
    9756443951001, (-18378859814766), (-19844524272177),
    7219799450858527137, (-48732390042897), (-51293864426475),
    (-12499532114652), (-42602794023537), (-8388369194040),
    (-32028447356136), 33748189812216, (-6586552105749),
    (-2560626186624), 16101893474403, (-22026097582731),
    (-24587571966309)]

def fullResidualRow54List : List Int :=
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
    (-19380238492329), (-14520291616017), (-23219923234673),
    (-31626255237687), 20572255926387, (-6754996405674),
    9756443951001, (-18378859814766), (-19844524272177),
    7219799450858527137, (-48732390042897), (-51293864426475),
    (-12499532114652), (-42602794023537), (-8388369194040),
    (-32028447356136), 33748189812216, (-6586552105749),
    (-2560626186624), 16101893474403, (-22026097582731),
    (-24587571966309)]

theorem full_residual_row54_slice :
    (completeResidualFlat.drop 3618).take 67 = fullResidualRow54List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row54_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 54 j = fullResidualRow54 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3618 + j.val]! = fullResidualRow54 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow54List
    3618 67 j (fullResidualRow54 j) complete_residual_actual_toList full_residual_row54_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
