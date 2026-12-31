/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row30
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row30_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row30.full_residual_row30_query
   digest: Exact full_residual_row30_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow30 : Index → Int :=
  ![(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 105188282911404, (-9843152101893),
    (-4712196606480), (-19200844282653), 56198996944695,
    14162766397659, 12781486647072, 9419527151892,
    96096913717068, (-42396249405906), (-40713103726416),
    (-46474143251085), 78459963759738, (-29765814178023),
    14147956930140, (-2304808331364), (-53125339181112),
    (-62181093235239), (-21450917130291), 43695493304463,
    (-73187651613285), (-13542320027907), (-27902101975803),
    (-67406764932639), (-63316712989728), (-18814653118206),
    7219805154522515775, (-58266520759469), (-14698757272331),
    (-29138931392582), (-56680538785013), (-56721041711543),
    (-16336649414657), 68231145736710, (-36950937774300),
    (-32466130303068), (-58233839469399), (-45268116270300),
    (-26220968899884), (-43001266383306), (-28454782818726),
    14680552364577, 5911644227137, 68231145736710,
    (-36950937774300), (-32466130303068), (-58233839469399),
    (-45268116270300), (-26220968899884), (-43001266383306),
    (-28454782818726), 14680552364577, 5911644227137,
    68231145736710, (-36950937774300), (-32466130303068),
    (-58233839469399), (-45268116270300), (-26220968899884),
    (-43001266383306), (-28454782818726), 14680552364577,
    5911644227137]

def fullResidualRow30List : List Int :=
  [(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 105188282911404, (-9843152101893),
    (-4712196606480), (-19200844282653), 56198996944695,
    14162766397659, 12781486647072, 9419527151892,
    96096913717068, (-42396249405906), (-40713103726416),
    (-46474143251085), 78459963759738, (-29765814178023),
    14147956930140, (-2304808331364), (-53125339181112),
    (-62181093235239), (-21450917130291), 43695493304463,
    (-73187651613285), (-13542320027907), (-27902101975803),
    (-67406764932639), (-63316712989728), (-18814653118206),
    7219805154522515775, (-58266520759469), (-14698757272331),
    (-29138931392582), (-56680538785013), (-56721041711543),
    (-16336649414657), 68231145736710, (-36950937774300),
    (-32466130303068), (-58233839469399), (-45268116270300),
    (-26220968899884), (-43001266383306), (-28454782818726),
    14680552364577, 5911644227137, 68231145736710,
    (-36950937774300), (-32466130303068), (-58233839469399),
    (-45268116270300), (-26220968899884), (-43001266383306),
    (-28454782818726), 14680552364577, 5911644227137,
    68231145736710, (-36950937774300), (-32466130303068),
    (-58233839469399), (-45268116270300), (-26220968899884),
    (-43001266383306), (-28454782818726), 14680552364577,
    5911644227137]

theorem full_residual_row30_slice :
    (completeResidualFlat.drop 2010).take 67 = fullResidualRow30List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row30_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 30 j = fullResidualRow30 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2010 + j.val]! = fullResidualRow30 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow30List
    2010 67 j (fullResidualRow30 j) complete_residual_actual_toList full_residual_row30_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
