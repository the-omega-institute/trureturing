/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H2/QueryData
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite residual_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H2/QueryData.residual_query
   digest: Exact residual_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H2

/- Actual H2 lookup cache. Every cached cell is tied to the original Array Int. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.H2Queries

abbrev Index := Fin 14

private theorem array_query {α : Type*} [Inhabited α]
    (xs : Array α) (i : Nat) (v : α) (h : xs.toList[i]? = some v) :
    xs[i]! = v := by
  have h' : xs[i]? = some v := by
    simpa only [Array.getElem?_toList] using h
  rw [getElem!_def, h']

local instance : NeZero IntegerResidualGenerated.H2.dimension := ⟨by decide⟩

private def gramRow00 : Index → Int :=
  ![6645039774903469940, 4599272118080108040, (-5674304222052526918),
    (-5674304222052526918), (-5674304222052526918), (-5674304222052526918),
    (-5674304222052526918), (-5674304222052526918), 0,
    0, 0, 0,
    2999746415483600640, (-2999746415483600640)]

private def gramRow01 : Index → Int :=
  ![4599272118080108040, 4058237078356992960, (-4316666548998124230),
    (-4316666548998124230), (-4316666548998124230), (-4316666548998124230),
    (-4316666548998124230), (-4316666548998124230), 0,
    0, 0, 0,
    3327163791049834164, (-3327163791049834164)]

private def gramRow02 : Index → Int :=
  ![(-5674304222052526918), (-4316666548998124230), 16615440936604301220,
    16236843362359400300, 16236843362359400300, (-5808608605324715080),
    (-5808608605324715080), (-5808608605324715080), 0,
    0, 0, 0,
    (-3279036203435861440), 3279036203435861440]

private def gramRow03 : Index → Int :=
  ![(-5674304222052526918), (-4316666548998124230), 16236843362359400300,
    16615440936604301220, 16236843362359400300, (-5808608605324715080),
    (-5808608605324715080), (-5808608605324715080), 0,
    0, 0, 0,
    (-3279036203435861440), 3279036203435861440]

private def gramRow04 : Index → Int :=
  ![(-5674304222052526918), (-4316666548998124230), 16236843362359400300,
    16236843362359400300, 16615440936604301220, (-5808608605324715080),
    (-5808608605324715080), (-5808608605324715080), 0,
    0, 0, 0,
    (-3279036203435861440), 3279036203435861440]

private def gramRow05 : Index → Int :=
  ![(-5674304222052526918), (-4316666548998124230), (-5808608605324715080),
    (-5808608605324715080), (-5808608605324715080), 16615440936604301220,
    16236843362359400300, 16236843362359400300, 0,
    0, 0, 0,
    (-3279036203435861440), 3279036203435861440]

private def gramRow06 : Index → Int :=
  ![(-5674304222052526918), (-4316666548998124230), (-5808608605324715080),
    (-5808608605324715080), (-5808608605324715080), 16236843362359400300,
    16615440936604301220, 16236843362359400300, 0,
    0, 0, 0,
    (-3279036203435861440), 3279036203435861440]

private def gramRow07 : Index → Int :=
  ![(-5674304222052526918), (-4316666548998124230), (-5808608605324715080),
    (-5808608605324715080), (-5808608605324715080), 16236843362359400300,
    16236843362359400300, 16615440936604301220, 0,
    0, 0, 0,
    (-3279036203435861440), 3279036203435861440]

private def gramRow08 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 12964907913889299225,
    (-12586310310739801350), (-12382468151689307100), 12382468151689307100,
    0, 0]

private def gramRow09 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-12586310310739801350),
    12964907913889299225, 12382468151689307100, (-12382468151689307100),
    0, 0]

private def gramRow10 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-12382468151689307100),
    12382468151689307100, 12964907913889299225, (-12586310310739801350),
    0, 0]

private def gramRow11 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 12382468151689307100,
    (-12382468151689307100), (-12586310310739801350), 12964907913889299225,
    0, 0]

private def gramRow12 : Index → Int :=
  ![2999746415483600640, 3327163791049834164, (-3279036203435861440),
    (-3279036203435861440), (-3279036203435861440), (-3279036203435861440),
    (-3279036203435861440), (-3279036203435861440), 0,
    0, 0, 0,
    6187430213436549220, (-5808832114430013240)]

private def gramRow13 : Index → Int :=
  ![(-2999746415483600640), (-3327163791049834164), 3279036203435861440,
    3279036203435861440, 3279036203435861440, 3279036203435861440,
    3279036203435861440, 3279036203435861440, 0,
    0, 0, 0,
    (-5808832114430013240), 6187430213436549220]

def gramValues : Index → Index → Int :=
  ![gramRow00, gramRow01, gramRow02, gramRow03, gramRow04,
    gramRow05, gramRow06, gramRow07, gramRow08, gramRow09,
    gramRow10, gramRow11, gramRow12, gramRow13]

private theorem gram_row00_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 0 j = gramRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row01_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 1 j = gramRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row02_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 2 j = gramRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row03_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 3 j = gramRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row04_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 4 j = gramRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row05_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 5 j = gramRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row06_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 6 j = gramRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row07_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 7 j = gramRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row08_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 8 j = gramRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row09_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 9 j = gramRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row10_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 10 j = gramRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row11_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 11 j = gramRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row12_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 12 j = gramRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row13_query (j : Index) :
    IntegerResidualGenerated.H2.gnum 13 j = gramRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

theorem gram_query (i j : Index) :
    IntegerResidualGenerated.H2.gnum i j = gramValues i j := by
  fin_cases i
  · exact gram_row00_query j
  · exact gram_row01_query j
  · exact gram_row02_query j
  · exact gram_row03_query j
  · exact gram_row04_query j
  · exact gram_row05_query j
  · exact gram_row06_query j
  · exact gram_row07_query j
  · exact gram_row08_query j
  · exact gram_row09_query j
  · exact gram_row10_query j
  · exact gram_row11_query j
  · exact gram_row12_query j
  · exact gram_row13_query j

private def factorRow00 : Index → Int :=
  ![20174964, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow01 : Index → Int :=
  ![13998128, 7227908, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow02 : Index → Int :=
  ![(-17270045), (-3225059), 26656930,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow03 : Index → Int :=
  ![(-17270045), (-3225059), 25822354,
    6618003, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow04 : Index → Int :=
  ![(-17270045), (-3225059), 25822354,
    3256379, 5761420, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow05 : Index → Int :=
  ![(-17270045), (-3225059), (-24958792),
    (-3147478), (-1836463), 8623886,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow06 : Index → Int :=
  ![(-17270045), (-3225059), (-24958792),
    (-3147478), (-1836463), 6044163,
    6151383, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow07 : Index → Int :=
  ![(-17270045), (-3225059), (-24958792),
    (-3147478), (-1836463), 6044163,
    2534758, 5604865, 0,
    0, 0, 0,
    0, 0]

private def factorRow08 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 28197369,
    0, 0, 0,
    0, 0]

private def factorRow09 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-27408386),
    6623594, 0, 0,
    0, 0]

private def factorRow10 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-26964493),
    3211931, 7595477, 0,
    0, 0]

private def factorRow11 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 26964493,
    (-3211931), (-4666465), 5992944,
    0, 0]

private def factorRow12 : Index → Int :=
  ![9129887, 10583755, (-357796),
    (-45121), (-26327), (-2163554),
    (-907336), (-585472), 0,
    0, 0, 0,
    13325984, 0]

private def factorRow13 : Index → Int :=
  ![(-9129887), (-10583755), 357796,
    45121, 26327, 2163554,
    907336, 585472, 0,
    0, 0, 0,
    (-11656518), 6458129]

def factorValues : Index → Index → Int :=
  ![factorRow00, factorRow01, factorRow02, factorRow03, factorRow04,
    factorRow05, factorRow06, factorRow07, factorRow08, factorRow09,
    factorRow10, factorRow11, factorRow12, factorRow13]

private theorem factor_row00_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 0 j = factorRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row01_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 1 j = factorRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row02_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 2 j = factorRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row03_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 3 j = factorRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row04_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 4 j = factorRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row05_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 5 j = factorRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row06_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 6 j = factorRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row07_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 7 j = factorRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row08_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 8 j = factorRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row09_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 9 j = factorRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row10_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 10 j = factorRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row11_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 11 j = factorRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row12_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 12 j = factorRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row13_query (j : Index) :
    IntegerResidualGenerated.H2.cnum 13 j = factorRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

theorem factor_query (i j : Index) :
    IntegerResidualGenerated.H2.cnum i j = factorValues i j := by
  fin_cases i
  · exact factor_row00_query j
  · exact factor_row01_query j
  · exact factor_row02_query j
  · exact factor_row03_query j
  · exact factor_row04_query j
  · exact factor_row05_query j
  · exact factor_row06_query j
  · exact factor_row07_query j
  · exact factor_row08_query j
  · exact factor_row09_query j
  · exact factor_row10_query j
  · exact factor_row11_query j
  · exact factor_row12_query j
  · exact factor_row13_query j

private def residualRow00 : Index → Int :=
  ![8142797993014237696, (-1698920459808), (-10932249279380),
    (-10932249279380), (-10932249279380), (-10932249279380),
    (-10932249279380), (-10932249279380), 0,
    0, 0, 0,
    (-16425886494732), 16425886494732]

private def residualRow01 : Index → Int :=
  ![(-1698920459808), 8142878874986904048, (-58166876211132),
    (-58166876211132), (-58166876211132), (-58166876211132),
    (-58166876211132), (-58166876211132), 0,
    0, 0, 0,
    8493277411476, (-8493277411476)]

private def residualRow02 : Index → Int :=
  ![(-10932249279380), (-58166876211132), 8142984718913493306,
    64821237509626, 64821237509626, 42782403850846,
    42782403850846, 42782403850846, 0,
    0, 0, 0,
    56609582861260, (-56609582861260)]

private def residualRow03 : Index → Int :=
  ![(-10932249279380), (-58166876211132), 64821237509626,
    8142880617271166481, (-9109585845191), 124652578266304,
    124652578266304, 124652578266304, 0,
    0, 0, 0,
    80703190053343, (-80703190053343)]

private def residualRow04 : Index → Int :=
  ![(-10932249279380), (-58166876211132), 64821237509626,
    (-9109585845191), 8142873288446495313, 100819990098916,
    100819990098916, 100819990098916, 0,
    0, 0, 0,
    89398417358107, (-89398417358107)]

private def residualRow05 : Index → Int :=
  ![(-10932249279380), (-58166876211132), 42782403850846,
    124652578266304, 100819990098916, 8142944605504892469,
    49558973486191, 49558973486191, 0,
    0, 0, 0,
    (-120367968589583), 120367968589583]

private def residualRow06 : Index → Int :=
  ![(-10932249279380), (-58166876211132), 42782403850846,
    124652578266304, 100819990098916, 49558973486191,
    8142867718591208031, 41713623474406, 0,
    0, 0, 0,
    (-110351075463629), 110351075463629]

private def residualRow07 : Index → Int :=
  ![(-10932249279380), (-58166876211132), 42782403850846,
    124652578266304, 100819990098916, 49558973486191,
    41713623474406, 8142892358037997131, 0,
    0, 0, 0,
    (-131031631925909), 131031631925909]

private def residualRow08 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 8142966153089435811,
    (-119534552814534), 56354775724533, (-56354775724533),
    0, 0]

private def residualRow09 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-119534552814534),
    8142949218642513132, (-58955560980888), 58955560980888,
    0, 0]

private def residualRow10 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 56354775724533,
    (-58955560980888), 8142674385217489689, 184504617003135,
    0, 0]

private def residualRow11 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-56354775724533),
    58955560980888, 184504617003135, 8142653817748914321,
    0, 0]

private def residualRow12 : Index → Int :=
  ![(-16425886494732), 8493277411476, 56609582861260,
    80703190053343, 89398417358107, (-120367968589583),
    (-110351075463629), (-131031631925909), 0,
    0, 0, 0,
    8142850888555443632, (-20323031359488)]

private def residualRow13 : Index → Int :=
  ![16425886494732, (-8493277411476), (-56609582861260),
    (-80703190053343), (-89398417358107), 120367968589583,
    110351075463629, 131031631925909, 0,
    0, 0, 0,
    (-20323031359488), 8142911986721059691]

def residualValues : Index → Index → Int :=
  ![residualRow00, residualRow01, residualRow02, residualRow03, residualRow04,
    residualRow05, residualRow06, residualRow07, residualRow08, residualRow09,
    residualRow10, residualRow11, residualRow12, residualRow13]

private theorem residual_row00_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 0 j = residualRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row01_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 1 j = residualRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row02_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 2 j = residualRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row03_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 3 j = residualRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row04_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 4 j = residualRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row05_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 5 j = residualRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row06_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 6 j = residualRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row07_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 7 j = residualRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row08_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 8 j = residualRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row09_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 9 j = residualRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row10_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 10 j = residualRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row11_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 11 j = residualRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row12_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 12 j = residualRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row13_query (j : Index) :
    IntegerResidualGenerated.H2.rnum 13 j = residualRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

theorem residual_query (i j : Index) :
    IntegerResidualGenerated.H2.rnum i j = residualValues i j := by
  fin_cases i
  · exact residual_row00_query j
  · exact residual_row01_query j
  · exact residual_row02_query j
  · exact residual_row03_query j
  · exact residual_row04_query j
  · exact residual_row05_query j
  · exact residual_row06_query j
  · exact residual_row07_query j
  · exact residual_row08_query j
  · exact residual_row09_query j
  · exact residual_row10_query j
  · exact residual_row11_query j
  · exact residual_row12_query j
  · exact residual_row13_query j

end PauliDirectGramDraft.FiniteResidualCertificates.H2Queries
