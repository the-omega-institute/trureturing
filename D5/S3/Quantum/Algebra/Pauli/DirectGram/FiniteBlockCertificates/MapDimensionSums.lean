/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/MapDimensionSums
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_sum consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/MapDimensionSums.holo_dimension_sum
   digest: Exact holo_dimension_sum prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverFromRows

/-! Source-only exact dimension composition. The remaining code dependencies
and this module require kernel acceptance; no cardinal premise is assumed. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteBlockCertificates.MapDimensionSums

open Quartic Quartic.Generated DirectBlockAssembly

def holoDimensionTable : Array (Array Nat) := #[
  #[67, 20, 20, 14, 20, 14, 14, 9, 20, 14, 14, 9, 14, 9, 9, 3],
  #[20, 20, 14, 14, 14, 14, 9, 9, 14, 14, 9, 9, 9, 9, 3, 3],
  #[20, 14, 20, 14, 14, 9, 14, 9, 14, 9, 14, 9, 9, 3, 9, 3],
  #[14, 14, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 3, 3, 3, 3],
  #[20, 14, 14, 9, 20, 14, 14, 9, 14, 9, 9, 3, 14, 9, 9, 3],
  #[14, 14, 9, 9, 14, 14, 9, 9, 9, 9, 3, 3, 9, 9, 3, 3],
  #[14, 9, 14, 9, 14, 9, 14, 9, 9, 3, 9, 3, 9, 3, 9, 3],
  #[9, 9, 9, 9, 9, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3],
  #[20, 14, 14, 9, 14, 9, 9, 3, 20, 14, 14, 9, 14, 9, 9, 3],
  #[14, 14, 9, 9, 9, 9, 3, 3, 14, 14, 9, 9, 9, 9, 3, 3],
  #[14, 9, 14, 9, 9, 3, 9, 3, 14, 9, 14, 9, 9, 3, 9, 3],
  #[9, 9, 9, 9, 3, 3, 3, 3, 9, 9, 9, 9, 3, 3, 3, 3],
  #[14, 9, 9, 3, 14, 9, 9, 3, 14, 9, 9, 3, 14, 9, 9, 3],
  #[9, 9, 3, 3, 9, 9, 3, 3, 9, 9, 3, 3, 9, 9, 3, 3],
  #[9, 3, 9, 3, 9, 3, 9, 3, 9, 3, 9, 3, 9, 3, 9, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
]

def holoDimension (k : Fin 256) : Nat :=
  (holoDimensionTable[k.val / 16]!)[k.val % 16]!

theorem holo_dimension_matches (k : Fin 256) :
    ((holoCoordinates directData).gram k.val).dimension = holoDimension k := by
  fin_cases k
  · exact Codes000Data.holo_dimension_code000
  · exact Codes000Data.holo_dimension_code001
  · exact Codes000Data.holo_dimension_code002
  · exact Codes000Data.holo_dimension_code003
  · exact Codes000Data.holo_dimension_code004
  · exact Codes000Data.holo_dimension_code005
  · exact Codes000Data.holo_dimension_code006
  · exact Codes000Data.holo_dimension_code007
  · exact Codes000Data.holo_dimension_code008
  · exact Codes000Data.holo_dimension_code009
  · exact Codes000Data.holo_dimension_code010
  · exact Codes000Data.holo_dimension_code011
  · exact Codes000Data.holo_dimension_code012
  · exact Codes000Data.holo_dimension_code013
  · exact Codes000Data.holo_dimension_code014
  · exact Codes000Data.holo_dimension_code015
  · exact Codes016Data.holo_dimension_code016
  · exact Codes016Data.holo_dimension_code017
  · exact Codes016Data.holo_dimension_code018
  · exact Codes016Data.holo_dimension_code019
  · exact Codes016Data.holo_dimension_code020
  · exact Codes016Data.holo_dimension_code021
  · exact Codes016Data.holo_dimension_code022
  · exact Codes016Data.holo_dimension_code023
  · exact Codes016Data.holo_dimension_code024
  · exact Codes016Data.holo_dimension_code025
  · exact Codes016Data.holo_dimension_code026
  · exact Codes016Data.holo_dimension_code027
  · exact Codes016Data.holo_dimension_code028
  · exact Codes016Data.holo_dimension_code029
  · exact Codes016Data.holo_dimension_code030
  · exact Codes016Data.holo_dimension_code031
  · exact Codes032Data.holo_dimension_code032
  · exact Codes032Data.holo_dimension_code033
  · exact Codes032Data.holo_dimension_code034
  · exact Codes032Data.holo_dimension_code035
  · exact Codes032Data.holo_dimension_code036
  · exact Codes032Data.holo_dimension_code037
  · exact Codes032Data.holo_dimension_code038
  · exact Codes032Data.holo_dimension_code039
  · exact Codes032Data.holo_dimension_code040
  · exact Codes032Data.holo_dimension_code041
  · exact Codes032Data.holo_dimension_code042
  · exact Codes032Data.holo_dimension_code043
  · exact Codes032Data.holo_dimension_code044
  · exact Codes032Data.holo_dimension_code045
  · exact Codes032Data.holo_dimension_code046
  · exact Codes032Data.holo_dimension_code047
  · exact Codes048Data.holo_dimension_code048
  · exact Codes048Data.holo_dimension_code049
  · exact Codes048Data.holo_dimension_code050
  · exact Codes048Data.holo_dimension_code051
  · exact Codes048Data.holo_dimension_code052
  · exact Codes048Data.holo_dimension_code053
  · exact Codes048Data.holo_dimension_code054
  · exact Codes048Data.holo_dimension_code055
  · exact Codes048Data.holo_dimension_code056
  · exact Codes048Data.holo_dimension_code057
  · exact Codes048Data.holo_dimension_code058
  · exact Codes048Data.holo_dimension_code059
  · exact Codes048Data.holo_dimension_code060
  · exact Codes048Data.holo_dimension_code061
  · exact Codes048Data.holo_dimension_code062
  · exact Codes048Data.holo_dimension_code063
  · exact Codes064Data.holo_dimension_code064
  · exact Codes064Data.holo_dimension_code065
  · exact Codes064Data.holo_dimension_code066
  · exact Codes064Data.holo_dimension_code067
  · exact Codes064Data.holo_dimension_code068
  · exact Codes064Data.holo_dimension_code069
  · exact Codes064Data.holo_dimension_code070
  · exact Codes064Data.holo_dimension_code071
  · exact Codes064Data.holo_dimension_code072
  · exact Codes064Data.holo_dimension_code073
  · exact Codes064Data.holo_dimension_code074
  · exact Codes064Data.holo_dimension_code075
  · exact Codes064Data.holo_dimension_code076
  · exact Codes064Data.holo_dimension_code077
  · exact Codes064Data.holo_dimension_code078
  · exact Codes064Data.holo_dimension_code079
  · exact Codes080Data.holo_dimension_code080
  · exact Codes080Data.holo_dimension_code081
  · exact Codes080Data.holo_dimension_code082
  · exact Codes080Data.holo_dimension_code083
  · exact Codes080Data.holo_dimension_code084
  · exact Codes080Data.holo_dimension_code085
  · exact Codes080Data.holo_dimension_code086
  · exact Codes080Data.holo_dimension_code087
  · exact Codes080Data.holo_dimension_code088
  · exact Codes080Data.holo_dimension_code089
  · exact Codes080Data.holo_dimension_code090
  · exact Codes080Data.holo_dimension_code091
  · exact Codes080Data.holo_dimension_code092
  · exact Codes080Data.holo_dimension_code093
  · exact Codes080Data.holo_dimension_code094
  · exact Codes080Data.holo_dimension_code095
  · exact Codes096Data.holo_dimension_code096
  · exact Codes096Data.holo_dimension_code097
  · exact Codes096Data.holo_dimension_code098
  · exact Codes096Data.holo_dimension_code099
  · exact Codes096Data.holo_dimension_code100
  · exact Codes096Data.holo_dimension_code101
  · exact Codes096Data.holo_dimension_code102
  · exact Codes096Data.holo_dimension_code103
  · exact Codes096Data.holo_dimension_code104
  · exact Codes096Data.holo_dimension_code105
  · exact Codes096Data.holo_dimension_code106
  · exact Codes096Data.holo_dimension_code107
  · exact Codes096Data.holo_dimension_code108
  · exact Codes096Data.holo_dimension_code109
  · exact Codes096Data.holo_dimension_code110
  · exact Codes096Data.holo_dimension_code111
  · exact Codes112Data.holo_dimension_code112
  · exact Codes112Data.holo_dimension_code113
  · exact Codes112Data.holo_dimension_code114
  · exact Codes112Data.holo_dimension_code115
  · exact Codes112Data.holo_dimension_code116
  · exact Codes112Data.holo_dimension_code117
  · exact Codes112Data.holo_dimension_code118
  · exact Codes112Data.holo_dimension_code119
  · exact Codes112Data.holo_dimension_code120
  · exact Codes112Data.holo_dimension_code121
  · exact Codes112Data.holo_dimension_code122
  · exact Codes112Data.holo_dimension_code123
  · exact Codes112Data.holo_dimension_code124
  · exact Codes112Data.holo_dimension_code125
  · exact Codes112Data.holo_dimension_code126
  · exact Codes112Data.holo_dimension_code127
  · exact Codes128Data.holo_dimension_code128
  · exact Codes128Data.holo_dimension_code129
  · exact Codes128Data.holo_dimension_code130
  · exact Codes128Data.holo_dimension_code131
  · exact Codes128Data.holo_dimension_code132
  · exact Codes128Data.holo_dimension_code133
  · exact Codes128Data.holo_dimension_code134
  · exact Codes128Data.holo_dimension_code135
  · exact Codes128Data.holo_dimension_code136
  · exact Codes128Data.holo_dimension_code137
  · exact Codes128Data.holo_dimension_code138
  · exact Codes128Data.holo_dimension_code139
  · exact Codes128Data.holo_dimension_code140
  · exact Codes128Data.holo_dimension_code141
  · exact Codes128Data.holo_dimension_code142
  · exact Codes128Data.holo_dimension_code143
  · exact Codes144Data.holo_dimension_code144
  · exact Codes144Data.holo_dimension_code145
  · exact Codes144Data.holo_dimension_code146
  · exact Codes144Data.holo_dimension_code147
  · exact Codes144Data.holo_dimension_code148
  · exact Codes144Data.holo_dimension_code149
  · exact Codes144Data.holo_dimension_code150
  · exact Codes144Data.holo_dimension_code151
  · exact Codes144Data.holo_dimension_code152
  · exact Codes144Data.holo_dimension_code153
  · exact Codes144Data.holo_dimension_code154
  · exact Codes144Data.holo_dimension_code155
  · exact Codes144Data.holo_dimension_code156
  · exact Codes144Data.holo_dimension_code157
  · exact Codes144Data.holo_dimension_code158
  · exact Codes144Data.holo_dimension_code159
  · exact Codes160Data.holo_dimension_code160
  · exact Codes160Data.holo_dimension_code161
  · exact Codes160Data.holo_dimension_code162
  · exact Codes160Data.holo_dimension_code163
  · exact Codes160Data.holo_dimension_code164
  · exact Codes160Data.holo_dimension_code165
  · exact Codes160Data.holo_dimension_code166
  · exact Codes160Data.holo_dimension_code167
  · exact Codes160Data.holo_dimension_code168
  · exact Codes160Data.holo_dimension_code169
  · exact Codes160Data.holo_dimension_code170
  · exact Codes160Data.holo_dimension_code171
  · exact Codes160Data.holo_dimension_code172
  · exact Codes160Data.holo_dimension_code173
  · exact Codes160Data.holo_dimension_code174
  · exact Codes160Data.holo_dimension_code175
  · exact Codes176Data.holo_dimension_code176
  · exact Codes176Data.holo_dimension_code177
  · exact Codes176Data.holo_dimension_code178
  · exact Codes176Data.holo_dimension_code179
  · exact Codes176Data.holo_dimension_code180
  · exact Codes176Data.holo_dimension_code181
  · exact Codes176Data.holo_dimension_code182
  · exact Codes176Data.holo_dimension_code183
  · exact Codes176Data.holo_dimension_code184
  · exact Codes176Data.holo_dimension_code185
  · exact Codes176Data.holo_dimension_code186
  · exact Codes176Data.holo_dimension_code187
  · exact Codes176Data.holo_dimension_code188
  · exact Codes176Data.holo_dimension_code189
  · exact Codes176Data.holo_dimension_code190
  · exact Codes176Data.holo_dimension_code191
  · exact Codes192Data.holo_dimension_code192
  · exact Codes192Data.holo_dimension_code193
  · exact Codes192Data.holo_dimension_code194
  · exact Codes192Data.holo_dimension_code195
  · exact Codes192Data.holo_dimension_code196
  · exact Codes192Data.holo_dimension_code197
  · exact Codes192Data.holo_dimension_code198
  · exact Codes192Data.holo_dimension_code199
  · exact Codes192Data.holo_dimension_code200
  · exact Codes192Data.holo_dimension_code201
  · exact Codes192Data.holo_dimension_code202
  · exact Codes192Data.holo_dimension_code203
  · exact Codes192Data.holo_dimension_code204
  · exact Codes192Data.holo_dimension_code205
  · exact Codes192Data.holo_dimension_code206
  · exact Codes192Data.holo_dimension_code207
  · exact Codes208Data.holo_dimension_code208
  · exact Codes208Data.holo_dimension_code209
  · exact Codes208Data.holo_dimension_code210
  · exact Codes208Data.holo_dimension_code211
  · exact Codes208Data.holo_dimension_code212
  · exact Codes208Data.holo_dimension_code213
  · exact Codes208Data.holo_dimension_code214
  · exact Codes208Data.holo_dimension_code215
  · exact Codes208Data.holo_dimension_code216
  · exact Codes208Data.holo_dimension_code217
  · exact Codes208Data.holo_dimension_code218
  · exact Codes208Data.holo_dimension_code219
  · exact Codes208Data.holo_dimension_code220
  · exact Codes208Data.holo_dimension_code221
  · exact Codes208Data.holo_dimension_code222
  · exact Codes208Data.holo_dimension_code223
  · exact Codes224Data.holo_dimension_code224
  · exact Codes224Data.holo_dimension_code225
  · exact Codes224Data.holo_dimension_code226
  · exact Codes224Data.holo_dimension_code227
  · exact Codes224Data.holo_dimension_code228
  · exact Codes224Data.holo_dimension_code229
  · exact Codes224Data.holo_dimension_code230
  · exact Codes224Data.holo_dimension_code231
  · exact Codes224Data.holo_dimension_code232
  · exact Codes224Data.holo_dimension_code233
  · exact Codes224Data.holo_dimension_code234
  · exact Codes224Data.holo_dimension_code235
  · exact Codes224Data.holo_dimension_code236
  · exact Codes224Data.holo_dimension_code237
  · exact Codes224Data.holo_dimension_code238
  · exact Codes224Data.holo_dimension_code239
  · exact Codes240Data.holo_dimension_code240
  · exact Codes240Data.holo_dimension_code241
  · exact Codes240Data.holo_dimension_code242
  · exact Codes240Data.holo_dimension_code243
  · exact Codes240Data.holo_dimension_code244
  · exact Codes240Data.holo_dimension_code245
  · exact Codes240Data.holo_dimension_code246
  · exact Codes240Data.holo_dimension_code247
  · exact Codes240Data.holo_dimension_code248
  · exact Codes240Data.holo_dimension_code249
  · exact Codes240Data.holo_dimension_code250
  · exact Codes240Data.holo_dimension_code251
  · exact Codes240Data.holo_dimension_code252
  · exact Codes240Data.holo_dimension_code253
  · exact Codes240Data.holo_dimension_code254
  · exact Codes240Data.holo_dimension_code255

theorem holo_dimension_block000 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (0,b))) = 270 := by
  decide +kernel

theorem holo_dimension_block001 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (1,b))) = 184 := by
  decide +kernel

theorem holo_dimension_block002 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (2,b))) = 184 := by
  decide +kernel

theorem holo_dimension_block003 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (3,b))) = 140 := by
  decide +kernel

theorem holo_dimension_block004 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (4,b))) = 184 := by
  decide +kernel

theorem holo_dimension_block005 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (5,b))) = 140 := by
  decide +kernel

theorem holo_dimension_block006 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (6,b))) = 140 := by
  decide +kernel

theorem holo_dimension_block007 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (7,b))) = 96 := by
  decide +kernel

theorem holo_dimension_block008 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (8,b))) = 184 := by
  decide +kernel

theorem holo_dimension_block009 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (9,b))) = 140 := by
  decide +kernel

theorem holo_dimension_block010 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (10,b))) = 140 := by
  decide +kernel

theorem holo_dimension_block011 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (11,b))) = 96 := by
  decide +kernel

theorem holo_dimension_block012 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (12,b))) = 140 := by
  decide +kernel

theorem holo_dimension_block013 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (13,b))) = 96 := by
  decide +kernel

theorem holo_dimension_block014 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (14,b))) = 96 := by
  decide +kernel

theorem holo_dimension_block015 :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (15,b))) = 48 := by
  decide +kernel

def holoSubtotal (a : Fin 16) : Nat := #[270, 184, 184, 140, 184, 140, 140, 96, 184, 140, 140, 96, 140, 96, 96, 48][a.val]!

theorem holo_subtotal_matches (a : Fin 16) :
    (∑ b : Fin 16, holoDimension ((@finProdFinEquiv 16 16) (a,b))) = holoSubtotal a := by
  fin_cases a
  · exact holo_dimension_block000
  · exact holo_dimension_block001
  · exact holo_dimension_block002
  · exact holo_dimension_block003
  · exact holo_dimension_block004
  · exact holo_dimension_block005
  · exact holo_dimension_block006
  · exact holo_dimension_block007
  · exact holo_dimension_block008
  · exact holo_dimension_block009
  · exact holo_dimension_block010
  · exact holo_dimension_block011
  · exact holo_dimension_block012
  · exact holo_dimension_block013
  · exact holo_dimension_block014
  · exact holo_dimension_block015

theorem holo_dimension_sum :
    (∑ k : Fin 256, ((holoCoordinates directData).gram k.val).dimension) = 2278 := by
  calc
    _ = ∑ k : Fin 256, holoDimension k := by
      apply Finset.sum_congr rfl
      intro k _
      exact holo_dimension_matches k
    _ = ∑ a : Fin 16, ∑ b : Fin 16,
        holoDimension ((@finProdFinEquiv 16 16) (a,b)) :=
      CoverFromRows.sum_fin256_blocks16 holoDimension
    _ = ∑ a : Fin 16, holoSubtotal a := by
      apply Finset.sum_congr rfl
      intro a _
      exact holo_subtotal_matches a
    _ = 2278 := by decide +kernel

def mixedDimensionTable : Array (Array Nat) := #[
  #[67, 40, 40, 28, 40, 28, 28, 18, 40, 28, 28, 18, 28, 18, 18, 6],
  #[40, 40, 28, 28, 28, 28, 18, 18, 28, 28, 18, 18, 18, 18, 6, 6],
  #[40, 28, 40, 28, 28, 18, 28, 18, 28, 18, 28, 18, 18, 6, 18, 6],
  #[28, 28, 28, 28, 18, 18, 18, 18, 18, 18, 18, 18, 6, 6, 6, 6],
  #[40, 28, 28, 18, 40, 28, 28, 18, 28, 18, 18, 6, 28, 18, 18, 6],
  #[28, 28, 18, 18, 28, 28, 18, 18, 18, 18, 6, 6, 18, 18, 6, 6],
  #[28, 18, 28, 18, 28, 18, 28, 18, 18, 6, 18, 6, 18, 6, 18, 6],
  #[18, 18, 18, 18, 18, 18, 18, 18, 6, 6, 6, 6, 6, 6, 6, 6],
  #[40, 28, 28, 18, 28, 18, 18, 6, 40, 28, 28, 18, 28, 18, 18, 6],
  #[28, 28, 18, 18, 18, 18, 6, 6, 28, 28, 18, 18, 18, 18, 6, 6],
  #[28, 18, 28, 18, 18, 6, 18, 6, 28, 18, 28, 18, 18, 6, 18, 6],
  #[18, 18, 18, 18, 6, 6, 6, 6, 18, 18, 18, 18, 6, 6, 6, 6],
  #[28, 18, 18, 6, 28, 18, 18, 6, 28, 18, 18, 6, 28, 18, 18, 6],
  #[18, 18, 6, 6, 18, 18, 6, 6, 18, 18, 6, 6, 18, 18, 6, 6],
  #[18, 6, 18, 6, 18, 6, 18, 6, 18, 6, 18, 6, 18, 6, 18, 6],
  #[6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
]

def mixedDimension (k : Fin 256) : Nat :=
  (mixedDimensionTable[k.val / 16]!)[k.val % 16]!

theorem mixed_dimension_matches (k : Fin 256) :
    ((mixedCoordinates directData).gram k.val).dimension = mixedDimension k := by
  fin_cases k
  · exact Codes000Data.mixed_dimension_code000
  · exact Codes000Data.mixed_dimension_code001
  · exact Codes000Data.mixed_dimension_code002
  · exact Codes000Data.mixed_dimension_code003
  · exact Codes000Data.mixed_dimension_code004
  · exact Codes000Data.mixed_dimension_code005
  · exact Codes000Data.mixed_dimension_code006
  · exact Codes000Data.mixed_dimension_code007
  · exact Codes000Data.mixed_dimension_code008
  · exact Codes000Data.mixed_dimension_code009
  · exact Codes000Data.mixed_dimension_code010
  · exact Codes000Data.mixed_dimension_code011
  · exact Codes000Data.mixed_dimension_code012
  · exact Codes000Data.mixed_dimension_code013
  · exact Codes000Data.mixed_dimension_code014
  · exact Codes000Data.mixed_dimension_code015
  · exact Codes016Data.mixed_dimension_code016
  · exact Codes016Data.mixed_dimension_code017
  · exact Codes016Data.mixed_dimension_code018
  · exact Codes016Data.mixed_dimension_code019
  · exact Codes016Data.mixed_dimension_code020
  · exact Codes016Data.mixed_dimension_code021
  · exact Codes016Data.mixed_dimension_code022
  · exact Codes016Data.mixed_dimension_code023
  · exact Codes016Data.mixed_dimension_code024
  · exact Codes016Data.mixed_dimension_code025
  · exact Codes016Data.mixed_dimension_code026
  · exact Codes016Data.mixed_dimension_code027
  · exact Codes016Data.mixed_dimension_code028
  · exact Codes016Data.mixed_dimension_code029
  · exact Codes016Data.mixed_dimension_code030
  · exact Codes016Data.mixed_dimension_code031
  · exact Codes032Data.mixed_dimension_code032
  · exact Codes032Data.mixed_dimension_code033
  · exact Codes032Data.mixed_dimension_code034
  · exact Codes032Data.mixed_dimension_code035
  · exact Codes032Data.mixed_dimension_code036
  · exact Codes032Data.mixed_dimension_code037
  · exact Codes032Data.mixed_dimension_code038
  · exact Codes032Data.mixed_dimension_code039
  · exact Codes032Data.mixed_dimension_code040
  · exact Codes032Data.mixed_dimension_code041
  · exact Codes032Data.mixed_dimension_code042
  · exact Codes032Data.mixed_dimension_code043
  · exact Codes032Data.mixed_dimension_code044
  · exact Codes032Data.mixed_dimension_code045
  · exact Codes032Data.mixed_dimension_code046
  · exact Codes032Data.mixed_dimension_code047
  · exact Codes048Data.mixed_dimension_code048
  · exact Codes048Data.mixed_dimension_code049
  · exact Codes048Data.mixed_dimension_code050
  · exact Codes048Data.mixed_dimension_code051
  · exact Codes048Data.mixed_dimension_code052
  · exact Codes048Data.mixed_dimension_code053
  · exact Codes048Data.mixed_dimension_code054
  · exact Codes048Data.mixed_dimension_code055
  · exact Codes048Data.mixed_dimension_code056
  · exact Codes048Data.mixed_dimension_code057
  · exact Codes048Data.mixed_dimension_code058
  · exact Codes048Data.mixed_dimension_code059
  · exact Codes048Data.mixed_dimension_code060
  · exact Codes048Data.mixed_dimension_code061
  · exact Codes048Data.mixed_dimension_code062
  · exact Codes048Data.mixed_dimension_code063
  · exact Codes064Data.mixed_dimension_code064
  · exact Codes064Data.mixed_dimension_code065
  · exact Codes064Data.mixed_dimension_code066
  · exact Codes064Data.mixed_dimension_code067
  · exact Codes064Data.mixed_dimension_code068
  · exact Codes064Data.mixed_dimension_code069
  · exact Codes064Data.mixed_dimension_code070
  · exact Codes064Data.mixed_dimension_code071
  · exact Codes064Data.mixed_dimension_code072
  · exact Codes064Data.mixed_dimension_code073
  · exact Codes064Data.mixed_dimension_code074
  · exact Codes064Data.mixed_dimension_code075
  · exact Codes064Data.mixed_dimension_code076
  · exact Codes064Data.mixed_dimension_code077
  · exact Codes064Data.mixed_dimension_code078
  · exact Codes064Data.mixed_dimension_code079
  · exact Codes080Data.mixed_dimension_code080
  · exact Codes080Data.mixed_dimension_code081
  · exact Codes080Data.mixed_dimension_code082
  · exact Codes080Data.mixed_dimension_code083
  · exact Codes080Data.mixed_dimension_code084
  · exact Codes080Data.mixed_dimension_code085
  · exact Codes080Data.mixed_dimension_code086
  · exact Codes080Data.mixed_dimension_code087
  · exact Codes080Data.mixed_dimension_code088
  · exact Codes080Data.mixed_dimension_code089
  · exact Codes080Data.mixed_dimension_code090
  · exact Codes080Data.mixed_dimension_code091
  · exact Codes080Data.mixed_dimension_code092
  · exact Codes080Data.mixed_dimension_code093
  · exact Codes080Data.mixed_dimension_code094
  · exact Codes080Data.mixed_dimension_code095
  · exact Codes096Data.mixed_dimension_code096
  · exact Codes096Data.mixed_dimension_code097
  · exact Codes096Data.mixed_dimension_code098
  · exact Codes096Data.mixed_dimension_code099
  · exact Codes096Data.mixed_dimension_code100
  · exact Codes096Data.mixed_dimension_code101
  · exact Codes096Data.mixed_dimension_code102
  · exact Codes096Data.mixed_dimension_code103
  · exact Codes096Data.mixed_dimension_code104
  · exact Codes096Data.mixed_dimension_code105
  · exact Codes096Data.mixed_dimension_code106
  · exact Codes096Data.mixed_dimension_code107
  · exact Codes096Data.mixed_dimension_code108
  · exact Codes096Data.mixed_dimension_code109
  · exact Codes096Data.mixed_dimension_code110
  · exact Codes096Data.mixed_dimension_code111
  · exact Codes112Data.mixed_dimension_code112
  · exact Codes112Data.mixed_dimension_code113
  · exact Codes112Data.mixed_dimension_code114
  · exact Codes112Data.mixed_dimension_code115
  · exact Codes112Data.mixed_dimension_code116
  · exact Codes112Data.mixed_dimension_code117
  · exact Codes112Data.mixed_dimension_code118
  · exact Codes112Data.mixed_dimension_code119
  · exact Codes112Data.mixed_dimension_code120
  · exact Codes112Data.mixed_dimension_code121
  · exact Codes112Data.mixed_dimension_code122
  · exact Codes112Data.mixed_dimension_code123
  · exact Codes112Data.mixed_dimension_code124
  · exact Codes112Data.mixed_dimension_code125
  · exact Codes112Data.mixed_dimension_code126
  · exact Codes112Data.mixed_dimension_code127
  · exact Codes128Data.mixed_dimension_code128
  · exact Codes128Data.mixed_dimension_code129
  · exact Codes128Data.mixed_dimension_code130
  · exact Codes128Data.mixed_dimension_code131
  · exact Codes128Data.mixed_dimension_code132
  · exact Codes128Data.mixed_dimension_code133
  · exact Codes128Data.mixed_dimension_code134
  · exact Codes128Data.mixed_dimension_code135
  · exact Codes128Data.mixed_dimension_code136
  · exact Codes128Data.mixed_dimension_code137
  · exact Codes128Data.mixed_dimension_code138
  · exact Codes128Data.mixed_dimension_code139
  · exact Codes128Data.mixed_dimension_code140
  · exact Codes128Data.mixed_dimension_code141
  · exact Codes128Data.mixed_dimension_code142
  · exact Codes128Data.mixed_dimension_code143
  · exact Codes144Data.mixed_dimension_code144
  · exact Codes144Data.mixed_dimension_code145
  · exact Codes144Data.mixed_dimension_code146
  · exact Codes144Data.mixed_dimension_code147
  · exact Codes144Data.mixed_dimension_code148
  · exact Codes144Data.mixed_dimension_code149
  · exact Codes144Data.mixed_dimension_code150
  · exact Codes144Data.mixed_dimension_code151
  · exact Codes144Data.mixed_dimension_code152
  · exact Codes144Data.mixed_dimension_code153
  · exact Codes144Data.mixed_dimension_code154
  · exact Codes144Data.mixed_dimension_code155
  · exact Codes144Data.mixed_dimension_code156
  · exact Codes144Data.mixed_dimension_code157
  · exact Codes144Data.mixed_dimension_code158
  · exact Codes144Data.mixed_dimension_code159
  · exact Codes160Data.mixed_dimension_code160
  · exact Codes160Data.mixed_dimension_code161
  · exact Codes160Data.mixed_dimension_code162
  · exact Codes160Data.mixed_dimension_code163
  · exact Codes160Data.mixed_dimension_code164
  · exact Codes160Data.mixed_dimension_code165
  · exact Codes160Data.mixed_dimension_code166
  · exact Codes160Data.mixed_dimension_code167
  · exact Codes160Data.mixed_dimension_code168
  · exact Codes160Data.mixed_dimension_code169
  · exact Codes160Data.mixed_dimension_code170
  · exact Codes160Data.mixed_dimension_code171
  · exact Codes160Data.mixed_dimension_code172
  · exact Codes160Data.mixed_dimension_code173
  · exact Codes160Data.mixed_dimension_code174
  · exact Codes160Data.mixed_dimension_code175
  · exact Codes176Data.mixed_dimension_code176
  · exact Codes176Data.mixed_dimension_code177
  · exact Codes176Data.mixed_dimension_code178
  · exact Codes176Data.mixed_dimension_code179
  · exact Codes176Data.mixed_dimension_code180
  · exact Codes176Data.mixed_dimension_code181
  · exact Codes176Data.mixed_dimension_code182
  · exact Codes176Data.mixed_dimension_code183
  · exact Codes176Data.mixed_dimension_code184
  · exact Codes176Data.mixed_dimension_code185
  · exact Codes176Data.mixed_dimension_code186
  · exact Codes176Data.mixed_dimension_code187
  · exact Codes176Data.mixed_dimension_code188
  · exact Codes176Data.mixed_dimension_code189
  · exact Codes176Data.mixed_dimension_code190
  · exact Codes176Data.mixed_dimension_code191
  · exact Codes192Data.mixed_dimension_code192
  · exact Codes192Data.mixed_dimension_code193
  · exact Codes192Data.mixed_dimension_code194
  · exact Codes192Data.mixed_dimension_code195
  · exact Codes192Data.mixed_dimension_code196
  · exact Codes192Data.mixed_dimension_code197
  · exact Codes192Data.mixed_dimension_code198
  · exact Codes192Data.mixed_dimension_code199
  · exact Codes192Data.mixed_dimension_code200
  · exact Codes192Data.mixed_dimension_code201
  · exact Codes192Data.mixed_dimension_code202
  · exact Codes192Data.mixed_dimension_code203
  · exact Codes192Data.mixed_dimension_code204
  · exact Codes192Data.mixed_dimension_code205
  · exact Codes192Data.mixed_dimension_code206
  · exact Codes192Data.mixed_dimension_code207
  · exact Codes208Data.mixed_dimension_code208
  · exact Codes208Data.mixed_dimension_code209
  · exact Codes208Data.mixed_dimension_code210
  · exact Codes208Data.mixed_dimension_code211
  · exact Codes208Data.mixed_dimension_code212
  · exact Codes208Data.mixed_dimension_code213
  · exact Codes208Data.mixed_dimension_code214
  · exact Codes208Data.mixed_dimension_code215
  · exact Codes208Data.mixed_dimension_code216
  · exact Codes208Data.mixed_dimension_code217
  · exact Codes208Data.mixed_dimension_code218
  · exact Codes208Data.mixed_dimension_code219
  · exact Codes208Data.mixed_dimension_code220
  · exact Codes208Data.mixed_dimension_code221
  · exact Codes208Data.mixed_dimension_code222
  · exact Codes208Data.mixed_dimension_code223
  · exact Codes224Data.mixed_dimension_code224
  · exact Codes224Data.mixed_dimension_code225
  · exact Codes224Data.mixed_dimension_code226
  · exact Codes224Data.mixed_dimension_code227
  · exact Codes224Data.mixed_dimension_code228
  · exact Codes224Data.mixed_dimension_code229
  · exact Codes224Data.mixed_dimension_code230
  · exact Codes224Data.mixed_dimension_code231
  · exact Codes224Data.mixed_dimension_code232
  · exact Codes224Data.mixed_dimension_code233
  · exact Codes224Data.mixed_dimension_code234
  · exact Codes224Data.mixed_dimension_code235
  · exact Codes224Data.mixed_dimension_code236
  · exact Codes224Data.mixed_dimension_code237
  · exact Codes224Data.mixed_dimension_code238
  · exact Codes224Data.mixed_dimension_code239
  · exact Codes240Data.mixed_dimension_code240
  · exact Codes240Data.mixed_dimension_code241
  · exact Codes240Data.mixed_dimension_code242
  · exact Codes240Data.mixed_dimension_code243
  · exact Codes240Data.mixed_dimension_code244
  · exact Codes240Data.mixed_dimension_code245
  · exact Codes240Data.mixed_dimension_code246
  · exact Codes240Data.mixed_dimension_code247
  · exact Codes240Data.mixed_dimension_code248
  · exact Codes240Data.mixed_dimension_code249
  · exact Codes240Data.mixed_dimension_code250
  · exact Codes240Data.mixed_dimension_code251
  · exact Codes240Data.mixed_dimension_code252
  · exact Codes240Data.mixed_dimension_code253
  · exact Codes240Data.mixed_dimension_code254
  · exact Codes240Data.mixed_dimension_code255

theorem mixed_dimension_block000 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (0,b))) = 473 := by
  decide +kernel

theorem mixed_dimension_block001 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (1,b))) = 368 := by
  decide +kernel

theorem mixed_dimension_block002 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (2,b))) = 368 := by
  decide +kernel

theorem mixed_dimension_block003 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (3,b))) = 280 := by
  decide +kernel

theorem mixed_dimension_block004 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (4,b))) = 368 := by
  decide +kernel

theorem mixed_dimension_block005 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (5,b))) = 280 := by
  decide +kernel

theorem mixed_dimension_block006 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (6,b))) = 280 := by
  decide +kernel

theorem mixed_dimension_block007 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (7,b))) = 192 := by
  decide +kernel

theorem mixed_dimension_block008 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (8,b))) = 368 := by
  decide +kernel

theorem mixed_dimension_block009 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (9,b))) = 280 := by
  decide +kernel

theorem mixed_dimension_block010 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (10,b))) = 280 := by
  decide +kernel

theorem mixed_dimension_block011 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (11,b))) = 192 := by
  decide +kernel

theorem mixed_dimension_block012 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (12,b))) = 280 := by
  decide +kernel

theorem mixed_dimension_block013 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (13,b))) = 192 := by
  decide +kernel

theorem mixed_dimension_block014 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (14,b))) = 192 := by
  decide +kernel

theorem mixed_dimension_block015 :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (15,b))) = 96 := by
  decide +kernel

def mixedSubtotal (a : Fin 16) : Nat := #[473, 368, 368, 280, 368, 280, 280, 192, 368, 280, 280, 192, 280, 192, 192, 96][a.val]!

theorem mixed_subtotal_matches (a : Fin 16) :
    (∑ b : Fin 16, mixedDimension ((@finProdFinEquiv 16 16) (a,b))) = mixedSubtotal a := by
  fin_cases a
  · exact mixed_dimension_block000
  · exact mixed_dimension_block001
  · exact mixed_dimension_block002
  · exact mixed_dimension_block003
  · exact mixed_dimension_block004
  · exact mixed_dimension_block005
  · exact mixed_dimension_block006
  · exact mixed_dimension_block007
  · exact mixed_dimension_block008
  · exact mixed_dimension_block009
  · exact mixed_dimension_block010
  · exact mixed_dimension_block011
  · exact mixed_dimension_block012
  · exact mixed_dimension_block013
  · exact mixed_dimension_block014
  · exact mixed_dimension_block015

theorem mixed_dimension_sum :
    (∑ k : Fin 256, ((mixedCoordinates directData).gram k.val).dimension) = 4489 := by
  calc
    _ = ∑ k : Fin 256, mixedDimension k := by
      apply Finset.sum_congr rfl
      intro k _
      exact mixed_dimension_matches k
    _ = ∑ a : Fin 16, ∑ b : Fin 16,
        mixedDimension ((@finProdFinEquiv 16 16) (a,b)) :=
      CoverFromRows.sum_fin256_blocks16 mixedDimension
    _ = ∑ a : Fin 16, mixedSubtotal a := by
      apply Finset.sum_congr rfl
      intro a _
      exact mixed_subtotal_matches a
    _ = 4489 := by decide +kernel

end PauliDirectGramDraft.FiniteBlockCertificates.MapDimensionSums
