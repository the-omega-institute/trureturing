/- GID: D5/S0/Rewriting/TypedSKSharedLoop
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKSharedLoop
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/Rewriting/TypedSKSharedLoop.loop_run; instance=D5/S0/Rewriting/TypedSKSharedLoop.certificate
   digest: One shared SK control loop has a checked four-symbol quotient on a home tape. -/

import D5.S0.Rewriting.TypedSKLocate
import D5.S0.Rewriting.TypedSKTokenTurn
import D5.S0.Computability.BinaryMachine.StackSimulation
import D5.S0.Computability.WordNetwork.Simulation
import Lean.Elab.Tactic.Omega

/-! A single control loop labels, locates, contracts and restores the
postfix stream. The physical bridge starts at the five-register home tape. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKSharedLoop

open Complexity (Machine Symbol Tape Instruction)
open D5.S0.Computability
open Complexity.StackMachine (Word)

private abbrev Op := Complexity.StackMachine.Instruction

private def shift (base : Nat) {n : Nat} (q : Fin n) : Fin 305 :=
  ⟨(base + q.val) % 305, Nat.mod_lt _ (by decide)⟩

/-- The three already defined components run on disjoint intervals. A return
is a real jump and a register index is widened without changing its value. -/
private def lift {k n : Nat} (hk : k ≤ 4) (base : Nat) (onHalt : Bool → Op 4 304) :
    Op k n → Op 4 304
  | .halt b => onHalt b
  | .goto q => .goto (shift base q)
  | .push i a q => .push (Fin.castLE (Nat.succ_le_succ hk) i) a (shift base q)
  | .pop i e z o => .pop (Fin.castLE (Nat.succ_le_succ hk) i)
      (shift base e) (shift base z) (shift base o)
  | .peek i e z o => .peek (Fin.castLE (Nat.succ_le_succ hk) i)
      (shift base e) (shift base z) (shift base o)

-- Each block uses its local offset in the same contraction table.
-- Keep each finite match small enough for compiled source inspection.
private def contractionBlock0 : Nat → Op 4 304
  | 0 => .pop 3 304 130 136
  | 1 => .pop 0 134 131 131
  | 2 => .pop 0 134 132 132
  | 3 => .pop 0 134 133 133
  | 4 => .goto 135
  | 5 => .halt false
  | 6 => .push 3 false 155
  | 7 => .pop 0 140 137 137
  | 8 => .pop 0 140 138 138
  | 9 => .pop 0 140 139 139
  | 10 => .goto 141
  | 11 => .halt false
  | 12 => .goto 142
  | 13 => .push 1 true 143
  | 14 => .goto 144
  | 15 => .push 1 false 145
  | _ => .halt false

private def contractionBlock16 : Nat → Op 4 304
  | 0 => .goto 146
  | 1 => .push 1 true 147
  | 2 => .goto 148
  | 3 => .push 1 true 149
  | 4 => .goto 150
  | 5 => .push 1 false 151
  | 6 => .goto 152
  | 7 => .push 1 true 153
  | 8 => .goto 154
  | 9 => .push 3 true 155
  | 10 => .push 4 true 156
  | 11 => .pop 4 179 157 157
  | 12 => .pop 0 178 158 159
  | 13 => .push 2 false 160
  | 14 => .push 2 true 161
  | 15 => .pop 0 178 162 163
  | _ => .halt false

private def contractionBlock32 : Nat → Op 4 304
  | 0 => .pop 0 178 164 165
  | 1 => .push 2 false 166
  | 2 => .push 2 true 166
  | 3 => .push 2 false 167
  | 4 => .push 2 true 177
  | 5 => .pop 0 178 168 169
  | 6 => .pop 0 178 170 169
  | 7 => .push 2 false 171
  | 8 => .push 2 true 174
  | 9 => .push 2 false 175
  | 10 => .pop 0 178 172 173
  | 11 => .push 2 false 156
  | 12 => .push 2 true 171
  | 13 => .push 4 true 176
  | 14 => .push 4 true 174
  | 15 => .push 4 true 156
  | _ => .halt false

private def contractionBlock48 : Nat → Op 4 304
  | 0 => .pop 0 178 172 169
  | 1 => .halt false
  | 2 => .pop 3 259 180 185
  | 3 => .pop 0 184 181 181
  | 4 => .pop 0 184 182 182
  | 5 => .pop 0 184 183 183
  | 6 => .goto 201
  | 7 => .halt false
  | 8 => .pop 2 186 187 188
  | 9 => .goto 189
  | 10 => .push 3 false 185
  | 11 => .push 3 true 185
  | 12 => .pop 3 190 191 193
  | 13 => .goto 195
  | 14 => .push 1 false 192
  | 15 => .push 2 false 189
  | _ => .halt false

private def contractionBlock64 : Nat → Op 4 304
  | 0 => .push 1 true 194
  | 1 => .push 2 true 189
  | 2 => .pop 0 199 196 196
  | 3 => .pop 0 199 197 197
  | 4 => .pop 0 199 198 198
  | 5 => .goto 200
  | 6 => .halt false
  | 7 => .push 3 false 201
  | 8 => .push 4 true 202
  | 9 => .pop 4 225 203 203
  | 10 => .pop 0 224 204 205
  | 11 => .push 1 false 206
  | 12 => .push 1 true 207
  | 13 => .pop 0 224 208 209
  | 14 => .pop 0 224 210 211
  | 15 => .push 1 false 212
  | _ => .halt false

private def contractionBlock80 : Nat → Op 4 304
  | 0 => .push 1 true 212
  | 1 => .push 1 false 213
  | 2 => .push 1 true 223
  | 3 => .pop 0 224 214 215
  | 4 => .pop 0 224 216 215
  | 5 => .push 1 false 217
  | 6 => .push 1 true 220
  | 7 => .push 1 false 221
  | 8 => .pop 0 224 218 219
  | 9 => .push 1 false 202
  | 10 => .push 1 true 217
  | 11 => .push 4 true 222
  | 12 => .push 4 true 220
  | 13 => .push 4 true 202
  | 14 => .pop 0 224 218 215
  | 15 => .halt false
  | _ => .halt false

private def contractionBlock96 : Nat → Op 4 304
  | 0 => .pop 3 247 226 252
  | 1 => .goto 227
  | 2 => .push 1 true 228
  | 3 => .goto 229
  | 4 => .push 1 false 230
  | 5 => .goto 231
  | 6 => .push 1 true 232
  | 7 => .goto 233
  | 8 => .pop 2 234 235 236
  | 9 => .goto 237
  | 10 => .push 3 false 233
  | 11 => .push 3 true 233
  | 12 => .pop 3 238 239 240
  | 13 => .goto 241
  | 14 => .push 1 false 237
  | 15 => .push 1 true 237
  | _ => .halt false

private def contractionBlock112 : Nat → Op 4 304
  | 0 => .pop 0 245 242 242
  | 1 => .pop 0 245 243 243
  | 2 => .pop 0 245 244 244
  | 3 => .goto 246
  | 4 => .halt false
  | 5 => .push 3 true 201
  | 6 => .pop 0 251 248 248
  | 7 => .pop 0 251 249 249
  | 8 => .pop 0 251 250 250
  | 9 => .goto 258
  | 10 => .halt false
  | 11 => .pop 0 256 253 253
  | 12 => .pop 0 256 254 254
  | 13 => .pop 0 256 255 255
  | 14 => .goto 257
  | 15 => .halt false
  | _ => .halt false

private def contractionBlock128 : Nat → Op 4 304
  | 0 => .push 4 true 258
  | 1 => .push 4 true 155
  | 2 => .pop 2 260 259 259
  | 3 => .goto 261
  | 4 => .pop 1 262 263 264
  | 5 => .goto 266
  | 6 => .push 0 false 261
  | 7 => .push 0 true 261
  | 8 => .push 3 false 267
  | 9 => .push 3 true 267
  | _ => .halt false

/-- The shared contraction interval starts at 129. The two scans have
entry labels 155 and 201 and return through 179 and 225. On stack three,
an empty return selects the annotation or completion branch. The annotations
use an extra one or two markers on stack four. States 265 and 266 leave a
single bit for the return from the packet reversal. -/
def contraction (n : Nat) : Op 4 304 :=
  if n < 16 then contractionBlock0 n
  else if n < 32 then contractionBlock16 (n - 16)
  else if n < 48 then contractionBlock32 (n - 32)
  else if n < 64 then contractionBlock48 (n - 48)
  else if n < 80 then contractionBlock64 (n - 64)
  else if n < 96 then contractionBlock80 (n - 80)
  else if n < 112 then contractionBlock96 (n - 96)
  else if n < 128 then contractionBlock112 (n - 112)
  else if n < 138 then contractionBlock128 (n - 128)
  else .halt false

/-- One finite machine, including the passage through packet restoration
after every contraction and the return to the label scan. -/
def machine : Complexity.StackMachine.Machine where
  «stacks» := 4
  states := 304
  start := 0
  code q :=
    if h : q.val < 77 then
      lift (k := 4) (n := 76) (by decide) 0
        (fun b => if b then .goto 77 else .halt false)
        (TypedSKPostfixLabels.traversal.code ⟨q.val, h⟩)
    else if h : q.val < 129 then
      lift (k := 4) (n := 51) (by decide) 77
        (fun b => if b then .goto 129 else if q.val = 87 then .goto 265 else .halt false)
        (TypedSKLocate.locate.code ⟨q.val - 77, show q.val - 77 < 52 from by omega⟩)
    else if q.val < 267 then contraction (q.val - 129)
    else if h : q.val < 302 then
      lift (k := 2) (n := 34) (by decide) 267
        (fun b => if b then .goto 302 else .halt false)
        (TypedSKTokenTurn.turn.code ⟨q.val - 267, show q.val - 267 < 35 from by omega⟩)
    else if q.val = 302 then .pop 3 304 303 0
    else .halt (q.val == 303)

/-- A partial domain of original states, a class map and one representative
per class. Every transition from the domain is closed and agrees with the
representative after replacing the successor by its class. -/
structure QuotientTable (m : Machine) where
  live : Fin (m.states + 1) → Prop
  image : Fin (m.states + 1) → Fin 3596
  representative : Fin 3596 → Fin (m.states + 1)
  startLive : live m.start
  startZero : image m.start = 0
  closed : ∀ q, live q → ∀ a, ∀ w d next, m.code q a = .step w d next → live next
  agrees : ∀ q, live q → ∀ a,
    (m.code (representative (image q)) a).mapState image = (m.code q a).mapState image

/-- Use the original instruction at the representative, with its successor
relabeled. This construction leaves both halting decisions and tape actions intact. -/
def quotientMachine (m : Machine) (table : QuotientTable m) : Machine where
  states := 3595
  start := table.image m.start
  code q a := (m.code (table.representative q) a).mapState table.image

/-- The domain condition is needed only at entry. Every recursive call retains it. -/
private theorem preserve (m : Machine) (table : QuotientTable m)
    (fuel : Nat) (q : Fin (m.states + 1)) (t : Tape) (hq : table.live q) :
    Complexity.run (quotientMachine m table) fuel ⟨table.image q, t⟩ =
      Complexity.run m fuel ⟨q, t⟩ := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ n ih =>
    simp only [Complexity.run, quotientMachine, table.agrees q hq]
    cases hs : m.code q t.read with
    | halt b => rfl
    | step w d next =>
      exact ih next ((t.write w).move d) (table.closed q hq t.read w d next hs)

/-- The complete, uncompressed controller for the five stacks. -/
def original : Machine := Complexity.StackSimulation.compiledController machine

/- Packed certificate extracted from the transition closure of the original
controller at 0e7b41d63303e7b9203a0e5f45717672eeaf3bef. The original IDs are
the actual ControlSum encoding. Each page contains up to 128 entries with the
lowest index in the least significant bits. Classes use 12 bits, with 4095
denoting absence. Representative IDs use 16 bits. Neither the generating
program nor its transition rows are trusted by the proofs below. -/


private def classPage (p : Nat) : Nat :=
  if p < 60 then
    if p < 30 then
      if p < 15 then
        if p < 7 then
          if p < 3 then
            if p < 1 then
              0xaed9eaabeaae9e89e99e795895795695595488087f87e8038028018007787777277266b764c44c3b86165ae54047d3e63203213b732332227026f1a322114c1a214b0960ec0eb03606d06c015b92af5a5fa9f99c7733346d268d8217ae75970083598c8877c572d6af64f8887c672e6b06505f55745734d14d24d03dc3db3043032640540122b72b63342632623531f51f42e318e18d18c28113613513413313222d13022a18f1f618a1f71f122e18b13122b18912f08b08a089088023022000
            else
              if p < 2 then
                0xbadcd3c6dc25054bacca8c4cbffe0b054e0adfbde5d96dbedbdd8ed43d65d64d30cf5ceacadca3c62c5dc2cc24bcc054d08b16db6db5decd6adb4d69d68d67d07d06cc8cc7cc6cc5c66c65c35c34be8b86b16bc2054bbbb5eadda1bae8a6dae7a6ca0994c9a69a593689a054b0ca6b9838997cf054af06efbb3bb2bf0b6ebb1b6db6cb6baefaeea6aa69a68a679829818c38c28117626ef95093a89d8918138067a379a74e7456f06e26a76a105469b6495fc5676a005469a6485fb56647e054
              else
                0xfffffffffffffffffffffffffffffffff19419dffffffffffffffffffffffffffffffffffffffffffffffff19219bffffffffffffffffffffffffffffff09a0a3ffffffffffff0990a2ffffffffffff0980a1ffffffffffff0970a0ffffffffffff02802dffffffffffff02702cffffffffffff0010020544ec3e50543d742642534e3b23b12f04da4d94d84d74d65ed4d45eb5595585575555c95c65ee5564d55ec5544d33fc3fb3fa3f93383372989782349d29d19678c78b9845bb2bb3054
          else
            if p < 5 then
              if p < 4 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfff7d37dd7e97f3ffffff73f74a75375bffffff6b66be6c46ccffffff65565a65f664ffffff5fd60560d611ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ea3f8406414ffffff3e93f7405413ffffff31131c329336ffffff31031b328335ffffff26d27427b284fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 6 then
                0x01effffffffffffffffffafeb07b10b1db27b3cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6d96e36f16ff70770ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff99d9ac9c29d49e6fff89289e8aa8bb8c9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff89389f8ab8bcfff
              else
                0xfffffffffffffffffffff4944a3ffffffffffffffffffffffffffffff32f33cfffffffffffffffffffffffffffffffffffffff33233f35235e36afff33133e35135d369fff27728028728e29afff27627f28628d299fff1ac1b71cc1e31eeffffffffffffffffffffffff15616017617ffff1ab1b61cb1e21edffffff15515f17517effffff09f0a80b10beffffffffffffffffffffffffffffffffffff03b04304b05f06706efffffffffffffffffffffffffffffffffffffffffffff01801b
        else
          if p < 11 then
            if p < 9 then
              if p < 8 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88b896ffffffffffff88a895ffffffffffff889894ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff78878fffffffffffff78778effffffffffffffffffffffffffffffffffffffffffffffff6bf6c565165665b660665670ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5b95cafffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff64e653ffffffffffff60460cffffffffffff57257fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff64d652ffffffffffff60360bffffffffffff57157efff4954a44b34c14cffffffffffffffffffffffaf6affb08b11b1efffa11a23a37a49a56ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa0ea20fffffffffffffffffffff
            else
              if p < 10 then
                0xfffffffffffffffffffff9939a3ffffffffffff9929a2ffffffffffffffffffffffffffffffffffffffffffffffff81c82f769771779789790799fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffa78a8affffffffffff9949a4ffffffffffff8a58b3fff7d97e37ef7f9805ffffffffffffffffffffffffffffffaf9b02ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbb7bbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaf8b01ffffffffffffaf7b00fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 13 then
              if p < 12 then
                0xfffffffffffffffffffffffffffffffffbecbf1b8db96ba2ba8baebb4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb69b72ffffffffffffae9af4ffffffffffffa2da40fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff95e9759869979a7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8a68b48c58e2fffffffffffffffffffff
              else
                0xffffffffffffbd0bd7bdbbdfbe3ffffffffffffffffffffffffffffffd0dd12ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbadc0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd0cd11ffffffffffffd0bd10ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc6bc73ffffffffffffc6ac72fffffffffffffff
            else
              if p < 14 then
                0xfffffffffc05c0bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfcdfdffffffffffffde7de9ffffffffffffda4dacfffffffffffffffffffffffffffffffffffffffffffffffffffffffffd4ad51d58d5fd66ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfbd01d09d0efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x357ffffffffffff344356ffffffffffff2a02aefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8e48f3908ffffffffffffffffffffffff857864879885ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcddce4ffffffffffffc75c7affffffffffffc2dc32ffffffffffffffffffffffffffffffffffffffffffffffffcafcb6ffffffffffffc51c5afff
      else
        if p < 22 then
          if p < 18 then
            if p < 16 then
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff56156cffffffffffffffffffffffffffffffffffffffffffffffff55f56affffffffffffffffffffffffffffff40a418ffffffffffff409417ffffffffffff408416ffffffffffff407415ffffffffffff345
            else
              if p < 17 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1a6ffffff1a4fff0ac0ab0aa0a9038037003ffffffffffffffffffffffffffffffffffffffffff3f340140f41b427ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff35a36637a38bfffffffffffffffffffffffffffffffffffffffffffff2fc307314fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xb0ab09ffffffffffff9ba9b9ffffff83c7a2fffffffffffffffffffffffffffffffffffffffffffffffffff65861058cfffffffff65760f58b4e0fffb28a66ffffffffffffa34fffffffffffffff8a28a18a0ffffffffffff798797ffffff6cd678fffffffff5d4fff4b2fff34fffffff3813802a22a11f9fff1881f81870caffffff075ffffff021fffb44fffffffffffffff717ffffffffffffffffffa0d8e6ffffffffffff8ca7ff7666d466f615fffffffffffffff42041f34334228bfff
          else
            if p < 20 then
              if p < 19 then
                0xfff31ffffffffffffffffffffffffffffffffffffffffffffff577ffffff575fff4244234224213633622bafffffffffffffff91efff890ffffffffffffcebc83c37ffffffcbdc5fc17fffffffffdfedebdb3fffffffffd6dfffffffffd13fffffffffffffffffffffbe9fffd17fffffffffffffffdc9fffffffffd16d15ffffffffffffc78c77ffffffbf6bbaffffffffffffb79afda51fffffffffffffff9befffffffff8f1ffffffa9a9bb8c4812fffb0bfffffffffffffffbc3fffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff25824c23923a23222cfffffffff77d20220f21c25824c23923a23222cfffffffff3411fc209216ffffff439ffffffffffff3a5fff
            else
              if p < 21 then
                0xfffffffffffffff180177161163162157ffffffffffff23824b257180177161163162157ffffffffffff13914314dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffff1e61d51ba1bc1bb1afffffffffffff19319c1a5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff182179167169168159ffffffffffff23c24e25a182179167169168159ffffffffffff13b14514fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 26 then
            if p < 24 then
              if p < 23 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff18617d17317415e15dffffffffffff14014a15418617d17317415e15dffffffffffff13f149153ffffffffffffffffffffffffffffffffffffffffff1eb1e01c51c71c61b4ffffffffffff1971a01a9fff181178164166158165ffffffffffff13a14414e181178164166158165ffffffffffff23724a256fff1ec1e11c81ca1b51c9ffffffffffff1981a11aaffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 25 then
                0x13d147151fff18317a16a16c15a16bffffffffffff13c146150fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff27827126826a269261ffffffffffff23b24d259fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffff1ea1df1c21c41c31b3ffffffffffff19619f1a8fff1e91de1bf1c11b21c0ffffffffffff19519e1a7ffffffffffffffffffffffffffffffffffffffffff2d72bf2b32b52a32b4ffffffffffff28828f29bffffffffffffffffffffffffffffffffffffffffff18517c17017215c171ffffffffffff13e148152fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff18417b16d16f16e15bffffffffffff
          else
            if p < 28 then
              if p < 27 then
                0x2d92e52f72a429c290292291289fffffffff26b272279282fff32731a30d30f30230efffffffff2c02d82e42f632731a30d30f30230efffffffff35f36b382390fff25c250240242230241ffffffffffff20020d21afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff25b24f23d23f23e22fffffffffffff1ff20c219ffffffffffffffffffffffffffffffffffffffffff340333324326325319ffffffffffff2f530130cffffffffffff
              else
                0xffffffffffffffffffffffffffffff25d251243245231244ffffffffffff20120e21bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2a529d29329529428afffffffff26c27327a283fff2a429c290292291289fffffffff2c1
            else
              if p < 29 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x5ce5cdffffff58158e59b5b25c35ea5e15d75d85ce5cdffffff58058d59a5b15c2fff56955e551553544552fff4e24f1500514522538ffffffffffffffffffffffffffffffffffffffffff56855d54f550545543fff4e34f250151552353956855d54f550545543fff4e14f04ff513521537ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    else
      if p < 45 then
        if p < 37 then
          if p < 33 then
            if p < 31 then
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ea5e15d75d8
            else
              if p < 32 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffff75174873b73d72c73cfffffffff70871071872375174873b73d72c73cfffffffff73e74975275afff6f26e46da6dc6db6d3fffffffff84885a86987b6f26e46da6dc6db6d3fffffffff6b56bd6c36cbffffffffffffffffffffffffffffffffffffffffff82281580880a8097fefffffffff7d27dc7e87f2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 35 then
              if p < 34 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ca6c26ba6bc6bb6b4ffffff69669c6a26a86aefff68167b67367567466efffffffff83484785986868167b67367567466efffffffff65465965e663fff8148077fb7fd7f17fcfffffffff7c47d17db7e7ffffffffffffffffffffffffffffffffffffffffff7a479b79279478b793fffffffff76576c77477effffffffffffffffffffffffffffffffffff
              else
                0xaabffffffffffffffffffffffffffffffffffffffffffa52a42a30a32a31a1effffffaacabdad3adfaeba52a42a30a32a31a1effffff9ab9c19d39e5a0cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff76b764758bbdbbcbb6fffffffffb98ba4baabb0ffffffffffffffffff
            else
              if p < 36 then
                0xfffffffffffffff0f7103fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0120c70ba0bb0ae0adfff07407b08408d09c0a50120c70ba0bb0ae0adfff07307a08308c09b0a4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaeaadead0ad2abcad1ffffffa6fa7fa8ea9e
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02b026121122116115fffffffffffffff0f810402b026121122116115
        else
          if p < 41 then
            if p < 39 then
              if p < 38 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 40 then
                0xfffffffff54c55a565ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff44b43a42842a41c429ffffffffffff3f4402410fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3153082fd3a838d3a7fff33033d35035c36837ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x64764263b63d63663cfffabfad5ae161b62663164764263b63d63663cffffffffffff96f980991fff43b42b41d41e412411ffffff3c63da3e83f640443b42b41d41e412411ffffff3c53d93e73f5403ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff59758a57b57d57c570fff
          else
            if p < 43 then
              if p < 42 then
                0xfffffffff73074174cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff76f76775c75e75d754ffffffffffff72f74074bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x85d84b84c839838ffffffffffff80d81882bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77076875f761755760fff
            else
              if p < 44 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff86e85f85085283b851ffffffffffff81081b82efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff86d85e84d84f84e83affffffffffff80f81a82dfff86c85d84b84c839838ffffffffffff80e81982c86c
              else
                0xffffffffffffffffffffffffffffffffffff9d79c59b39b59b49a0ffffffffffff96d97e98ffff9d59c39ad9af9ae99effffffffffffad4ae0aec9d59c39ad9af9ae99effffffffffff96b97c98dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if p < 52 then
          if p < 48 then
            if p < 46 then
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffff9d89c69b69b89a19b7ffffffffffff96e97f990fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaa1a91a82a84a72a83fffa0fa21a35a48a55a65ffffffffffffffffffffffffffffffffffffffffff9d69c49b09b299f9b1fffa10a22a3696c97d98efffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 47 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 50 then
              if p < 49 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff73272971e72071f716ffffffffffff6fe70670effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6d86d16c76c96c16c8ffffffffffff6ad6b36b9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 51 then
                0x867866858ffffffffffff820833846ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fa7f07e47e67da7e5ffffffffffff7ad7c37d0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff79178a77a77c77277bffffffffffff75776376afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xb7eb85b8cfff6e16d76ce6d06cf6c6fffbb896897998a99b9aa6e16d76ce6d06cf6c6ffffff6a66ac6b26b86c0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff91f9098f48f68e58f5ffffffffffff8a98ba8c8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88687a865
        else
          if p < 56 then
            if p < 54 then
              if p < 53 then
                0xffffffffffffffffffffffffffffff97095994394594492bfffffffff8df8ee8ff918ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff75674d742744731743fff6fd70570d71571d72875674d742744731743fffffffffb77
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff97195a94694892c947fffffffff8e08ef900919fffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 55 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffae4ad8ac3ac5ac4ab2fffffffffa76a88a98aa5fffae3ad7ac1ac2ab1ab0fffffffffa75a87a97aa4ae3ad7ac1ac2ab1ab0fffffffffa74a86a96aa3fffffffffffffffffffffffffffffffff
              else
                0xb84b8bfffbacba6b9cb9eb94b9dfffbb9bbfb75b7cb83b8affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbabba5b99b9bb9ab93fffffffffbf5c00c06c0cbabba5b99b9bb9ab93fffffffffb74b7bb82b89ffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 58 then
              if p < 57 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffae5ad9ac6ac8ab3ac7fffffffffa77a89a99aa6ffffffffffffffffffffffffffffffffffffffffff6e16d76ce6d06cf6c6fffbb896897998a99b9aafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbadba7b9fba1ba0b95fffffffffb76b7d
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 59 then
                0xb17fffffffffaf2afbb04b0dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88f884878a3da2aa29ffffff9bd9cd9dfa00a1888f884878a3da2aa29ffffff9bc9cc9de9ffa17ffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffadbacdab5ab7ab6aa8ffffffffffffa79a8ba9bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff936b3ab24b25b18b17fffffffffaf3afcb05b0e936b3ab24b25b18
  else
    if p < 90 then
      if p < 75 then
        if p < 67 then
          if p < 63 then
            if p < 61 then
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffadcaceab8abaaa9ab9ffffffffffffa7aa8ca9cffffffffffffffffffffffffffffffffffff
            else
              if p < 62 then
                0xfffffffffffffffffffffffffffffffffffffffffffffb7fb78b6fb71b68b70fffb23b39b42b4ab55b5db7fb78b6fb71b68b70ffffffffffffd71d7ad83fffb0cbeabe4be6be5be0ffffffdc1dcadd0dd5dddb0cbeabe4be6be5be0ffffffbc6bcdbd1bd8bdcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffc61c5cc55c57c4ec56ffffffffffffc3ac3fc44fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc60c5bc52c54c53c4dffffffffffffc39c3ec43fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 65 then
              if p < 64 then
                0xfffcfecf8cedceece7ce6ffffffffffffccdcd9ce0cfecf8cedceece7ce6ffffffffffffccccd8cdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffdeedf0df5dadda5d97d99d98d8fffffffffffffd6ed77d80fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffcf9cefcf1cf0ce8ffffffffffffccecdace1
            else
              if p < 66 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdafda7d9dd9fd9ed91ffffffffffffd70d79d82fffdaeda6d9ad9cd90d9bfffdbcdc2dcbd6fd78d81ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdadda5d97d99d98d8f
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd00cfacf2cf4ce9cf3ffffffffffffccfcdbce2ffffffffffffffffffffffffffffffffffffffffffb0cbeabe4be6be5be0fffdbbdc1dcadd0dd5ddd
        else
          if p < 71 then
            if p < 69 then
              if p < 68 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc9cc89c80c82c81c79ffffffffffffc67c6cc74ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc58c4fc45c47c40c46ffffffffffffc31c36c3bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffceadb0da8da9da1da0ffffffd6cd73d7cd85d93ceadb0da8da9da1da0ffffffd6bd72d7bd84d92fffce3cdccd0cd2cc9cd1ffffffffffffcb4cbbcc2ffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 70 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd30de2ddeddfdd7dd6ffffffffffffdc4dcddd2d30de2ddeddfdd7dd6ffffffffffffdc3dccdd1ffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 73 then
              if p < 72 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 74 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbacba6b9cb9eb94b9dfffbb9bbfb75b7cb83b8affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8b9a41a2ea2fa1da1cfffffffffffffff9e4a0b8b9a41a2ea2fa1da1cfffffffffffffff9e3a0affffffffffffffffffffffffffffffffffffffffffffffff
      else
        if p < 82 then
          if p < 78 then
            if p < 76 then
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff28c28527c27e27d275ffffff98999a5d35dd5e628c28527c27e27d275ffffff24725325e26526effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 77 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffff54853c52a52c52b518ffffffffffff5f960160954853c52a52c52b518ffffffffffff4e64f5504fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff54653a524526525516ffffffffffff5f75ff60754653a524526525516ffffffffffff4e44f3502ffffffffffffffffffffffffffffff
          else
            if p < 80 then
              if p < 79 then
                0x4e84f7506fff54953d52d52f51952effffffffffff4e74f650554953d52d52f51952effffffffffff5f8600608fff54753b527529517528ffffffffffff4e54f450354753b527529517528ffffffffffff5f65fe606fff5b85ad595596589588ffffffffffff56456f57a5b85ad595596589588ffffffffffff56356e579fff5b55a4591592587584ffffffffffff56256d5785b55a4591592587584ffffffffffff56056b576fffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff54b53f53253351d51cffffffffffff4eb4fa50954b53f53253351d51cffffffffffff4ea4f9508fff54a53e53053151b51affffffffffff4e94f850754a53e53053151b51affffffffffff
            else
              if p < 81 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffff33b32e48a48b47a479fffffffffffffff43844833b32e48a48b47a479fffffffffffffff437447fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2de2c640b40c3fe3fdfffffffff3c03ce3e23f02de2c640b40c3fe3fdfffffffff3bf3cd3e13effffffffffffffffffffffffffffffffff
        else
          if p < 86 then
            if p < 84 then
              if p < 83 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x06a058057056fff06305503f04703f080077070069053052051fff06105003d04503d07f07606f06804f04e04dfff06004c03c04403c02001d01a01701101000ffff01400e00500800501f01c01901600d00c00bfff01300a00400700425824c2394b1493492491fff4a249044a47c44afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 85 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff21820b1fe1f31dd1dc1dbfff1e81da1b11be1b1fffffffffffffffffffffffffffffffffffffff12711b10f0fd0d60d50d4fff0f10d30b40c10b42152081fb1f01d41d31d2fff1e51d11ae1b91aefffffffffffffffffffffffffffffffffffffff12511910d0fb0ce0cd0ccfff0ef0cb0b20bf0b208207907206b05c05b05afff064059040048040081078071
              else
                0xfff0f60e70b90c60b912b11f1131010e60e50e4fff0f50e30b80c50b812a11e1121000e20e10e0fff0f40df0b70c40b712911d1110ff0de0dd0dcfff0f30db0b60c30b612811c1100fe0da0d90d8fff0f20d70b50c20b521720a1fd1f21d91d81d7fff1e71d61b01bd1b012611a10e0fc0d20d10d0fff0f00cf0b30c00b32142071fa1ef1d01cf1cefff1e41cd1ad1b81adfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 88 then
              if p < 87 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff12c1201141020ea0e90e8
              else
                0x3613553c73b93ab39136f36e36dfff38336c3543603542f92e72db2c32ad2ac2abfff2b92aa29729f2972f82e62da2c22a92a82a7fff2b82a629629e296fffffffffffffffffffffffffffffffffffffff04603e95393d912911910fff92590f8e88f98e8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 89 then
                0x72571a71270a6fa6f96f8fff7026f76de6e66de6aa6a469e698689688687fff68f68667767d67764b64664163a63062f62efff63562d61a62561afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4c34b54a6497454453452fff48045142d43d42d4c44b64a7498458457456fff48145542e43e42e4c24b44a549645044f44efff47f44d42c43c42c3c83ba3ac392373372371fff384370355
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff97b96a95293c90e90d90cfff92490b8e78f88e787c86a85b849826825824fff83682380b81680b7af7a579c795782781780fff78c77f76d77576d7247197117096f66f56f4fff7016f36dd6e56dd6a96a369d697685684683fff68e68267667c67664a64564063962c62b62afff63462961962461987d86b85c84a82a829828fff83782780c81780c7b07a679d796786785784fff78d78376e77676e
    else
      if p < 105 then
        if p < 97 then
          if p < 93 then
            if p < 91 then
              0xfffffffffffffffffffffffffffa8fa80a70a60a46a45a44fffa53a43a1fa33a1f98b97a969951923922921fff93b9208f790a8f776b76475875073a739738fff74773772272b72232731a30d74f736735734fff74673372172a721fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 92 then
                0x106fff1171050ed0f90edfffffffffffffffffffffffffffffffffffffff0c90bd0b00a7095094093fff09e09207d08607d0c80bc0af0a609109008ffff09d08e07c08507cfffffffffffffffffffffffffffffffffffffff06605e04a042035034033fff03a03202502a02506505d04904103103002ffff03902e024029024fffffffffffffffffffffffffffffffffffffffb88b81b7ab73b62b61b60fffb6ab5fb4cb57b4cfffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x2e02cb2b02bc2b0fffffffffffffffffffffffffffffffffffffff31830b3002f42d62d52d4fff2e22d32b22be2b231730a2ff2f32d22d12d0fff2e12cf2b12bd2b1267260255249229228227fff23622620621320626625f254248225224223fff235222205212205ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff14213812e12410c10b10afff1181090ee0fa0ee19919025224622021f21efff23321d20321020314113712d123108107
          else
            if p < 95 then
              if p < 94 then
                0x67e68a67efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff61260e60a6025f25f15f0fff5fa5ef5de5e75defffffffffffffffffffffffffffffffffffffff53451e50a4fc4df4de4ddfff4ed4dc4c04ce4c0fffffffffffffffffffffffffffffffffffffff3d83c43b63a637e37d37cfff38c37b35b36735b3153082fd2f12ca2c92c8fff2df2c72af2bb2af3163092fe2f22ce2cd2ccfff
              else
                0xffffffffffffffffffffffffffffffffffffffffff7f77ed7e17d77c07bf7befff7ca7bd7a17aa7a17f67ec7e07d67bc7bb7bafff7c97b97a07a97a07f57eb7df7d57b87b77b6fff7c87b579f7a879f7f47ea7de7d47b47b37b2fff7c77b179e7a779effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff71c71470c7046ee6ed6ecfff6fc6eb6d66e06d671b71370b7036ea6e96e8fff6fb6e76d56df6d56b16ab6a569f693692691fff699690
            else
              if p < 96 then
                0x9c49b0b63b50b4fb4efffb58b4db3db45b3dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff94292a9178fe8de8dd8dcfff8ed8db8b08c18b09419299168fd8da8d98d8fff8ec8d78af8c08af9409289158fc8d68d58d4fff8eb8d38ae8bf8ae93f9279148fb8d28d18d0fff8ea8cf8ad8be8ad93e9269138fa8ce8cd8ccfff8e98cb8ac8bd8acfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x679669668667fff67166665c66165c64363e63763261f61e61dfff62761c6136176135f35e85df5d55bd5bc5bbfff5cb5ba5985af59855b54d54153550e50d50cfff51f50b4ee4fd4eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffae2ad6ac0aafa95a94a93fffaa2a92a73a85a73fffffffffffffffffffffffffffffffffffffffaadaa0a90a81a64a63a62fffa71a61a47a54a47fffffffffffffffffffffffffffffffffffffff9d6
        else
          if p < 101 then
            if p < 99 then
              if p < 98 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff69568c68067a66d66c66bfff67266a65d66265d64463f638633623622621fff6286206146186145f45e95e05d65c15c05bffff5cc5be5995b059955c54e542536512511510fff52050f4ef4fe4efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff69468b67f
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 100 then
                0x9ef9c89da9c8a57a4aa38a249ee9ed9ecfffa129eb9c79d99c7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8b28a489888d876875874fff8828738548618548b18a389788c872871870fff88186f8538608538047f87ee7e27ce7cd7ccfff7d87cb7ab7c17abffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xbcebc7b67b5cb54b49b38b37b36fffb41b35b15b22b15fffffffffffffffffffffffffffffffffffffffb66b5bb53b48b34b33b32fffb40b31b14b21b14b65b5ab52b47b30b2fb2efffb3fb2db13b20b13b64b59b51b46b2cb2bb2afffb3eb29b12b1fb12ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa5aa4da3ba279fa9f99f8fffa159f79ca9dc9caa59a4ca3aa269f69f59f4fffa149f39c99db9c9a58a4ba39a259f29f19f0fffa13
          else
            if p < 103 then
              if p < 102 then
                0xa5ba4ea3ca289fe9fd9fcfffa169fb9cb9dd9cb97295b94992d904903902fff91a9018e18f08e188e88387786284083f83efff85583d81d83081dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbebbe7be1bddbd5bd4bd3fffbd9bd2bc7
              else
                0xfffffffffffffffffffffffffffffffffa5ca4fa3ea2ba04a03a02fffa19a019ce9e09ceffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff99698597495d935934933fff94b93290691c90699598497395c93193092ffff94a92e90591b905fffffffffffffffffffffffffffffffffffffff88f884878863844843842fff85684181e83181efffffffffffffffffffffffffffffffffffffffb03afaaf1ae6accacbacafffadaac9aa7ab4aa7
            else
              if p < 104 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbb5bafba9ba3b91b90b8ffffb97b8eb80b87b80b56b4bb43b3bb1cb1bb1afffb26b19b06b0fb06acfabbaaaa9da7ea7da7cfffa8da7ba5ea6ea5effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa5da50a3fa2ca08a07a06fffa1aa059cf9e19cfffffff
              else
                0xfffffffffffffffffffffcc1cbacb3cacc9bc9ac99fffca2c98c7fc88c7fcc0cb9cb2cabc97c96c95fffca1c94c7ec87c7ecbfcb8cb1caac93c92c91fffca0c90c7dc86c7dcbecb7cb0ca9c8fc8ec8dfffc9fc8cc7cc85c7cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc30c2bc23c1ec14c13c12fffc19c11c02c08c02c2fc2ac22c1dc10c0fc0efffc18c0dc01c07c01be2bdebdabd6bcbbcabc9fffbcfbc8bc0bc4bc0ffffffffffff
      else
        if p < 112 then
          if p < 108 then
            if p < 106 then
              0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeade8de6de4ddcddbddafffde1dd9dcfdd4dcfd63d5cd55d4ed40d3fd3efffd47d3dd1fd27d1ffffffffffffffffffffffffffffffffffffffffd62d5bd54d4dd3cd3bd3afffd46d39d1ed26d1ed61d5ad53d4cd38d37d36fffd45d35d1dd25d1dd60d59d52d4bd34d33d32fffd44d31d1cd24d1cfffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 107 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1fc1ac15c09bfabf9bf8fffc03bf7bedbf2bedfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xdb9fffffffffffffffffffffffffffffffffffffffdb8db2dabda3d8dd8cd8bfffd95d8ad75d7ed75db7db1daada2d89d88d87fffd94d86d74d7dd74ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd5ed57d50d49d2fd2ed2dfffd42d2cd19d21d19d5dd56d4fd48d2bd2ad29fffd41d28d18d20d18ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 110 then
              if p < 109 then
                0xffffffffffffffffffffffffffffffffffffcfdcf7cecce5cd7cd6cd5fffcdecd4cc4ccbcc4c9ec8bc84c7bc71c70c6ffffc76c6ec64c69c64c42c3dc38c33c29c28c27fffc2ec26c1cc21c1cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe09e08e07e06e04e03e02fffe05e01dffe00dffdfadf9df8df7df4df3df2fffdf6df1deddefdedde3de0dd8dd3dc8dc7dc6fffdcedc5db9dbf
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff83281f8f28e38b88b78b6fff8c68b589b8a789bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd23d1bd14d0fd05d04d03fffd0ad02cf6cfccf6ccacc3cbccb5ca7ca6ca5fffcaeca4c8ac9dc8ac68c63c5ec59c4bc4ac49fffc50c48c3cc41c3cc20c1bc16c0abfebfdbfcfffc04bfbbeebf3beefff
            else
              if p < 111 then
                0x399398fff3ae3973753863753eb3dd3c93bb396395394fff3ad39337438537432b31e3133062ef2ee2edfff2fb2ec2c52dd2c532a31d3123052eb2ea2e9fff2fa2e82c42dc2c4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9c09a9999988966965964fff97796393894e9389bf9a8998987962961960fff97695f93794d937ffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffff5e55dc5d25c85ac5ab5aafff5b75a9586594586fffffffffffffffffffffffffffffffffffffff4c74b94aa49b464463462fff4844614314414315e35da5d05c55a35a25a1fff5b45a0583590583fffffffffffffffffffffffffffffffffffffff4c54b74a849945c45b45afff48245942f43f42f3ee3e03cc3be3a23a13a0fff3b039f3773883773ed3df3cb3bd39e39d39cfff3af39b3763873763ec3de3ca3bc39a
        else
          if p < 116 then
            if p < 114 then
              if p < 113 then
                0x46d4344444344c94bb4ac49d46c46b46afff4864694334434334c84ba4ab49c468467466fff4854654324424325e45db5d15c75a85a75a6fff5b65a55855935854c64b84a949a46045f45efff48345d4304404305e25d95cf5c459f59e59dfff5b359c58258f582fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffff41a40e4003f23d63d53d4fff3e43d33b43c23b441940d3ff3f13d23d13d0fff3e33cf3b33c13b3fffffffffffffffffffffffffffffffffffffff3a438a37936534d34c34bfff35934a32d33a32d3a3389378364349348347fff35834632c33932cfffffffffffffffffffffffffffffffffffffff4cc4be4af4a0478477476fff4894754364464364cb4bd4ae49f474473472fff4884714354454354ca4bc4ad49e47046f46efff487
            else
              if p < 115 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4db4cd4bf4b048f48e48dfff4a148c44947b449ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfff3aa38fffffffffffffffffffffffffffffffffffffffffff3a938effffffffffffffffffffffff19a191211204ffffff199190ffffff08707effffffffffff02b026ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff04603e009006fff
          else
            if p < 118 then
              if p < 117 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff04603effffffffffffffffffffffffffffff04603effffffffffffffffffffffffffffff04603efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffbc5bc104603effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff04603effffffffffffffffffffffffffffffffffffffffffffffff9e29d0ffffffffffffffffff91d907ffffff04603effffffffffffffffffffffff7c27ac04603efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 119 then
                0x2c6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff94f939ffffff8a889c83281fffffffffffff04603effffffffffffffffffffffff04603effffffffffffffffffbf4befffffff04603effffffffffffffffffffffffffffffffffffd7fd76ffffffffffffffffffd22d1afffffffffffffffffffff
              else
                0x4fb062fff04603effffffffffff04603e3c33b5ffffffffffff33b32effffffffffff2de

private def repPage (p : Nat) : Nat :=
  if p < 14 then
    if p < 7 then
      if p < 3 then
        if p < 1 then
          0x29e839d92ddf2dd211b911ac2a0e2a0129f429e708a811ba11ad2a0d2a0029f329e60311004f004e2a0c29ff29f229e503122dc42db72a0729fa3b9629ed29e003132dc32db62a0b2a0a2a092a0629fe29fd29fc29f9002829f129f029ef29ec29e429e329e229df03142dc22db52a0429f7398429ea29dd03152dc12db42a0329f6398329e929dc03162dbc2daf085a085900502dc02dbf2dbe2dbb2db32db22db12dae013d013739d42db92dac013e013839d32db82dab0002000108a529db29ce02ff29da29cd030029d929cc030129d829cb004d29d329c6002729d729d629d529d229ca29c929c829c5398229d029c3398129cf29c20858013101320000
        else
          if p < 2 then
            0x2adc2acf2a402ab52a192e142dfa120711fa2afe2af12ae42ad72aca2a3b2ab02a142e132df9005200512b022b012b002afd2af52af42af32af02ae82ae72ae62ae32adb2ada2ad92ad62ace2acd2acc2ac92a3f2a3e2a3d2a3a2ab42ab32ab22aaf2a182a172a162a1308ab2deb2dde11b32afb2aee2ae12ad42ac72a382aad2a1103232dea2ddd11b111b22afa2aed2ae02ad32ac62a372aac2a1003242de92ddc11bd11af085e085d085c085b03252de82ddb11b511a80155014f0149014303262de32dd611b611a901560150014a014400532de72de62de52de22dda2dd92dd82dd511b711aa000600050004000339da2de02dd311b811ab2a0f2a0229f5
          else
            0x033503290b5f0cb00c880c7a0abd0b360a6c0336032a0b5d0b5e0cae0cac0caf0c860c850c870c780c760c790abb0aba0abc0b340b320b350a6a0a690a6b0337032b0b690b5b0cad0c840c770ab90b330a680338032c0b610b540ca50c7d0c6f0ab20b2b0a61005600540b620b550ca60c7e0c700ab30b2c0a622e1f2e050b630b560ca70c7f0c710ab40b2d0a632e1e2e0400190018001700160015000a001300072e1d2e032b062af92aec2adf2ad22a432ab82a1c2e1c2e02120212032b052af82aeb2ade2ad12a422ab72a1b2e172dfd120e12002b042af72aea2add2ad02a412ab62a1a2e1b2e1a2e192e162e012e002dff2dfc120611f92b032af62ae9
      else
        if p < 5 then
          if p < 4 then
            0x0d212a5b2ac3098b2a342aa908b008ad000e00100020001f2a5a2ac2000d2a332aa80341032f0b1c0b450cf50ce72a552abd0af42a2e2aa3034203300b1b0b440cf40ce62a592a582a572a542ac12ac02abf2abc0af32a322a312a302a2d2aa72aa62aa52aa2034303310b190b170b1a0b420b410b430cf20cf10cf30ce40ce20ce52a522aba0af10af00af22a2b2aa0034403320b180b400cf00ce32a512ab90aef2a2a2a9f034503330b100b390ce90cdb08630ae80860005800550b110b3a0cea0cdc01730ae9016139e439de0b120b3b0ceb0cdd01740aea016239e339dd0011001d001c001b000b000f000808ae08ac0b600cb10c890c7b0abe0b370a6d
          else
            0x034a25bb25ba25bc02280d8c0d710c530351034b25b902290d8d0d720c52005a005925b2022a0d8e0d730c500c4f0c512e532e4625b30029002300220c4e2e522e4525b40df50d530d2b0abf0c4709950a6e0b1e2e512e4425b52e100df40d520d2a0ac00c4809940a6f0b1f2e502e4325b62e0f0df20df00df30d500d4e0d510d280d270d290ac10c49099209930a700b202e4b2e3e01092e0a099e0df10d4f0d26000c00140990000900122e4f2e4e2e4d2e4a2e422e412e402e3d00572e0e2e0d2e0c2e0909960de90d470d1f2a5d2ac509892a362aab2e482e3b39e22e0709970dea0d480d202a5c2ac4098a2a352aaa2e472e3a39e12e0609980deb0d49
        else
          if p < 6 then
            0x2e5e2e852e920817376237552bf02be30d7d0d620d062e6a2e5d2e842e910126376637653764376137593758375737542bef2be20d7e0d63001e2e652e582e7f2e8c3b80375f37522bee2be10d7f0d640ccc2e692e682e672e642e5c2e5b2e5a2e572e832e822e812e7e2e902e8f2e8e2e8b3b7f375e37512bed2be00d800d650ccb2e622e552e7c2e8909632be82bdb002600250cc90cc70cca2e612e542e7b2e8807732bec2beb2bea2be72bdf2bde2bdd2bda0d970d7c0cc808b208b107742be52bd80d960d7b0cc0034d0347010b2be42bd70d940d930d950d790d780d7a0cc1034e034825be08810d920d770cc2034f034925bd02270d8b0d70001a0350
          else
            0x139b2e9d2e9c2e9b2e98082838c738ba379237853778376b2c062c052c042c012bf92bf82bf72bf40d5703590353139c2e96082938c638b9096509642bff2bf20d58035a0354139d2e95082a38c138b4077f07792bfe2bf10021035b0355139e08b7012938c538c438c338c038b838b738b638b30780077a08830882098c0d10035c0356139f036b3b8638be38b1010d010c0233022d00240d0f035d035713a0036c3b8538bd38b0376a375d0234022e0d6e0d0d0d0c0d0e005c005b005e005f097e3769375c0235022f0d6d0d0b2e6d2e602e872e9408153768375b023602300d6b0d690d6c0d042e6c2e5f2e862e9308163767375a002b002a0d6a0d052e6b
    else
      if p < 10 then
        if p < 8 then
          0x38e128a0289201110110010f010e0241023b1459144c13d3084938ed38e02898288b379e3791378437770242023c145a144d0060012e38e838db2899288c379d379037833776002d002c145b144e2ea1012c38ec38eb38ea38e738df38de38dd38da289a288d379c378f378237752c0a2bfd145c144f2ea03b8c38e538d8289b288e379b378e378137742c092bfc0065005d2e9f3b8b38e438d70128012737963789377c376f2c082bfb39fe39ee13a413a22e9e098138c938bc379a379937983795378d378c378b37883780377f377e377b377337723771376e2c072bfa0d5539fd39ed13a32e99082738c838bb379337863779376c2c022bf50d5608b408b3
        else
          if p < 9 then
            0x2c0f0081006129b6391928f128e3389e389d389c389938913890388f388c388438833882387f3877387638753872386a38693868386537ce37cd37cc37c93850384f384e384b37a737a637a537a22c202c1f2c1e2c1b2c2d2c2c2c2b2c282c132c122c112c0e006613dd29b5391828e928dc3897388a387d3870386337c7384937a02c192c262c0c145713dc098628ea28dd38963889387c386f386237c63848379f2c182c252c0b145613da13d813db0845012b012a0969096809670966088508841454145513d9084638f038e307970791078b0785023f02391460145213d1084738ef38e22894289507980792078c07860240023a1458144b13d2084838ee
          else
            0x0eb7309e30502eb83b9727a62799278b277e277026dc2755268b0ec50ee00eb8309d304f2eb3012f27a7279a278c277f277126dd2756268c0ec60ee10eb908d92eb72eb62eb52eb23924012501240123012201210115011f0112002f0030002e04372eb0392338a238953888387b386e37d2385437ab2c242c312c1704382eaf392238a138943887387a386d37d1385337aa2c232c302c16043908b929be392138a0389338863879386c37d0385237a92c222c2f2c15043a037729b9391c389f389238853878386b37cf385137a82c212c2e2c14043b037829bd29bc29bb29b83920391f391e391b28e528e6389a388d38803873386637ca384c37a32c1c2c29
      else
        if p < 12 then
          if p < 11 then
            0x0461043d1403140214042739272c271e096e2711096b003200310462043e1401273a272d271f07b5271207a30ee80ec00088008213fa273b272e272007b6271307a40ee70ebf30a9305b13fb011d011c011b0116011a01130ee50ee30ee60ebd0ebe30a8305a13fc27a42789277b26e7276026960ec90ee40ebb30a73059006227a32788277a26e6275f26950ec10edc0eb430a630582ebb27a127a22786278727782776277926e426e326e5275d275b275e2693269226940ec20edd0eb530a130532eba27ad279f27922784277726e2275c26910ec30ede0eb630a530a430a330a030573056305530522eb927a52798278a277d276f26db2754268a0ec40edf
          else
            0x269827480266008900832ecd26ea276426992749003330b630682ed12ed02ecf2ecc011701200114011e0ef630b530672eca25bf37ec386137c538470ef530b430662ec925c037eb386037c438460ef30ef430b3306508bb25c137ea385f37c338450eff0ef130ae30600383011937e9385e011837c238440ef70eea30b230b130b030ad306430633062305f0384273837e43859271d37bd383f0ef80eeb30ab305d0063273737e837e737e637e3385d385c385b3858271c37c137c037bf37bc384338423841383e0ef90eec30aa305c14062735273637e13856271a271b37ba383c0efa0eed08e008da140527412733272637e03855271837b9383b0efb0eee
        else
          if p < 13 then
            0x30802efd2c672ca810c030cd307f08bf2c662ca710be10bd10bf30c8307a039b088c10bc30cc30cb30ca30c7307e307d307c3079039c026910b530c53077039d026a10b630c43076039e026b10b708e208dc039f026c10b8046d044903a000340039046e044a00672c652ca6008a0084147f2c642ca530c33075147e2c632ca430c23074147c147a147d2c622ca330c13073147b2c5d2c9e30c0307214732c612c602c5f2c5c2ca22ca12ca02c9d30bb306d14742c5a2c9b30bf30be30bd30ba30713070306f306c14752c592c9a30b8306a0064088b30b730692ed5026308e108db2ed40264046704432ed326e82762269727470265046804442ed226e92763
          else
            0x02d118d61a0f2f1b2f0e2c7b2c7a2c792c762cbc2cbb2cba2cb7105502d20090009b2f1f2f1e2f1d2f1a2f122f112f102f0d2c742cb5105402d3008f19ee2f182f0b2c732cb410521051105302d418b719ed2f172f0a088d1050004518b619eb19ea19ec08c0026f104910dc18b418b218b519e903a10270104a10db18b319e203a20271104b10d910d810da18ab19e300680272104c10d718ac19e42f090035003a10d018ad19e52f082c722cb310d1008e19e62f072c712cb210d2008d00872f062c702cb110d3008b00852f012c6f2cb010d430d030822f052f042f032f002c6a2cab004430cf30812efe2c6e2c6d2c6c2c692caf2cae2cad2caa10c130ce
  else
    if p < 21 then
      if p < 17 then
        if p < 15 then
          0x2cc4108c09991920191e192104dc006c006b2c812cc2108d0047191f04dd150614de2c802cc1108e2d5c191704de150514dd088e108f2d5b1918009c15031501150414db14da14dc0275106400412d5a19191a16150214d902761065107d2d592d4c00921a1514fa14d202771066107c2d542d4700911a131a111a1414fb14d302781067107a1078107b2d582d572d562d532d4b2d4a2d492d4618e01a1214fc14d40036003b10792d512d4418df1a0a006a00692c7f2cc010712d502d4318dd18dc18de1a0b2f232f162c7e2cbf1072089d18db1a0c2f222f152c7d2cbe107302cf18d41a0d2f212f142c7c2cbd107402d018d51a0e2f202f132c772cb80040
        else
          if p < 16 then
            0x088f103510b010ae10b11959056431b92f712f642f572f4a027b102e10af1958056531b82f702f632f562f49027c102f10a7195619541957056631b72f6f2f622f552f48027d103010a81955056731b22f6e2f612f542f47027e103110a9194d00b331b631b531b431b12f692f5c2f4f2f420037003c10aa194e3a9a31af2f6d2f6c2f6b2f682f602f5f2f5e2f5b2f532f522f512f4e2f462f452f442f412c8c2ccd0042194f3a9931ae2f662f592f4c2f3f2c8b2ccc1098009408f42f652f582f4b2f3e2c8a2ccb1097009304d908c408c32c892cca109510931096192304da03b903b32c842cc51094192204db03ba03b42c882c872c862c832cc92cc82cc7
          else
            0x007200712c992cda105619810744332432e331d031cf31ce31cb31c331c231c131be15c3159b15802c982cd9105710c2197f197e19800745332332e231c931bc15c2159a157f2c972cd8105810c3197d0746331e32dd31c831bb15c015be15c1159815971599157d157e2c962cd7105910c419760103332233213320331d32e132e032df32dc08f515bf15961589157b2c912cd2003f10c519773b3a331b32da04df15b7158f158115742c952c942c932c902cd62cd52cd42cd1103a004319783b39331a32d904e015b81590158215752c8e2ccf103910b30096090b009d15b91591158315762c8d2cce10371036103810b20095056331ba0070006f006e006d
      else
        if p < 19 then
          if p < 18 then
            0x1a6a2fd62fc92fbc2faf2fa22bbe2cdc2d5d19c219c019c3075036e6091132e71a931a6b2fd12fc42fb72faa2f9d2bbd2cdb089519c1075136e5058732e61a941a6c2fd52fd42fd32fd02fc82fc72fc62fc32fbb2fba2fb92fb62fae2fad2fac2fa92fa12fa02f9f2f9c0890029f19b9010536e00588090c009f009e2fce2fc12fb42fa72f9a028102a019ba010436e436e336e236df0589056931d431c72fcd2fc02fb32fa62f99028202a119bb3b3c36dd058a056a31d331c608cb08ca08c9028302a200983b3b36dc00b900b431d231c503e303dd03d7028402a30097095b332632e531d131c403e403de03d80038003d19820743332532e431cc31bf0073
          else
            0x16e116681690164d2ce72d6819f2010a3721371405a2334b333e32f21a9d1a75146816e216691691164e2ce62d6719f301063725372437233720371837173716371305a3334a333d32f11a9c1a74007800770076007500742bc72ce52d66009a3b40371e371100bd3345333832f01a9a1a981a9b1a721a711a732fd92fcc2fbf2fb22fa52bc62ce42d6100993b3f371d371000ba3349334833473344333c333b333a333732ef1a991a702fd82fcb2fbe2fb12fa42bc12cdf2d652d642d632d6019c5095d3aa83342333532ea1a911a692fd72fca2fbd2fb02fa32bc52bc42bc32bc02ce32ce22ce12cde2d5e19c4074f3aa73341333432ee32ed32ec32e91a92
        else
          if p < 20 then
            0x1d0d32fb32fa32f932f6321e321d321c321932113210320f320c32043203320231ff31f731f631f531f2007e007a007b007902a51158251e25113ab0338333691d1b1d0e32f43217320a31fd31f016ec1673169b165802a61159010801073aaf338233681d1c1d0f32f33216320931fc31ef16eb1672169a165702a7115a3729371c09151d1d1d10090d08f908f816e916e716ea1670166f167116981696169916551654165602a8115b19ef3728371b059f00bc00bb056f04f704f116e8166e1697165302a9004819f025c23727371a05a0334d3340057004f804f2146616e01667168f164c003e2d6919f125c33726371905a1334c333f00b500a100a01467
          else
            0x118233b133b033af33ac1e0e1dcb05761c441b291b1b1b0e302816b230122d74118333aa00c100bf00b600a500a400a300a208d616aa30163015301430112d73004a33a9338e337432ff32223215320831fb042516ab300f2d6e1163091b338d337332fe32213214320731fa042616ac300e2d722d712d702d6d1162251b05c3338c33721d1532fd32203213320631f90427169216ad08d12d6b1160115f11612519251a05c4338b33711d211d1332fc321f3212320531f80428169316ae04072d6a115e2525251700c33386336c1d191d0c32f7321a320d320031f30429169416af040808961157251d251000be338a3389338833853370336f336e336b1d1a
    else
      if p < 25 then
        if p < 23 then
          if p < 22 then
            0x042e02f8091c1d871d7a330b0558051c0516042f004b05c91d881d7b330a00b100a700a6007f16591164118b05ca00c200c033091c4d1b321b1730341476165a1165118a00c41e181dd533041c4c1b311b1630331477165b116611881186118933b51e171dd433083307330633031c4a1c481c4b1b2f1b2e1b301b141b1530321478007d1167118733b41e151e131e161dd21dd11dd333011c491b2d1b201b123031007c301a1168117f33b31e141dd033001c411b261b181b0b302c16b630190049118033b21e0c1dc9090e1c421b271b191b0c3030302f302e302b16b530182d76118133ad1e0d1dca05751c431b281b1a1b0d302916b316b116b430172d75
          else
            0x1ef019ff1c001bf21b942d9b091d1eef1a001c011bf31b952d9a05cf1eed1eeb1eee00ac00aa00a900a82d9505d01eec327d3263325632492ffd2d992d982d972d9400c51ee4327c3262325532482ff82d9233c21ee5327b3261325432472ffc2ffb2ffa2ff72d9133c11ee6327a3260325332462ff508a333c01ee73275325b324e32412ff402f333bf1d831ee83279327832773274325f325e325d325a325232513250324d324532443243324008d702f433ba1d811d821ee932723258324b323e042b02f533be33bd33bc33b91d8d1d7f00c932713257324a323d042c02f633b71d851d7800b7090908ff08fe042d02f733b61d861d79330c0557051b0515
        else
          if p < 24 then
            0x00f73689368836873684353735363535353209231ba23b223682353005f300ad3b213681352f05f4328a1ec7093900cb32891ec51ec41ec60677341032881ec30678340f32871ebc0679340e32821ebd067a340d32863285328432811ebe067b3408327f1ebf00e1340c340b340a3407327e1ec03af63405090300c83af534041bf40533110f110e00c609221bf51c2b0534110d33cf05ed00af00ae00ab110633ce05ee1c0a1bfc1b9e110733cd05ef1c091bfb1b9d110833cc05f01c071c061c081bf91bf71bfa1b9b1b9a1b9c110933c705f11c051bf81b99004c33cb33ca33c933c605f219fd1bfe1bf01b922d9d33c400ca19fe1bff1bf11b932d9c33c3
          else
            0x346c345f345234453663071f21d209270926365e072021cb060b0605366236613660365d00fd21cc060c0606365b369a21cd00cf00ce365a369900e51f771f4f0950369800e41f761f4e0701369721ae1f741f721f751f4c1f4b1f4d0702369221ad1f731f4a00f8369636953694369121ab21a921ac1f6b1f433659368f21aa1f6c1f443658368e21a21f6d1f453657095421a300cd00cc3656071921a4342a341d3651071a00e33429341c365536543653365000fc00e23428341b364e368d353b3427341a364d368c353a34223415094f368b3539342634253424342134193418341734141b9f06fb368a3538341f34121ba006fc36853533341e34111ba1
      else
        if p < 27 then
          if p < 26 then
            0x200c1ff1367336a906aa2126200b1ff0367236a800e921242122212520092008200a1fee1fef3671095600e8212320071ffa1fec36700725221a211b20001ff21fe5366b07262219211c20011ff31fe6366f366e366d366a00fe221722152218211d20021ff41fe7366836a7221600d300d200d100d0366736a6220e3478346b345e3451095136a5220f3477346a345d3450070736a4221034763469345c344f0708369f00e734753468345b344e00f936a336a236a1369e00e634703463345634493666369c21d7347434733472346f3467346634653462345a345934583455344d344c344b34483665369b21d6346d3460345334463664095521d421d321d5
          else
            0x3b1035e635d9222b221e1ed820d920cb206d3b0f35e535d8222c221f1ed920da20cc206e0945222d222000da00d800d700d606bf00ec00eb34d334b934ac349f06c035bd35b034d234b834ab349e06c135bc35af34d134b734aa349d06c235bb35ae34d034b634a9349c06c335ba35ad34cb34b134a4349700ed35b535a834cf34ce34cd34ca34b534b434b334b034a834a734a634a3349b349a3499349600ea35b935b835b735b435ac35ab35aa35a734c834ae34a1349436b43b0835b235a534c734ad34a0349336b33b0735b135a40937092d092c36b20941066b062f062936b106a7066c0630062a36ac06a800df00d500d436b036af36ae36ab06a92127
        else
          if p < 28 then
            0x3619094b06e306e400f3361836173616361536102079361436133612360f207a360d207b360c00db094a34e006dd34df06de34de00f234dd360b229334d8360a22912292210034dc34db34da34d73609229d228f210134d5360822952288210234d436032296228920cd2103093136073606360536022297228a20ce21040647360000f000ef20cf2105064835ff35f135e400dd00dc00d9094935f035e3222720e420d6207806d735ef35e22225222620e320d5207706d835ee35e12231222320e120e020e220d320d120d420752074207600f135e935dc2229221c20df20d2207300ee35ed35ec35eb35e835e035df35de35db222a221d1ed720d820ca206c
          else
            0x00f600f43625362436233622361d36213620361f361c361a

private def classNumber (q : Fin (original.states + 1)) : Nat :=
  Nat.shiftRight (classPage (q.val / 128)) (12 * (q.val % 128)) % 4096

private abbrev live (q : Fin (original.states + 1)) : Prop := classNumber q < 3596

private def image (q : Fin (original.states + 1)) : Fin 3596 :=
  if h : live q then ⟨classNumber q, h⟩ else 0

private def representative (c : Fin 3596) : Fin (original.states + 1) :=
  let x := Nat.shiftRight (repPage (c.val / 128)) (16 * (c.val % 128)) % 65536
  ⟨x % (original.states + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private def successorOK : Instruction (original.states + 1) → Bool
  | .halt _ => true
  | .step _ _ q => decide (live q)

/-- Check the actual controller's instruction, including the decision at a
halt and all three fields at a move. A representative agrees with itself. -/
private def edgeOK (q : Fin (original.states + 1)) (a : Symbol) : Bool :=
  let i := original.code q a
  successorOK i &&
    (if q = representative (image q) then true
     else decide ((original.code (representative (image q)) a).mapState image = i.mapState image))

private def rowOK (n : Nat) : Bool :=
  if h : n < original.states + 1 then
    let q : Fin (original.states + 1) := ⟨n, h⟩
    if live q then
      edgeOK q .blank && edgeOK q (.bit false) && edgeOK q (.bit true) && edgeOK q .sep
    else true
  else false

private def Checked (lo width : Nat) : Prop := ∀ i, i < width → rowOK (lo + i) = true

private theorem block (lo width : Nat)
    (h : (List.range width).all (fun i => rowOK (lo + i)) = true) : Checked lo width :=
  fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem join (lo left right : Nat)
    (h₁ : Checked lo left) (h₂ : Checked (lo + left) right) :
    Checked lo (left + right) := by
  intro i hi
  by_cases h : i < left
  · exact h₁ i h
  · have eq : lo + i = lo + left + (i - left) := by omega
    rw [eq]
    exact h₂ (i - left) (by omega)

-- Divide the kernel checks into bounded intervals. Their union is the
-- entire original control index space, including the unused product slots.
private theorem allRows : Checked 0 15256 :=
  (join 0 7680 7576
    (join 0 3840 3840
      (join 0 1920 1920
        (join 0 896 1024
          (join 0 384 512
            (join 0 128 256
              (block 0 128 (by decide +kernel))
              (join 128 128 128
                (block 128 128 (by decide +kernel))
                (block 256 128 (by decide +kernel))))
            (join 384 256 256
              (join 384 128 128
                (block 384 128 (by decide +kernel))
                (block 512 128 (by decide +kernel)))
              (join 640 128 128
                (block 640 128 (by decide +kernel))
                (block 768 128 (by decide +kernel)))))
          (join 896 512 512
            (join 896 256 256
              (join 896 128 128
                (block 896 128 (by decide +kernel))
                (block 1024 128 (by decide +kernel)))
              (join 1152 128 128
                (block 1152 128 (by decide +kernel))
                (block 1280 128 (by decide +kernel))))
            (join 1408 256 256
              (join 1408 128 128
                (block 1408 128 (by decide +kernel))
                (block 1536 128 (by decide +kernel)))
              (join 1664 128 128
                (block 1664 128 (by decide +kernel))
                (block 1792 128 (by decide +kernel))))))
        (join 1920 896 1024
          (join 1920 384 512
            (join 1920 128 256
              (block 1920 128 (by decide +kernel))
              (join 2048 128 128
                (block 2048 128 (by decide +kernel))
                (block 2176 128 (by decide +kernel))))
            (join 2304 256 256
              (join 2304 128 128
                (block 2304 128 (by decide +kernel))
                (block 2432 128 (by decide +kernel)))
              (join 2560 128 128
                (block 2560 128 (by decide +kernel))
                (block 2688 128 (by decide +kernel)))))
          (join 2816 512 512
            (join 2816 256 256
              (join 2816 128 128
                (block 2816 128 (by decide +kernel))
                (block 2944 128 (by decide +kernel)))
              (join 3072 128 128
                (block 3072 128 (by decide +kernel))
                (block 3200 128 (by decide +kernel))))
            (join 3328 256 256
              (join 3328 128 128
                (block 3328 128 (by decide +kernel))
                (block 3456 128 (by decide +kernel)))
              (join 3584 128 128
                (block 3584 128 (by decide +kernel))
                (block 3712 128 (by decide +kernel)))))))
      (join 3840 1920 1920
        (join 3840 896 1024
          (join 3840 384 512
            (join 3840 128 256
              (block 3840 128 (by decide +kernel))
              (join 3968 128 128
                (block 3968 128 (by decide +kernel))
                (block 4096 128 (by decide +kernel))))
            (join 4224 256 256
              (join 4224 128 128
                (block 4224 128 (by decide +kernel))
                (block 4352 128 (by decide +kernel)))
              (join 4480 128 128
                (block 4480 128 (by decide +kernel))
                (block 4608 128 (by decide +kernel)))))
          (join 4736 512 512
            (join 4736 256 256
              (join 4736 128 128
                (block 4736 128 (by decide +kernel))
                (block 4864 128 (by decide +kernel)))
              (join 4992 128 128
                (block 4992 128 (by decide +kernel))
                (block 5120 128 (by decide +kernel))))
            (join 5248 256 256
              (join 5248 128 128
                (block 5248 128 (by decide +kernel))
                (block 5376 128 (by decide +kernel)))
              (join 5504 128 128
                (block 5504 128 (by decide +kernel))
                (block 5632 128 (by decide +kernel))))))
        (join 5760 896 1024
          (join 5760 384 512
            (join 5760 128 256
              (block 5760 128 (by decide +kernel))
              (join 5888 128 128
                (block 5888 128 (by decide +kernel))
                (block 6016 128 (by decide +kernel))))
            (join 6144 256 256
              (join 6144 128 128
                (block 6144 128 (by decide +kernel))
                (block 6272 128 (by decide +kernel)))
              (join 6400 128 128
                (block 6400 128 (by decide +kernel))
                (block 6528 128 (by decide +kernel)))))
          (join 6656 512 512
            (join 6656 256 256
              (join 6656 128 128
                (block 6656 128 (by decide +kernel))
                (block 6784 128 (by decide +kernel)))
              (join 6912 128 128
                (block 6912 128 (by decide +kernel))
                (block 7040 128 (by decide +kernel))))
            (join 7168 256 256
              (join 7168 128 128
                (block 7168 128 (by decide +kernel))
                (block 7296 128 (by decide +kernel)))
              (join 7424 128 128
                (block 7424 128 (by decide +kernel))
                (block 7552 128 (by decide +kernel))))))))
    (join 7680 3840 3736
      (join 7680 1920 1920
        (join 7680 896 1024
          (join 7680 384 512
            (join 7680 128 256
              (block 7680 128 (by decide +kernel))
              (join 7808 128 128
                (block 7808 128 (by decide +kernel))
                (block 7936 128 (by decide +kernel))))
            (join 8064 256 256
              (join 8064 128 128
                (block 8064 128 (by decide +kernel))
                (block 8192 128 (by decide +kernel)))
              (join 8320 128 128
                (block 8320 128 (by decide +kernel))
                (block 8448 128 (by decide +kernel)))))
          (join 8576 512 512
            (join 8576 256 256
              (join 8576 128 128
                (block 8576 128 (by decide +kernel))
                (block 8704 128 (by decide +kernel)))
              (join 8832 128 128
                (block 8832 128 (by decide +kernel))
                (block 8960 128 (by decide +kernel))))
            (join 9088 256 256
              (join 9088 128 128
                (block 9088 128 (by decide +kernel))
                (block 9216 128 (by decide +kernel)))
              (join 9344 128 128
                (block 9344 128 (by decide +kernel))
                (block 9472 128 (by decide +kernel))))))
        (join 9600 896 1024
          (join 9600 384 512
            (join 9600 128 256
              (block 9600 128 (by decide +kernel))
              (join 9728 128 128
                (block 9728 128 (by decide +kernel))
                (block 9856 128 (by decide +kernel))))
            (join 9984 256 256
              (join 9984 128 128
                (block 9984 128 (by decide +kernel))
                (block 10112 128 (by decide +kernel)))
              (join 10240 128 128
                (block 10240 128 (by decide +kernel))
                (block 10368 128 (by decide +kernel)))))
          (join 10496 512 512
            (join 10496 256 256
              (join 10496 128 128
                (block 10496 128 (by decide +kernel))
                (block 10624 128 (by decide +kernel)))
              (join 10752 128 128
                (block 10752 128 (by decide +kernel))
                (block 10880 128 (by decide +kernel))))
            (join 11008 256 256
              (join 11008 128 128
                (block 11008 128 (by decide +kernel))
                (block 11136 128 (by decide +kernel)))
              (join 11264 128 128
                (block 11264 128 (by decide +kernel))
                (block 11392 128 (by decide +kernel)))))))
      (join 11520 1920 1816
        (join 11520 896 1024
          (join 11520 384 512
            (join 11520 128 256
              (block 11520 128 (by decide +kernel))
              (join 11648 128 128
                (block 11648 128 (by decide +kernel))
                (block 11776 128 (by decide +kernel))))
            (join 11904 256 256
              (join 11904 128 128
                (block 11904 128 (by decide +kernel))
                (block 12032 128 (by decide +kernel)))
              (join 12160 128 128
                (block 12160 128 (by decide +kernel))
                (block 12288 128 (by decide +kernel)))))
          (join 12416 512 512
            (join 12416 256 256
              (join 12416 128 128
                (block 12416 128 (by decide +kernel))
                (block 12544 128 (by decide +kernel)))
              (join 12672 128 128
                (block 12672 128 (by decide +kernel))
                (block 12800 128 (by decide +kernel))))
            (join 12928 256 256
              (join 12928 128 128
                (block 12928 128 (by decide +kernel))
                (block 13056 128 (by decide +kernel)))
              (join 13184 128 128
                (block 13184 128 (by decide +kernel))
                (block 13312 128 (by decide +kernel))))))
        (join 13440 896 920
          (join 13440 384 512
            (join 13440 128 256
              (block 13440 128 (by decide +kernel))
              (join 13568 128 128
                (block 13568 128 (by decide +kernel))
                (block 13696 128 (by decide +kernel))))
            (join 13824 256 256
              (join 13824 128 128
                (block 13824 128 (by decide +kernel))
                (block 13952 128 (by decide +kernel)))
              (join 14080 128 128
                (block 14080 128 (by decide +kernel))
                (block 14208 128 (by decide +kernel)))))
          (join 14336 512 408
            (join 14336 256 256
              (join 14336 128 128
                (block 14336 128 (by decide +kernel))
                (block 14464 128 (by decide +kernel)))
              (join 14592 128 128
                (block 14592 128 (by decide +kernel))
                (block 14720 128 (by decide +kernel))))
            (join 14848 256 152
              (join 14848 128 128
                (block 14848 128 (by decide +kernel))
                (block 14976 128 (by decide +kernel)))
              (join 15104 128 24
                (block 15104 128 (by decide +kernel))
                (block 15232 24 (by decide +kernel)))))))))

private theorem checkedEdge (q : Fin (original.states + 1)) (hq : live q) (a : Symbol) :
    edgeOK q a = true := by
  have hi : q.val < 15256 := q.isLt
  have row := allRows q.val hi
  simp only [Nat.zero_add, rowOK, dite_eq_left q.isLt, Fin.eta, ite_eq_left hq,
    Bool.and_eq_true] at row
  cases a with
  | blank => exact row.1.1.1
  | bit b =>
    cases b
    · exact row.1.1.2
    · exact row.1.2
  | sep => exact row.2

/-- The input data are checked against the original instruction table before
they are used as a proof-carrying control quotient. -/
def certificate : QuotientTable original where
  live := live
  image := image
  representative := representative
  startLive := by decide +kernel
  startZero := by decide +kernel
  closed := by
    intro q hq a w d next hs
    have h := checkedEdge q hq a
    simp only [edgeOK, Bool.and_eq_true, hs, successorOK, decide_eq_true_eq] at h
    exact h.1
  agrees := by
    intro q hq a
    by_cases eq : q = representative (image q)
    · rw [← eq]
    · have h := checkedEdge q hq a
      simp only [edgeOK, Bool.and_eq_true, ite_eq_right eq, decide_eq_true_eq] at h
      exact h.2

def compact : Machine := quotientMachine original certificate

/-- The word table has 3596 states, four symbols per state and two words per
instruction. The loader here starts from the home tape, not the bit loader. -/
def network : WordNetwork.Program 3596 := WordNetwork.compile compact (by decide)


def source (word : Word) : Complexity.Config original :=
  ⟨original.start, Complexity.StackEncoding.homeTape
    (Complexity.StackMachine.initial machine word).registers⟩

def load (word : Word) : WordNetwork.Config :=
  WordNetwork.encodeConfig compact (by decide) ⟨0, (source word).tape⟩

def budget (word : Word) (steps : Nat) : Nat :=
  steps * Complexity.StackSimulation.instructionBudget machine (word.length + steps)

private theorem original_output (word : Word) (steps fuel : Nat)
    (out : Bool × Complexity.StackMachine.Registers 4)
    (hr : Complexity.StackMachine.runInput machine steps word = some out)
    (enough : budget word steps ≤ fuel) :
    ∃ t : Tape, Complexity.run original fuel (source word) = some (out.1, t) ∧
      t.output = out.2 0 := by
  have room : Complexity.StackSimulation.Room
      (Complexity.StackMachine.initial machine word).registers steps (word.length + steps) := by
    intro j
    by_cases h : j = 0 <;> simp [Complexity.StackMachine.initial, h]
  have sim := Complexity.StackSimulation.controller_simulates machine steps
    (Complexity.StackMachine.initial machine word) out hr (word.length + steps) room
    (source word).tape (Tape.Equivalent.refl _)
  obtain ⟨time, ⟨decision, t⟩, bound, run, observed⟩ := sim
  have hb : decision = out.1 := observed.1
  subst decision
  exact ⟨t, Complexity.run_mono original (Nat.le_trans bound enough) (source word)
    (out.1, t) run, observed.2⟩

abbrev Observation := Option (WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape))

/-- Keep the physical observation for every fuel, and transfer any successful
or rejecting stack halt using the sufficient single-tape budget. -/
def Matches (fuel : Nat) (word : Word) (observed : Observation) : Prop :=
  observed = (Complexity.run original fuel (source word)).map
    (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t)) ∧
  ∀ steps (out : Bool × Complexity.StackMachine.Registers 4),
    Complexity.StackMachine.runInput machine steps word = some out →
    budget word steps ≤ fuel → ∃ t : Tape,
      observed = some (.inr (out.1, WordNetwork.encodeTape t)) ∧ t.output = out.2 0

/-- The quotient preserves each physical tape observation at the same fuel,
including explicit blanks, the head position and fuel exhaustion. -/
theorem loop_run (fuel : Nat) (word : Word) :
    Matches fuel word (WordNetwork.run network fuel (load word)) := by
  have same : WordNetwork.run network fuel (load word) =
      (Complexity.run original fuel (source word)).map
        (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t)) := by
    have h := WordNetwork.run_encode compact (by decide) fuel ⟨0, (source word).tape⟩
    have hh := preserve original certificate fuel original.start (source word).tape
      certificate.startLive
    rw [certificate.startZero] at hh
    have encoded := congrArg (fun o : Option (Bool × Tape) =>
      (o.map (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t)) : Observation)) hh
    exact h.trans encoded
  refine ⟨same, ?_⟩
  intro steps out hr enough
  obtain ⟨t, run, output⟩ := original_output word steps fuel out hr enough
  exact ⟨t, by rw [same, run]; rfl, output⟩

end D5.S0.Rewriting.TypedSKSharedLoop
