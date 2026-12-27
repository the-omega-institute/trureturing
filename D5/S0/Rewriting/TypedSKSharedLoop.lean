/- GID: D5/S0/Rewriting/TypedSKSharedLoop
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKSharedLoop
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/Rewriting/TypedSKSharedLoop.loop_run; instance=D5/S0/Rewriting/TypedSKSharedLoop.certificate
   digest: One shared SK control loop has a checked four-symbol quotient on a home tape. -/

import D5.S0.Rewriting.TypedSKSharedQuotientData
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
