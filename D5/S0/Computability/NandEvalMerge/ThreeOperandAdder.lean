/- GID: D5/S0/Computability/NandEvalMerge/ThreeOperandAdder
   generality: I
   mirror-B: D5/B/S0/Computability/NandEvalMerge/ThreeOperandAdder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/Computability/NandEvalMerge/ThreeOperandAdder.outputs_equivalent; instance=D5/S0/Computability/NandEvalMerge/ThreeOperandAdder.steps; result=D5/S0/Computability/NandEvalMerge/ThreeOperandAdder.outputs_equivalent
   digest: The single-write NAND evaluation-merge rule accepts the certificate steps 64 from the initial table on 192 inputs and then holds the two wires of each of the 66 listed output pairs in one class, so the two generated netlists, the left-associated ripple form and the carry-save form, agree on all 66 listed outputs under every input assignment; reading them as adders rests on the generator construction and is not a stated theorem, and the 128 calls of the certificate are counted by a kernel-checked example. -/

import D5.S0.Computability.NandEvalMerge.Kernel

set_option autoImplicit false

/-!
# A 64-bit three-operand adder certificate

The inputs are `3W` interleaved bits `a_i, b_i, c_i` (wires `2 + 3i`, `3 + 3i`, `4 + 3i`).
The generator builds two NAND netlists designed to compute `A + B + C`.

* The left netlist is `(A + B) + C`: two ripple-carry rows of full adders with carries
  `c1` and `c2`. In each slice a half adder turns the two carries into a two-bit carry.
* The right netlist is `R + Q_wide`: one row of full adders produces the bitwise sum
  `R` and the carry word `Q`, and a second row adds `R` and `Q` shifted by one place,
  with carry `c3`. A half adder again turns the two carries into a two-bit carry.

The two-bit carries of the top slice give the two top output bits. Each full adder uses
nine NAND gates and each half adder five. Slice `i` also builds a reference sum bit and
a reference two-bit carry `sx, sa` from `R`, `Q` and the reference carry of the
previous slice. It then makes two evaluation-merge calls. The left call has cut
`a_i, b_i, c_i, c1, c2` and merges the left sum bit and the left two-bit carry with the
reference. The right call has cut `a_i, b_i, c_i, Q_(i-1), c3` and does the same for the
right netlist. At `i = 0` the cut is `a_0, b_0, c_0`. By construction every cut has at most five
wires.

`steps W` lists the gate postings and calls, and `outs W` lists the `W + 2` output pairs.
The generator is a pure function and predicts every wire number arithmetically. A
kernel-checked example at the end of the file, not a registered theorem, counts 3,840 gate
postings and 128 calls in `steps 64`; an accepted run from the 194 wires of
`State.init 192` therefore ends with 4,034 wires. `outputs_equivalent`
states that the single-write rule accepts it and that the 66 output pairs are then
semantically equal under every input assignment: the two generated netlists (the
left-associated ripple form and the carry-save form produced by `steps 64`) agree on all
66 listed outputs. Reading them as adders rests on the generator construction and is not
a stated theorem.
-/

namespace D5.S0.Computability.NandEvalMerge.ThreeOperandAdder

open D5.S0.Computability.NandEvalMerge.Kernel

/-- Generator state: the next wire number and the emitted steps in reverse order. -/
private structure G where
  next : Nat
  acc : List Step

private def G.posit (g : G) (a b : Nat) : G × Nat :=
  ({ next := g.next + 1, acc := .posit a b :: g.acc }, g.next)

private def G.merge (g : G) (pairs : List (Nat × Nat)) (cut cone : List Nat) : G :=
  { g with acc := .merge pairs cut cone :: g.acc }

/-- Exclusive or with four NAND gates: sum, first gate, gates. -/
private def xorG (g : G) (a b : Nat) : G × Nat × Nat × List Nat :=
  let (g, n) := g.posit a b
  let (g, l) := g.posit a n
  let (g, r) := g.posit b n
  let (g, s) := g.posit l r
  (g, s, n, [n, l, r, s])

/-- Half adder: sum, carry, gates. -/
private def ha (g : G) (a b : Nat) : G × Nat × Nat × List Nat :=
  let (g, s, n, gs) := xorG g a b
  let (g, c) := g.posit n n
  (g, s, c, gs ++ [c])

/-- Full adder: sum, carry, gates. -/
private def fa (g : G) (x y z : Nat) : G × Nat × Nat × List Nat :=
  let (g, s1, n1, g1) := xorG g x y
  let (g, s, n2, g2) := xorG g s1 z
  let (g, c) := g.posit n1 n2
  (g, s, c, g1 ++ g2 ++ [c])

/-- Wires carried from one slice to the next, and the output pairs in reverse order. -/
private structure Carry where
  c1 : Nat
  c2 : Nat
  q : Nat
  c3 : Nat
  sx : Nat
  sa : Nat
  prevL : List Nat
  prevR : List Nat
  outs : List (Nat × Nat)

private def slice (W i : Nat) (g : G) (k : Carry) : G × Carry :=
  let a := 2 + 3 * i
  let b := 3 + 3 * i
  let c := 4 + 3 * i
  let leftCut := if i = 0 then [a, b, c] else [a, b, c, k.c1, k.c2]
  let rightCut := if i = 0 then [a, b, c] else [a, b, c, k.q, k.c3]
  let (g, s1, nc1, g1) := fa g a b k.c1
  let (g, lhs, nc2, g2) := fa g s1 c k.c2
  let (g, lx, la, gHL) := ha g nc1 nc2
  let (g, r, nq, g3) := fa g a b c
  let (g, rhs, nc3, g4) := fa g r k.q k.c3
  let (g, rx, ra, gHR) := ha g nq nc3
  let (g, ref, u2, gb1) := ha g r k.sx
  let (g, nsx, nsa, gb2) := fa g nq k.sa u2
  let g := g.merge [(lhs, ref), (lx, nsx), (la, nsa)] leftCut
    (k.prevL ++ g1 ++ g2 ++ gHL ++ g3 ++ gb1 ++ gb2)
  let g := g.merge [(rhs, ref), (rx, nsx), (ra, nsa)] rightCut
    (k.prevR ++ g3 ++ g4 ++ gHR ++ gb1 ++ gb2)
  (g, { c1 := nc1, c2 := nc2, q := nq, c3 := nc3, sx := nsx, sa := nsa,
        prevL := gHL, prevR := gHR,
        outs := if i + 1 = W then (la, ra) :: (lx, rx) :: (lhs, rhs) :: k.outs
                else (lhs, rhs) :: k.outs })

private def loop (W : Nat) : Nat → Nat → G → Carry → G × Carry
  | 0, _, g, k => (g, k)
  | fuel + 1, i, g, k =>
    let (g, k) := slice W i g k
    loop W fuel (i + 1) g k

private def cert (W : Nat) : List Step × List (Nat × Nat) :=
  let g0 : G := { next := 2 + 3 * W, acc := [] }
  let k0 : Carry := { c1 := 0, c2 := 0, q := 0, c3 := 0, sx := 0, sa := 0,
                      prevL := [], prevR := [], outs := [] }
  let (g, k) := loop W W 0 g0 k0
  (g.acc.reverse, k.outs.reverse)

/-- The certificate steps for width `W`. -/
def steps (W : Nat) : List Step := (cert W).1

/-- The output pairs (left wire, right wire) for width `W`, least significant first. -/
def outs (W : Nat) : List (Nat × Nat) := (cert W).2

private def check (W : Nat) : Bool :=
  (outs W).length == W + 2 &&
  match run true (State.init (3 * W)) (steps W) with
  | some s => (outs W).all fun p => s.find p.1 == s.find p.2
  | none => false

private theorem of_check (W : Nat) (h : check W = true) :
    ∃ s, run true (State.init (3 * W)) (steps W) = some s ∧ (outs W).length = W + 2 ∧
      (∀ p ∈ outs W, s.find p.1 = s.find p.2) ∧
      ∀ p ∈ outs W, ∀ env, s.sem env p.1 = s.sem env p.2 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, h⟩ := h
  cases hr : run true (State.init (3 * W)) (steps W) with
  | none => rw [hr] at h; cases h
  | some s =>
    rw [hr] at h
    have hcls : ∀ p ∈ outs W, s.find p.1 = s.find p.2 := by
      intro p hp
      have := List.all_eq_true.mp h p hp
      simpa using this
    have hsound := (run_sound true (steps W) (wf_init (3 * W)) hr).2
    exact ⟨s, rfl, hlen, hcls, fun p hp env => hsound p.1 p.2 (hcls p hp) env⟩

set_option maxRecDepth 100000 in
private theorem accepted : check 64 = true := by decide +kernel

/-- The single-write rule accepts the 64-bit certificate, there are 66 output pairs,
each pair ends in one class, and the two wires of each pair are equal under every input
assignment. -/
theorem outputs_equivalent :
    ∃ s, run true (State.init 192) (steps 64) = some s ∧ (outs 64).length = 66 ∧
      (∀ p ∈ outs 64, s.find p.1 = s.find p.2) ∧
      ∀ p ∈ outs 64, ∀ env, s.sem env p.1 = s.sem env p.2 :=
  of_check 64 accepted

/-- The certificate `steps 64` has 3,840 gate postings and 128 calls. -/
example : ((steps 64).filter (fun t => match t with | .posit .. => true | .merge .. => false)).length
      = 3840 ∧
    ((steps 64).filter (fun t => match t with | .merge .. => true | .posit .. => false)).length
      = 128 := by
  decide +kernel

end D5.S0.Computability.NandEvalMerge.ThreeOperandAdder
