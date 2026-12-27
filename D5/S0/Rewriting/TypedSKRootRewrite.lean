/- GID: D5/S0/Rewriting/TypedSKRootRewrite
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKRootRewrite
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite stack controller contracts a marked K or S redex in a bit frame. -/

import D5.S0.Computability.BinaryMachine.StackControl
import Lean.Elab.Tactic.Omega

/-! Reverse the order of postfix packets before entering this controller.
The leading application packet is at the top of register zero. The caller
supplies the already traversed prefix in bit-reversed order on register one
and a single branch bit on register three. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKRootRewrite

open Complexity.StackMachine (Word Registers Machine Config set branch)
open Complexity.StackProgram

/-- Structural packet trees in reverse postfix order, with their node counts.
The leaf payload is unary. A final header bit of one denotes two children. -/
inductive Tree : Word → Nat → Prop where
  | leaf (b : Bool) (n : Nat) :
      Tree (false :: b :: false :: (List.replicate n true ++ [false])) 1
  | emptyContext : Tree [true, true, false] 1
  | pair (a b : Bool) {x y : Word} {m n : Nat} (hx : Tree x m) (hy : Tree y n) :
      Tree ([a, b, true] ++ x ++ y) (m + n + 1)
  | triple {x y z : Word} {m n l : Nat}
      (hx : Tree x m) (hy : Tree y n) (hz : Tree z l) :
      Tree ([true, false, false] ++ x ++ y ++ z) (m + n + l + 1)

structure Subtree where
  bits : Word
  nodes : Nat
  valid : Tree bits nodes

/-- The prefix and suffix are arbitrary bits. The arguments and annotations
are complete trees, in the order in which the controller sees them. -/
inductive Redex where
  | k (pre : Word) (x y b a : Subtree) (tail : Word)
  | s (pre : Word) (x h g c b a : Subtree) (tail : Word)

private abbrev app : Word := [true, false, true]

def inputWord : Redex → Word
  | .k _ x y b a tail =>
      app ++ x.bits ++ app ++ y.bits ++ [false, true, true] ++ b.bits ++ a.bits ++ tail
  | .s _ x h g c b a tail =>
      app ++ x.bits ++ app ++ h.bits ++ app ++ g.bits ++ [true, false, false] ++
        c.bits ++ b.bits ++ a.bits ++ tail

def outputWord : Redex → Word
  | .k pre _ y _ _ tail => pre ++ y.bits ++ tail
  | .s pre x h g _ _ _ tail =>
      pre ++ app ++ app ++ x.bits ++ h.bits ++ app ++ x.bits ++ g.bits ++ tail

/-- Exact stack instructions, including the choice bit, all jumps and the halt. -/
def cost : Redex → Nat
  | .k pre x y b a _ =>
      25 + 2 * (x.nodes + y.nodes + b.nodes + a.nodes) +
        3 * (x.bits.length + b.bits.length + a.bits.length) + 4 * y.bits.length +
        2 * pre.length
  | .s pre x h g c b a _ =>
      79 + 2 * (x.nodes + h.nodes + g.nodes + c.nodes + b.nodes + a.nodes) +
        15 * x.bits.length + 4 * (h.bits.length + g.bits.length) +
        3 * (c.bits.length + b.bits.length + a.bits.length) + 2 * pre.length

/-- Source, reversed output, spare, transfer scratch, pending markers. -/
def slots (src out spare tmp marks : Word) : Registers 4 := fun j =>
  if j = 0 then src else if j = 1 then out else if j = 2 then spare
  else if j = 3 then tmp else marks

/-- Copy one tree bit by bit. The loop at 1 consumes a pending marker.
The header determines the number of new markers. States 16–18 read
the unary payload, including its terminating zero. -/
private def scan (dst : Fin 5) : Program 4 (Fin 25) where
  start := 0
  code q := match q.val with
    | 0 => .push 4 true 1
    | 1 => .pop 4 24 2 2
    | 2 => .pop 0 23 3 4
    | 3 => .push dst false 5
    | 4 => .push dst true 6
    | 5 => .pop 0 23 7 8
    | 6 => .pop 0 23 9 10
    | 7 => .push dst false 11
    | 8 => .push dst true 11
    | 9 => .push dst false 12
    | 10 => .push dst true 22
    | 11 => .pop 0 23 13 14
    | 12 => .pop 0 23 15 14
    | 13 => .push dst false 16
    | 14 => .push dst true 19
    | 15 => .push dst false 20
    | 16 => .pop 0 23 17 18
    | 17 => .push dst false 1
    | 18 => .push dst true 16
    | 19 => .push 4 true 21
    | 20 => .push 4 true 19
    | 21 => .push 4 true 1
    | 22 => .pop 0 23 17 14
    | 24 => .halt true
    | _ => .halt false

private def buf (d : Fin 5) (r : Registers 4) (x y p : Word) : Registers 4 :=
  set (set (set r 0 x) d y) 4 p

private theorem load_src {d : Fin 5} (h0 : d ≠ 0) (r : Registers 4) (x y p : Word) :
    buf d r x y p 0 = x := by simp [buf, h0.symm]

private theorem load_dst {d : Fin 5} (h4 : d ≠ 4) (r : Registers 4) (x y p : Word) :
    buf d r x y p d = y := by simp [buf, h4]

private theorem set_apply {n : Nat} (r : Registers n) (k j : Fin (n + 1)) (value : Word) :
    set r k value j = if j = k then value else r j := rfl

private theorem store_src {d : Fin 5} (h0 : d ≠ 0) (r : Registers 4) (x y p z : Word) :
    set (buf d r x y p) 0 z = buf d r z y p := by
  funext j
  by_cases a : j = 0
  · subst j
    simp [buf, set_apply, h0.symm]
  · simp [buf, set_apply, a]

private theorem store_dst {d : Fin 5} (h4 : d ≠ 4) (r : Registers 4) (x y p z : Word) :
    set (buf d r x y p) d z = buf d r x z p := by
  funext j
  by_cases a : j = d
  · subst j
    simp [buf, set_apply, h4]
  · simp [buf, set_apply, a]

private theorem store_marks (d : Fin 5) (r : Registers 4) (x y p z : Word) :
    set (buf d r x y p) 4 z = buf d r x y z := by
  funext j
  by_cases a : j = 4 <;> simp [buf, set_apply, a]

private theorem bit {d : Fin 5} (h0 : d ≠ 0) (h4 : d ≠ 4)
    (r : Registers 4) (q z o next : Fin 25) (b : Bool)
    (read : (scan d).code q = .pop 0 23 z o)
    (write : (scan d).code (if b then o else z) = .push d b next)
    {x y p : Word} {t : Nat} {result : Bool × Registers 4}
    (rest : Exec (scan d) next (buf d r x (b :: y) p) t result) :
    Exec (scan d) q (buf d r (b :: x) y p) (t + 2) result := by
  have first : step (scan d) q (buf d r (b :: x) y p) =
      .inr ((if b then o else z), buf d r x y p) := by
    cases b <;> simp [step, read, load_src h0, branch, store_src h0]
  have second : step (scan d) (if b then o else z) (buf d r x y p) =
      .inr (next, buf d r x (b :: y) p) := by
    simp [step, write, load_dst h4, store_dst h4]
  exact .next first (.next second rest)

private theorem mark (d : Fin 5) (r : Registers 4) (q next : Fin 25)
    (op : (scan d).code q = .push 4 true next)
    {x y p : Word} {t : Nat} {result : Bool × Registers 4}
    (rest : Exec (scan d) next (buf d r x y (true :: p)) t result) :
    Exec (scan d) q (buf d r x y p) (t + 1) result := by
  apply Exec.next _ rest
  simp [step, op, show buf d r x y p 4 = p from Complexity.StackMachine.set_same _ _ _, store_marks]

private def after (a b c : Bool) : Fin 25 :=
  if c then 19 else if a then (if b then 1 else 20) else 16

private theorem header {d : Fin 5} (h0 : d ≠ 0) (h4 : d ≠ 4)
    (r : Registers 4) (a b c : Bool) {x y p : Word} {t : Nat} {result : Bool × Registers 4}
    (rest : Exec (scan d) (after a b c) (buf d r x (c :: b :: a :: y) p) t result) :
    Exec (scan d) 1 (buf d r (a :: b :: c :: x) y (true :: p)) (t + 7) result := by
  have head : Exec (scan d) 2 (buf d r (a :: b :: c :: x) y p) (t + 6) result := by
    cases a <;> cases b <;> cases c
    · exact bit h0 h4 r 2 3 4 5 false rfl rfl
        (bit h0 h4 r 5 7 8 11 false rfl rfl
          (bit h0 h4 r 11 13 14 16 false rfl rfl rest))
    · exact bit h0 h4 r 2 3 4 5 false rfl rfl
        (bit h0 h4 r 5 7 8 11 false rfl rfl
          (bit h0 h4 r 11 13 14 19 true rfl rfl rest))
    · exact bit h0 h4 r 2 3 4 5 false rfl rfl
        (bit h0 h4 r 5 7 8 11 true rfl rfl
          (bit h0 h4 r 11 13 14 16 false rfl rfl rest))
    · exact bit h0 h4 r 2 3 4 5 false rfl rfl
        (bit h0 h4 r 5 7 8 11 true rfl rfl
          (bit h0 h4 r 11 13 14 19 true rfl rfl rest))
    · exact bit h0 h4 r 2 3 4 6 true rfl rfl
        (bit h0 h4 r 6 9 10 12 false rfl rfl
          (bit h0 h4 r 12 15 14 20 false rfl rfl rest))
    · exact bit h0 h4 r 2 3 4 6 true rfl rfl
        (bit h0 h4 r 6 9 10 12 false rfl rfl
          (bit h0 h4 r 12 15 14 19 true rfl rfl rest))
    · exact bit h0 h4 r 2 3 4 6 true rfl rfl
        (bit h0 h4 r 6 9 10 22 true rfl rfl
          (bit h0 h4 r 22 17 14 1 false rfl rfl rest))
    · exact bit h0 h4 r 2 3 4 6 true rfl rfl
        (bit h0 h4 r 6 9 10 22 true rfl rfl
          (bit h0 h4 r 22 17 14 19 true rfl rfl rest))
  apply Exec.next _ head
  have pending : buf d r (a :: b :: c :: x) y (true :: p) 4 = true :: p :=
    Complexity.StackMachine.set_same _ _ _
  simp [step, scan, pending, branch, store_marks]

private theorem payload {d : Fin 5} (h0 : d ≠ 0) (h4 : d ≠ 4)
    (r : Registers 4) (n : Nat) (x y p : Word)
    {t : Nat} {result : Bool × Registers 4}
    (rest : Exec (scan d) 1
      (buf d r x (false :: (List.replicate n true ++ y)) p) t result) :
    Exec (scan d) 16 (buf d r (List.replicate n true ++ false :: x) y p)
      (t + 2 * n + 2) result := by
  induction n generalizing y with
  | zero => exact bit h0 h4 r 16 17 18 1 false rfl rfl rest
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, List.singleton_append] at rest
    have more := bit h0 h4 r 16 17 18 16 true rfl rfl (ih (true :: y) rest)
    rw [List.replicate_succ, List.cons_append]
    simpa only [Nat.mul_succ, Nat.add_assoc] using more

private theorem retime {d : Fin 5} {q : Fin 25} {r : Registers 4}
    {t u : Nat} {result : Bool × Registers 4}
    (h : Exec (scan d) q r t result) (e : t = u) : Exec (scan d) q r u result := e ▸ h

private theorem nonempty {x : Word} {n : Nat} (h : Tree x n) : 0 < n := by
  cases h <;> omega

/-- At the loop head, a subtree consumes precisely one outstanding marker.
Its bits are prepended in reverse order to the accumulator, leaving every
other marker and the entire unread suffix in place. -/
private theorem walk {d : Fin 5} (h0 : d ≠ 0) (h4 : d ≠ 4)
    (r : Registers 4) {w : Word} {n : Nat} (tree : Tree w n)
    (tail acc p : Word) {t : Nat} {result : Bool × Registers 4}
    (rest : Exec (scan d) 1 (buf d r tail (w.reverse ++ acc) p) t result) :
    Exec (scan d) 1 (buf d r (w ++ tail) acc (true :: p))
      (t + (2 * w.length + 2 * n - 1)) result := by
  induction tree generalizing tail acc p t with
  | leaf b n =>
    simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate,
      List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append] at rest
    have run := header h0 h4 r false b false
      (payload h0 h4 r n tail (false :: b :: false :: acc) p rest)
    simp only [List.cons_append, List.append_assoc, List.singleton_append,
      List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    apply retime run
    omega
  | emptyContext =>
    exact header h0 h4 r true true false rest
  | @pair a b x y m n hx hy ix iy =>
    simp only [List.reverse_append, List.append_assoc] at rest
    have second := iy tail (x.reverse ++ (true :: b :: a :: acc)) p rest
    have first := ix (y ++ tail) (true :: b :: a :: acc) (true :: p) second
    have run := header h0 h4 r a b true
      (mark d r 19 21 rfl (mark d r 21 1 rfl first))
    have hm := nonempty hx
    have hn := nonempty hy
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.length_append, List.length_cons, List.length_nil]
    apply retime run
    omega
  | @triple x y z m n l hx hy hz ix iy iz =>
    simp only [List.reverse_append, List.append_assoc] at rest
    have third := iz tail (y.reverse ++ (x.reverse ++ (false :: false :: true :: acc))) p rest
    have second := iy (z ++ tail) (x.reverse ++ (false :: false :: true :: acc)) (true :: p) third
    have first := ix (y ++ (z ++ tail)) (false :: false :: true :: acc)
      (true :: true :: p) second
    have run := header h0 h4 r true false false
      (mark d r 20 19 rfl (mark d r 19 21 rfl (mark d r 21 1 rfl first)))
    have hm := nonempty hx
    have hn := nonempty hy
    have hl := nonempty hz
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.length_append, List.length_cons, List.length_nil]
    apply retime run
    omega

private def readCost (x : Subtree) : Nat := 2 * x.bits.length + 2 * x.nodes + 2

private theorem read_tree {d : Fin 5} (h0 : d ≠ 0) (h4 : d ≠ 4)
    (r : Registers 4) (x : Subtree) (tail acc : Word) :
    Exec (scan d) 0 (buf d r (x.bits ++ tail) acc []) (readCost x)
      (true, buf d r tail (x.bits.reverse ++ acc) []) := by
  have done : Exec (scan d) 1 (buf d r tail (x.bits.reverse ++ acc) []) 2
      (true, buf d r tail (x.bits.reverse ++ acc) []) := by
    apply Exec.next (q' := 24) (r' := buf d r tail (x.bits.reverse ++ acc) [])
    · have hm : buf d r tail (x.bits.reverse ++ acc) [] 4 = [] :=
        Complexity.StackMachine.set_same _ _ _
      simp [step, scan, hm, branch, store_marks]
    · exact .halt rfl
  have run := mark d r 0 1 rfl (walk h0 h4 r x.valid tail acc [] done)
  have hn := nonempty x.valid
  unfold readCost
  apply retime run
  omega

/-- A finite graph with its explicit label encoding. -/
private structure Script where
  Label : Type
  code : Program 4 Label
  encoding : Encoding Label

private def chain (p q : Script) : Script :=
  ⟨_, seq p.code q.code, p.encoding.sum q.encoding⟩

private abbrev Runs (p : Script) (r : Registers 4) (t : Nat) (out : Registers 4) : Prop :=
  Exec p.code p.code.start r t (true, out)

private theorem link {p q : Script} {r m out : Registers 4} {t u : Nat}
    (first : Runs p r t m) (second : Runs q m u out) :
    Runs (chain p q) r (t + u) out :=
  exec_seq p.code q.code first second

private def skipHeader : Script :=
  ⟨Fin 5, {
    start := 0
    code := fun q => match q.val with
      | 0 => .pop 0 4 1 1
      | 1 => .pop 0 4 2 2
      | 2 => .pop 0 4 3 3
      | 3 => .halt true
      | _ => .halt false
  }, Encoding.fin 4⟩

private def readInto (d : Fin 5) : Script := ⟨_, scan d, Encoding.fin 24⟩
private def writeOut (w : Word) : Script :=
  ⟨_, Complexity.StackControl.write 1 w, Complexity.StackControl.writeEncoding w⟩
private def move (src dst : Fin 5) : Script :=
  ⟨_, Complexity.StackWords.transfer src dst, Encoding.fin 3⟩
private def fan : Script :=
  ⟨_, Complexity.StackWords.scatter 3 1 2 false true, Encoding.fin 5⟩
private def dropSpare : Script :=
  ⟨_, Complexity.StackWords.clear 2, Encoding.bool⟩

/-- The last transfer returns the rebuilt stream to register zero, above the suffix. -/
private def finish : Script := chain dropSpare (move 1 0)

private def kCode : Script :=
  chain skipHeader (chain (readInto 2) (chain skipHeader (chain (readInto 1)
    (chain skipHeader (chain (readInto 2) (chain (readInto 2) finish))))))

private def sCode : Script :=
  chain skipHeader (chain (writeOut (app ++ app)) (chain (readInto 2)
    (chain (move 2 3) (chain fan (chain skipHeader (chain (readInto 1)
    (chain (writeOut app) (chain (move 2 3) (chain (move 3 1)
    (chain skipHeader (chain (readInto 1) (chain skipHeader
    (chain (readInto 2) (chain (readInto 2) (chain (readInto 2) finish)))))))))))))))

/-- A single dispatch instruction consumes the upstream choice bit. -/
private def dispatch (k s : Script) : Script :=
  ⟨Sum Unit (Sum k.Label s.Label), {
    start := .inl ()
    code := fun q => match q with
      | .inl _ => .pop 3 (.inl ()) (.inr (.inl k.code.start)) (.inr (.inr s.code.start))
      | .inr (.inl a) => mapOp (fun i => .inr (.inl i)) Op.halt (k.code.code a)
      | .inr (.inr b) => mapOp (fun i => .inr (.inr i)) Op.halt (s.code.code b)
  }, Encoding.unit.sum (k.encoding.sum s.encoding)⟩

private def controller : Script := dispatch kCode sCode

/-- The compiled finite controller uses five Boolean registers. -/
def machine : Machine := compile controller.code controller.encoding

def entry (r : Redex) : Config machine :=
  let pre := match r with
    | .k pre .. => pre
    | .s pre .. => pre
  let bit := match r with
    | .k .. => false
    | .s .. => true
  ⟨machine.start, slots (inputWord r) pre.reverse [] [bit] []⟩

private theorem set_slot0 (x y z u v a : Word) :
    set (slots x y z u v) 0 a = slots a y z u v := by
  funext j
  by_cases h : j = 0 <;> simp [set_apply, slots, h]

private theorem set_slot1 (x y z u v a : Word) :
    set (slots x y z u v) 1 a = slots x a z u v := by
  funext j
  by_cases h : j = 1 <;> simp [set_apply, slots, h]

private theorem set_slot2 (x y z u v a : Word) :
    set (slots x y z u v) 2 a = slots x y a u v := by
  funext j
  by_cases h : j = 2 <;> simp [set_apply, slots, h]

private theorem set_slot3 (x y z u v a : Word) :
    set (slots x y z u v) 3 a = slots x y z a v := by
  funext j
  by_cases h : j = 3 <;> simp [set_apply, slots, h]

private theorem set_slot4 (x y z u v a : Word) :
    set (slots x y z u v) 4 a = slots x y z u a := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => Fin.elim0 j) j
  rfl

private theorem skip_step (q next : Fin 5)
    (op : skipHeader.code.code q = .pop 0 (show skipHeader.Label from (4 : Fin 5)) next next)
    (b : Bool) (x y z : Word) :
    step skipHeader.code q (slots (b :: x) y z [] []) =
      .inr (next, slots x y z [] []) := by
  have src : slots (b :: x) y z [] [] 0 = b :: x := rfl
  cases b <;> simp only [step, op, src, branch, List.tail_cons, set_slot0]

private theorem skip_run (a b c : Bool) (x y z : Word) :
    Runs skipHeader (slots (a :: b :: c :: x) y z [] []) 4 (slots x y z [] []) :=
  Exec.next (skip_step 0 1 rfl a _ _ _) (Exec.next (skip_step 1 2 rfl b _ _ _)
    (Exec.next (skip_step 2 3 rfl c _ _ _) (Exec.halt rfl)))

private theorem read_keep (x : Subtree) (tail out spare : Word) :
    Runs (readInto 1) (slots (x.bits ++ tail) out spare [] []) (readCost x)
      (slots tail (x.bits.reverse ++ out) spare [] []) := by
  have run := read_tree (d := 1) (by decide) (by decide) (slots [] [] spare [] []) x tail out
  simpa only [Runs, readInto, buf, scan, set_slot0, set_slot1, set_slot4] using run

private theorem read_spare (x : Subtree) (tail out spare : Word) :
    Runs (readInto 2) (slots (x.bits ++ tail) out spare [] []) (readCost x)
      (slots tail out (x.bits.reverse ++ spare) [] []) := by
  have run := read_tree (d := 2) (by decide) (by decide) (slots [] out [] [] []) x tail spare
  simpa only [Runs, readInto, buf, scan, set_slot0, set_slot2, set_slot4] using run

private theorem write_run (w tail out spare : Word) :
    Runs (writeOut w) (slots tail out spare [] []) (2 * w.length + 1)
      (slots tail (w ++ out) spare [] []) := by
  have h := Complexity.StackControl.exec_write 1 w (slots tail out spare [] [])
  have dst : slots tail out spare [] [] 1 = out := rfl
  simpa only [Runs, writeOut, dst, set_slot1] using h

private theorem to_scratch (tail out spare : Word) :
    Runs (move 2 3) (slots tail out spare [] []) (2 * spare.length + 2)
      (slots tail out [] spare.reverse []) := by
  have h := Complexity.StackWords.exec_transfer 2 3 (by decide) (slots tail out spare [] [])
  have src : slots tail out spare [] [] 2 = spare := rfl
  have dst : slots tail out spare [] [] 3 = [] := rfl
  simpa only [Runs, move, Complexity.StackWords.transfer, src, dst, List.append_nil, set_slot2, set_slot3] using h

private theorem from_scratch (tail out tmp : Word) :
    Runs (move 3 1) (slots tail out [] tmp []) (2 * tmp.length + 2)
      (slots tail (tmp.reverse ++ out) [] [] []) := by
  have h := Complexity.StackWords.exec_transfer 3 1 (by decide) (slots tail out [] tmp [])
  have src : slots tail out [] tmp [] 3 = tmp := rfl
  have dst : slots tail out [] tmp [] 1 = out := rfl
  simpa only [Runs, move, Complexity.StackWords.transfer, src, dst, set_slot3, set_slot1] using h

private theorem fan_run (tail out tmp : Word) :
    Runs fan (slots tail out [] tmp []) (3 * tmp.length + 2)
      (slots tail (tmp.reverse ++ out) tmp.reverse [] []) := by
  have h := Complexity.StackWords.exec_scatter 3 1 2 (by decide) (by decide) (by decide)
    false true (slots tail out [] tmp [])
  have src : slots tail out [] tmp [] 3 = tmp := rfl
  have dst : slots tail out [] tmp [] 1 = out := rfl
  have dst' : slots tail out [] tmp [] 2 = [] := rfl
  simpa only [Runs, fan, Complexity.StackWords.scatter, src, dst, dst', Complexity.StackWords.map_identity, List.append_nil,
    set_slot3, set_slot1, set_slot2] using h

private theorem finish_run (tail out spare : Word) :
    Runs finish (slots tail out spare [] []) (spare.length + 2 + (2 * out.length + 2))
      (slots (out.reverse ++ tail) [] [] [] []) := by
  have clear : Runs dropSpare (slots tail out spare [] []) (spare.length + 2)
      (slots tail out [] [] []) := by
    have h := Complexity.StackWords.exec_clear 2 (slots tail out spare [] [])
    have src : slots tail out spare [] [] 2 = spare := rfl
    simpa only [Runs, dropSpare, Complexity.StackWords.clear, src, set_slot2] using h
  have put : Runs (move 1 0) (slots tail out [] [] []) (2 * out.length + 2)
      (slots (out.reverse ++ tail) [] [] [] []) := by
    have h := Complexity.StackWords.exec_transfer 1 0 (by decide) (slots tail out [] [] [])
    have src : slots tail out [] [] [] 1 = out := rfl
    have dst : slots tail out [] [] [] 0 = tail := rfl
    simpa only [Runs, move, Complexity.StackWords.transfer, src, dst, set_slot1, set_slot0] using h
  exact link clear put

private theorem retime_run {p : Script} {r o : Registers 4} {t u : Nat}
    (h : Runs p r t o) (eq : t = u) : Runs p r u o := eq ▸ h

private theorem k_exec (pre : Word) (x y b a : Subtree) (tail : Word) :
    Runs kCode (slots (inputWord (.k pre x y b a tail)) pre.reverse [] [] [])
      (cost (.k pre x y b a tail) - 1)
      (slots (outputWord (.k pre x y b a tail)) [] [] [] []) := by
  let annotations := b.bits ++ (a.bits ++ tail)
  let body := y.bits ++ ([false, true, true] ++ annotations)
  let spare := x.bits.reverse ++ []
  let out := y.bits.reverse ++ pre.reverse
  have run := link (skip_run true false true (x.bits ++ (app ++ body)) pre.reverse [])
    (link (read_spare x (app ++ body) pre.reverse [])
    (link (skip_run true false true body pre.reverse spare)
    (link (read_keep y ([false, true, true] ++ annotations) pre.reverse spare)
    (link (skip_run false true true annotations out spare)
    (link (read_spare b (a.bits ++ tail) out spare)
    (link (read_spare a tail out (b.bits.reverse ++ spare))
      (finish_run tail out (a.bits.reverse ++ (b.bits.reverse ++ spare)))))))))
  have eq : inputWord (.k pre x y b a tail) = app ++ (x.bits ++ (app ++ body)) := by
    simp only [inputWord, body, annotations, List.append_assoc]
  rw [eq]
  simp only [outputWord, List.append_assoc]
  simp only [out, spare, List.reverse_append, List.reverse_reverse, List.append_assoc] at run
  apply retime_run run
  simp only [readCost, cost, out, spare, List.length_append, List.length_reverse, List.length_nil]
  omega

private theorem s_exec (pre : Word) (x h g c b a : Subtree) (tail : Word) :
    Runs sCode (slots (inputWord (.s pre x h g c b a tail)) pre.reverse [] [] [])
      (cost (.s pre x h g c b a tail) - 1)
      (slots (outputWord (.s pre x h g c b a tail)) [] [] [] []) := by
  let annotations := c.bits ++ (b.bits ++ (a.bits ++ tail))
  let gPart := g.bits ++ ([true, false, false] ++ annotations)
  let hPart := h.bits ++ (app ++ gPart)
  let afterX := app ++ hPart
  let start := app ++ app ++ pre.reverse
  let firstX := x.bits.reverse ++ start
  let afterH := h.bits.reverse ++ firstX
  let secondX := x.bits.reverse ++ (app ++ afterH)
  let out := g.bits.reverse ++ secondX
  have copy : Runs fan (slots afterX start [] (x.bits.reverse ++ []).reverse [])
      (3 * (x.bits.reverse ++ []).reverse.length + 2)
      (slots afterX firstX x.bits.reverse [] []) := by
    have copied := fan_run afterX start x.bits
    simpa only [firstX, List.append_nil, List.reverse_reverse] using copied
  have replay : Runs (move 3 1) (slots (app ++ gPart) (app ++ afterH) [] x.bits.reverse.reverse [])
      (2 * x.bits.reverse.reverse.length + 2)
      (slots (app ++ gPart) secondX [] [] []) := by
    simpa only [secondX, List.reverse_reverse] using
      from_scratch (app ++ gPart) (app ++ afterH) x.bits.reverse.reverse
  have run := link (skip_run true false true (x.bits ++ afterX) pre.reverse [])
    (link (write_run (app ++ app) (x.bits ++ afterX) pre.reverse [])
    (link (read_spare x afterX start [])
    (link (to_scratch afterX start (x.bits.reverse ++ []))
    (link copy
    (link (skip_run true false true hPart firstX x.bits.reverse)
    (link (read_keep h (app ++ gPart) firstX x.bits.reverse)
    (link (write_run app (app ++ gPart) afterH x.bits.reverse)
    (link (to_scratch (app ++ gPart) (app ++ afterH) x.bits.reverse)
    (link replay
    (link (skip_run true false true gPart secondX [])
    (link (read_keep g ([true, false, false] ++ annotations) secondX [])
    (link (skip_run true false false annotations out [])
    (link (read_spare c (b.bits ++ (a.bits ++ tail)) out [])
    (link (read_spare b (a.bits ++ tail) out (c.bits.reverse ++ []))
    (link (read_spare a tail out (b.bits.reverse ++ (c.bits.reverse ++ [])))
      (finish_run tail out (a.bits.reverse ++ (b.bits.reverse ++ (c.bits.reverse ++ [])))))))))))))))))))
  have eq : inputWord (.s pre x h g c b a tail) = app ++ (x.bits ++ afterX) := by
    simp only [inputWord, afterX, hPart, gPart, annotations, List.append_assoc]
  rw [eq]
  simp only [outputWord, List.append_assoc]
  simp only [out, secondX, afterH, firstX, start, List.reverse_append, List.reverse_reverse,
    List.append_assoc, show app.reverse = app from rfl] at run
  apply retime_run run
  simp only [readCost, cost, out, secondX, afterH, firstX, start, app,
      List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  omega

private theorem choose_k (src out : Word) {t : Nat} {result : Registers 4}
    (h : Runs kCode (slots src out [] [] []) t result) :
    Runs controller (slots src out [] [false] []) (t + 1) result := by
  have run := exec_embed kCode.code controller.code
    (fun i => Sum.inr (Sum.inl i)) (fun _ => rfl) h
  apply Exec.next _ run
  have bit : slots src out [] [false] [] 3 = [false] := rfl
  simp only [step, controller, dispatch, bit, branch, List.tail_cons, set_slot3]

private theorem choose_s (src out : Word) {t : Nat} {result : Registers 4}
    (h : Runs sCode (slots src out [] [] []) t result) :
    Runs controller (slots src out [] [true] []) (t + 1) result := by
  have run := exec_embed sCode.code controller.code
    (fun i => Sum.inr (Sum.inr i)) (fun _ => rfl) h
  apply Exec.next _ run
  have bit : slots src out [] [true] [] 3 = [true] := rfl
  simp only [step, controller, dispatch, bit, branch, List.tail_cons, set_slot3]

private theorem execute (r : Redex) :
    Runs controller (entry r).registers (cost r) (slots (outputWord r) [] [] [] []) := by
  cases r with
  | k pre x y b a tail =>
    apply retime_run (choose_k _ _ (k_exec pre x y b a tail))
    simp only [cost]
    omega
  | s pre x h g c b a tail =>
    apply retime_run (choose_s _ _ (s_exec pre x h g c b a tail))
    simp only [cost]
    omega

private theorem threshold {L : Type} {p : Program 4 L} {q : L} {r : Registers 4}
    {t : Nat} {result : Bool × Registers 4} (h : Exec p q r t result) (fuel : Nat) :
    Complexity.StackProgram.run p fuel q r = if t ≤ fuel then some result else none := by
  induction h generalizing fuel with
  | halt hs =>
    cases fuel <;> simp [Complexity.StackProgram.run, hs]
  | next hs _ ih =>
    cases fuel with
    | zero => simp [Complexity.StackProgram.run]
    | succ u => simpa [Complexity.StackProgram.run, hs, Nat.succ_le_succ_iff] using ih u

/-- All structurally complete K and S redexes, including arbitrary enclosing
bits and unbounded unary annotations, have an exact fuel threshold. -/
theorem rewrite_run (fuel : Nat) (r : Redex) :
    Complexity.StackMachine.run machine fuel (entry r) =
      if cost r ≤ fuel then some (true, slots (outputWord r) [] [] [] []) else none := by
  have run : Exec controller.code controller.code.start (entry r).registers (cost r)
      (true, slots (outputWord r) [] [] [] []) := execute r
  exact (compile_run controller.code controller.encoding fuel controller.code.start
    (entry r).registers).trans (threshold run fuel)

end D5.S0.Rewriting.TypedSKRootRewrite
