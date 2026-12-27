/- GID: D5/S0/Rewriting/TypedSKSharedRoot
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKSharedRoot
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The shared SK contraction reaches the restoration point by bounded one-bit steps. -/

import D5.S0.Rewriting.TypedSKSharedLoop
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKSharedRoot

open Complexity.StackMachine (Word Registers branch)
open TypedSKRootRewrite (Tree Subtree Redex slots inputWord outputWord entry cost)
open TypedSKSharedLoop (machine contraction)

abbrev Position := Fin 305 × Registers 4

private theorem contractionCode (q : Fin 305) (first : 129 ≤ q.val) (last : q.val < 267) :
    machine.code q = contraction (q.val - 129) := by
  have outsideTraversal : ¬ q.val < 77 := by omega
  have outsideLocate : ¬ q.val < 129 := Nat.not_lt.mpr first
  simp only [machine, dite_eq_right outsideTraversal, dite_eq_right outsideLocate, ite_eq_left last]

private def contractionRowDecision (q : Fin 305) (op : Complexity.StackMachine.Instruction 4 304) :
    Decidable (contraction (q.val - 129) = op) :=
  Complexity.StackMachine.instDecidableEqInstruction (contraction (q.val - 129)) op

-- The caller checks one actual row in the kernel using the fixed decision procedure.
private theorem checkedContractionCode {q : Fin 305}
    {op : Complexity.StackMachine.Instruction 4 304}
    (first : 129 ≤ q.val) (last : q.val < 267)
    (check : @decide _ (contractionRowDecision q op) = true) :
    machine.code q = op :=
  (contractionCode q first last).trans
    (@of_decide_eq_true _ (contractionRowDecision q op) check)

local macro "shared_code" : tactic => `(tactic|
  (refine checkedContractionCode ?_ ?_ ?_ <;> decide +kernel))

local macro "scan_code" : tactic => `(tactic| (intro k; cases k <;> shared_code))

/-- A halt has no administrative successor. Every other case reads the
instruction of the single shared machine and makes its actual state change. -/
def tick (p : Position) : Option Position :=
  match machine.code p.1 with
  | .halt _ => none
  | .goto q => some (q, p.2)
  | .push j b q => some (q, Complexity.StackMachine.set p.2 j (b :: p.2 j))
  | .pop j e z o => some (branch (p.2 j) e z o, Complexity.StackMachine.set p.2 j (p.2 j).tail)
  | .peek j e z o => some (branch (p.2 j) e z o, p.2)

private theorem popTick {q e z o : Fin 305} {j : Fin 5}
    (op : machine.code q = .pop j e z o) (r : Registers 4) :
    tick (q, r) = some (branch (r j) e z o, Complexity.StackMachine.set r j (r j).tail) := by
  simp only [tick, op] <;> rfl

private theorem pushTick {q dst : Fin 305} {j : Fin 5} {bit : Bool}
    (op : machine.code q = .push j bit dst) (r : Registers 4) :
    tick (q, r) = some (dst, Complexity.StackMachine.set r j (bit :: r j)) := by
  simp only [tick, op] <;> rfl

private theorem gotoTick {q dst : Fin 305} (op : machine.code q = .goto dst) (r : Registers 4) :
    tick (q, r) = some (dst, r) := by
  simp only [tick, op] <;> rfl

private theorem set_apply (r : Registers 4) (k j : Fin 5) (w : Word) :
    Complexity.StackMachine.set r k w j = if j = k then w else r j := rfl

def follow : Nat → Position → Option Position
  | 0, p => some p
  | n + 1, p => (tick p).bind (follow n)

private def Path (p : Position) (n : Nat) (q : Position) : Prop := follow n p = some q

private theorem next {p q e : Position} {n : Nat} (h : tick p = some q) (rest : Path q n e) :
    Path p (n + 1) e := by
  unfold Path
  rw [follow, h]
  exact rest

private theorem chain {p q e : Position} {n m : Nat} (h : Path p n q) (g : Path q m e) :
    Path p (n + m) e := by
  induction n generalizing p with
  | zero =>
    have eq : p = q := Option.some.inj h
    subst p
    simpa only [Nat.zero_add] using g
  | succ n ih =>
    unfold Path at h
    rw [follow] at h
    cases hs : tick p with
    | none => rw [hs] at h; cases h
    | some p' =>
      rw [hs] at h
      rw [Nat.succ_add]
      exact next hs (ih h)

private theorem retime {p q : Position} {n m : Nat}
    (h : Path p n q) (eq : n = m) : Path p m q := eq ▸ h

private theorem tick_size {p q : Position} (h : tick p = some q) (j : Fin 5) :
    (q.2 j).length ≤ (p.2 j).length + 1 := by
  unfold tick at h
  cases hc : machine.code p.1 with
  | halt b => rw [hc] at h; cases h
  | goto _ | peek _ _ _ _ =>
    rw [hc] at h
    cases h
    exact Nat.le_succ _
  | push k b r =>
    rw [hc] at h
    cases h
    change (Complexity.StackMachine.set (p.2 : Registers 4) (k : Fin 5)
      (b :: p.2 k) j).length ≤ (p.2 j).length + 1
    have update := set_apply p.2 (k : Fin 5) j (b :: p.2 k)
    by_cases e : j = k
    · refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (update.trans (ite_eq_left e)))) ?_
      simpa only [e, List.length_cons] using Nat.le_refl ((p.2 k).length + 1)
    · exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (update.trans (ite_eq_right e))))
        (Nat.le_succ _)
  | pop k z a b =>
    rw [hc] at h
    cases h
    change (Complexity.StackMachine.set (p.2 : Registers 4) (k : Fin 5)
      (p.2 k).tail j).length ≤ (p.2 j).length + 1
    have update := set_apply p.2 (k : Fin 5) j (p.2 k).tail
    by_cases e : j = k
    · refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (update.trans (ite_eq_left e)))) ?_
      rw [e, List.length_tail]
      omega
    · exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (update.trans (ite_eq_right e))))
        (Nat.le_succ _)

private theorem within {p q : Position} {n : Nat} (h : Path p n q) (k : Nat) (hk : k ≤ n) :
    ∃ u, follow k p = some u ∧ ∀ j, (u.2 j).length ≤ (p.2 j).length + k := by
  induction k generalizing n p with
  | zero => exact ⟨p, rfl, by intro j; simp⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      unfold Path at h
      rw [follow] at h
      cases hs : tick p with
      | none => rw [hs] at h; cases h
      | some v =>
        rw [hs] at h
        obtain ⟨u, done, bound⟩ := ih h (by omega)
        refine ⟨u, by rw [follow, hs]; exact done, ?_⟩
        intro j
        have one := tick_size hs j
        have prev := bound j
        omega

private theorem prefixRun {p q : Position} {n : Nat} (h : Path p n q) (fuel : Nat) :
    Complexity.StackMachine.run machine fuel ⟨p.1, p.2⟩ =
      Complexity.StackMachine.run machine (fuel - n) ⟨q.1, q.2⟩ := by
  induction n generalizing p fuel with
  | zero =>
    have eq : p = q := Option.some.inj h
    subst p
    rfl
  | succ n ih =>
    cases fuel with
    | zero => simp only [Nat.zero_sub, Complexity.StackMachine.run]
    | succ fuel =>
      unfold Path at h
      rw [follow] at h
      cases hs : tick p with
      | none => rw [hs] at h; cases h
      | some v =>
        rw [hs] at h
        have tail := ih (p := v) h fuel
        simp only [Nat.succ_sub_succ_eq_sub, Complexity.StackMachine.run]
        unfold tick at hs
        cases hc : machine.code p.1 <;> simp only [hc] at hs ⊢
        all_goals cases hs
        all_goals exact tail

private theorem one {p q : Position} (h : tick p = some q) : Path p 1 q :=
  next h (show Path q 0 q from rfl)

private def atPos (q : Fin 305) (x y z u v : Word) : Position :=
  (q, slots x y z u v)



private theorem set0 (src out labels actions tmp w : Word) :
    Complexity.StackMachine.set (slots src out labels actions tmp) 0 w =
      slots w out labels actions tmp := by
  funext j
  have update := set_apply (slots src out labels actions tmp) 0 j w
  rw [update]
  by_cases h : j = 0 <;> simp [slots, h]



private theorem set1 (src out labels actions tmp w : Word) :
    Complexity.StackMachine.set (slots src out labels actions tmp) 1 w =
      slots src w labels actions tmp := by
  funext j
  have update := set_apply (slots src out labels actions tmp) 1 j w
  rw [update]
  by_cases h : j = 1 <;> simp [slots, h]



private theorem set2 (src out labels actions tmp w : Word) :
    Complexity.StackMachine.set (slots src out labels actions tmp) 2 w =
      slots src out w actions tmp := by
  funext j
  have update := set_apply (slots src out labels actions tmp) 2 j w
  rw [update]
  by_cases h : j = 2 <;> simp [slots, h]



private theorem set3 (src out labels actions tmp w : Word) :
    Complexity.StackMachine.set (slots src out labels actions tmp) 3 w =
      slots src out labels w tmp := by
  funext j
  have update := set_apply (slots src out labels actions tmp) 3 j w
  rw [update]
  by_cases h : j = 3 <;> simp [slots, h]



private theorem set4 (src out labels actions tmp w : Word) :
    Complexity.StackMachine.set (slots src out labels actions tmp) 4 w =
      slots src out labels actions w := by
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

private theorem sameRegisters (q : Fin 305) {r out : Registers 4} (h : r = out) :
    some (q, r) = some (q, out) :=
  congrArg (fun registers : Registers 4 => some (q, registers)) h

-- Apply the typed equations directly to the register vector.
local macro "slot_update" : tactic => `(tactic|
  (first
    | exact set0 _ _ _ _ _ _
    | exact set1 _ _ _ _ _ _
    | exact set2 _ _ _ _ _ _
    | exact set3 _ _ _ _ _ _
    | exact set4 _ _ _ _ _ _))

local macro "register_step" : tactic => `(tactic|
  (first
    | slot_update
    | (apply sameRegisters; slot_update)
    | exact ⟨rfl, by slot_update⟩))

private theorem step_read (q e z o : Fin 305) (op : machine.code q = .pop 0 e z o)
    (x y a b c : Word) :
    tick (atPos q x y a b c) = some (atPos (branch x e z o) x.tail y a b c) := by
  simp only [atPos, popTick op] <;> register_step

private def cursor (dest : Bool) (i : Nat) : Fin 305 :=
  ⟨((if dest then 201 else 155) + i) % 305, Nat.mod_lt _ (by decide)⟩

private def reading (d : Bool) (i : Nat) (src acc spare ret pending : Word) : Position :=
  if d then atPos (cursor d i) src acc spare ret pending
  else atPos (cursor d i) src spare acc ret pending

private theorem copyBit (d : Bool) (q whenZero whenOne after : Nat) (b : Bool)
    (read : ∀ k : Bool, machine.code (cursor k q) =
      .pop 0 (cursor k 23) (cursor k whenZero) (cursor k whenOne))
    (write : ∀ k : Bool, machine.code (cursor k (if b then whenOne else whenZero)) =
      .push (if k then 1 else 2) b (cursor k after))
    (src acc spare ret p : Word) :
    Path (reading d q (b :: src) acc spare ret p) 2
      (reading d after src (b :: acc) spare ret p) := by
  have first : tick (reading d q (b :: src) acc spare ret p) =
      some (reading d (if b then whenOne else whenZero) src acc spare ret p) := by
    cases d <;> cases b <;>
      simp [reading, atPos, popTick (read false), popTick (read true), branch] <;> register_step
  have second : tick (reading d (if b then whenOne else whenZero) src acc spare ret p) =
      some (reading d after src (b :: acc) spare ret p) := by
    cases d <;>
      simp [reading, atPos, pushTick (write false), pushTick (write true)] <;> register_step
  exact next first (one second)

private theorem marker (d : Bool) (q after : Nat)
    (op : ∀ k : Bool, machine.code (cursor k q) = .push 4 true (cursor k after))
    (src acc spare ret p : Word) :
    Path (reading d q src acc spare ret p) 1 (reading d after src acc spare ret (true :: p)) := by
  apply one
  cases d <;> simp [reading, atPos, pushTick (op false), pushTick (op true)] <;> register_step

private theorem header (d a b c : Bool) (src acc spare ret p : Word) :
    Path (reading d 1 (a :: b :: c :: src) acc spare ret (true :: p)) 7
      (reading d (if c then 19 else if a then (if b then 1 else 20) else 16)
        src (c :: b :: a :: acc) spare ret p) := by
  have first : tick (reading d 1 (a :: b :: c :: src) acc spare ret (true :: p)) =
      some (reading d 2 (a :: b :: c :: src) acc spare ret p) := by
    have op : ∀ k : Bool, machine.code (cursor k 1) = .pop 4 (cursor k 24) (cursor k 2)
        (cursor k 2) := by scan_code
    cases d <;>
      simp [reading, atPos, popTick (op false), popTick (op true), branch] <;> register_step
  apply next first
  cases a <;> cases b <;> cases c
  · exact chain (copyBit d 2 3 4 5 false (by scan_code) (by scan_code)
      (false :: false :: src) acc spare ret p)
      (chain (copyBit d 5 7 8 11 false (by scan_code) (by scan_code)
      (false :: src) (false :: acc) spare ret p)
        (copyBit d 11 13 14 16 false (by scan_code) (by scan_code)
      src (false :: false :: acc) spare ret p))
  · exact chain (copyBit d 2 3 4 5 false (by scan_code) (by scan_code)
      (false :: true :: src) acc spare ret p)
      (chain (copyBit d 5 7 8 11 false (by scan_code) (by scan_code)
      (true :: src) (false :: acc) spare ret p)
        (copyBit d 11 13 14 19 true (by scan_code) (by scan_code)
      src (false :: false :: acc) spare ret p))
  · exact chain (copyBit d 2 3 4 5 false (by scan_code) (by scan_code)
      (true :: false :: src) acc spare ret p)
      (chain (copyBit d 5 7 8 11 true (by scan_code) (by scan_code)
      (false :: src) (false :: acc) spare ret p)
        (copyBit d 11 13 14 16 false (by scan_code) (by scan_code)
      src (true :: false :: acc) spare ret p))
  · exact chain (copyBit d 2 3 4 5 false (by scan_code) (by scan_code)
      (true :: true :: src) acc spare ret p)
      (chain (copyBit d 5 7 8 11 true (by scan_code) (by scan_code)
      (true :: src) (false :: acc) spare ret p)
        (copyBit d 11 13 14 19 true (by scan_code) (by scan_code)
      src (true :: false :: acc) spare ret p))
  · exact chain (copyBit d 2 3 4 6 true (by scan_code) (by scan_code)
      (false :: false :: src) acc spare ret p)
      (chain (copyBit d 6 9 10 12 false (by scan_code) (by scan_code)
      (false :: src) (true :: acc) spare ret p)
        (copyBit d 12 15 14 20 false (by scan_code) (by scan_code)
      src (false :: true :: acc) spare ret p))
  · exact chain (copyBit d 2 3 4 6 true (by scan_code) (by scan_code)
      (false :: true :: src) acc spare ret p)
      (chain (copyBit d 6 9 10 12 false (by scan_code) (by scan_code)
      (true :: src) (true :: acc) spare ret p)
        (copyBit d 12 15 14 19 true (by scan_code) (by scan_code)
      src (false :: true :: acc) spare ret p))
  · exact chain (copyBit d 2 3 4 6 true (by scan_code) (by scan_code)
      (true :: false :: src) acc spare ret p)
      (chain (copyBit d 6 9 10 22 true (by scan_code) (by scan_code)
      (false :: src) (true :: acc) spare ret p)
        (copyBit d 22 17 14 1 false (by scan_code) (by scan_code)
      src (true :: true :: acc) spare ret p))
  · exact chain (copyBit d 2 3 4 6 true (by scan_code) (by scan_code)
      (true :: true :: src) acc spare ret p)
      (chain (copyBit d 6 9 10 22 true (by scan_code) (by scan_code)
      (true :: src) (true :: acc) spare ret p)
        (copyBit d 22 17 14 19 true (by scan_code) (by scan_code)
      src (true :: true :: acc) spare ret p))

private theorem payload (d : Bool) (n : Nat) (src acc spare ret p : Word) :
    Path (reading d 16 (List.replicate n true ++ false :: src) acc spare ret p)
      (2 * n + 2)
      (reading d 1 src (false :: (List.replicate n true ++ acc)) spare ret p) := by
  induction n generalizing acc with
  | zero =>
    exact copyBit d 16 17 18 1 false (by scan_code)
      (by scan_code) src acc spare ret p
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have first := copyBit d 16 17 18 16 true (by scan_code)
      (by scan_code) (List.replicate n true ++ false :: src) acc spare ret p
    have bits : List.replicate n true ++ true :: acc =
        (true :: List.replicate n true) ++ acc := by
      calc
        _ = (List.replicate n true ++ [true]) ++ acc :=
          (List.append_assoc (List.replicate n true) [true] acc).symm
        _ = _ := by rw [← List.replicate_succ', List.replicate_succ]
    simpa only [bits, List.replicate_succ, List.cons_append] using
      (retime (chain first (ih (true :: acc))) (show 2 + (2 * n + 2) = 2 * (n + 1) + 2 by omega))

private theorem positive {w : Word} {n : Nat} (h : Tree w n) : 0 < n := by
  cases h <;> omega

private theorem walk (d : Bool) {w : Word} {n : Nat} (h : Tree w n)
    (src acc spare ret p : Word) :
    Path (reading d 1 (w ++ src) acc spare ret (true :: p))
      (2 * w.length + 2 * n - 1)
      (reading d 1 src (w.reverse ++ acc) spare ret p) := by
  induction h generalizing src acc p with
  | leaf b n =>
    simp only [List.cons_append, List.append_assoc, List.reverse_cons,
      List.reverse_append, List.reverse_replicate, List.reverse_nil, List.nil_append,
      List.length_append, List.length_cons, List.length_replicate, List.length_nil]
    apply retime (chain
      (header d false b false (List.replicate n true ++ false :: src) acc spare ret p)
      (payload d n src (false :: b :: false :: acc) spare ret p))
    omega
  | emptyContext => exact header d true true false src acc spare ret p
  | @pair a b x y m n hx hy ix iy =>
    have root := header d a b true (x ++ (y ++ src)) acc spare ret p
    have first := marker d 19 21 (by scan_code)
      (x ++ (y ++ src)) (true :: b :: a :: acc) spare ret p
    have second := marker d 21 1 (by scan_code)
      (x ++ (y ++ src)) (true :: b :: a :: acc) spare ret (true :: p)
    have l := ix (y ++ src) (true :: b :: a :: acc) (true :: p)
    have r := iy src (x.reverse ++ (true :: b :: a :: acc)) p
    have hm := positive hx
    have hn := positive hy
    simp only [List.reverse_cons, List.reverse_append, List.append_assoc,
      List.cons_append, List.length_append, List.length_cons, List.length_nil]
    apply retime (chain root (chain first (chain second (chain l r))))
    omega
  | @triple x y z m n l hx hy hz ix iy iz =>
    let tail := x ++ (y ++ (z ++ src))
    let written := false :: false :: true :: acc
    have root := header d true false false tail acc spare ret p
    have first := marker d 20 19 (by scan_code) tail written spare ret p
    have second := marker d 19 21 (by scan_code) tail written spare ret (true :: p)
    have third := marker d 21 1 (by scan_code) tail written spare ret (true :: true :: p)
    have left := ix (y ++ (z ++ src)) written (true :: true :: p)
    have mid := iy (z ++ src) (x.reverse ++ written) (true :: p)
    have right := iz src (y.reverse ++ (x.reverse ++ written)) p
    have hm := positive hx
    have hn := positive hy
    have hl := positive hz
    simp only [List.reverse_cons, List.reverse_append, List.append_assoc,
      List.cons_append, List.length_append, List.length_cons, List.length_nil]
    apply retime (chain root (chain first (chain second (chain third
      (chain left (chain mid right))))))
    omega

private theorem empty (d : Bool) (src acc spare ret : Word) :
    Path (reading d 1 src acc spare ret []) 1 (reading d 24 src acc spare ret []) := by
  have op : ∀ k : Bool, machine.code (cursor k 1) = .pop 4 (cursor k 24)
      (cursor k 2) (cursor k 2) := by scan_code
  apply one
  cases d <;> simp [reading, atPos, popTick (op false), popTick (op true), branch] <;> register_step

private def fee (x : Subtree) : Nat := 2 * x.bits.length + 2 * x.nodes

private theorem readTree (d : Bool) (x : Subtree) (src acc spare ret : Word) :
    Path (reading d 0 (x.bits ++ src) acc spare ret []) (fee x + 1)
      (reading d 24 src (x.bits.reverse ++ acc) spare ret []) := by
  have start := marker d 0 1 (by scan_code) (x.bits ++ src) acc spare ret []
  have done := empty d src (x.bits.reverse ++ acc) spare ret
  have hn := positive x.valid
  apply retime (chain start (chain (walk d x.valid src acc spare ret []) done))
  unfold fee
  omega

private theorem skip (q e q₁ q₂ q₃ dst : Fin 305)
    (h₁ : machine.code q = .pop 0 e q₁ q₁)
    (h₂ : machine.code q₁ = .pop 0 e q₂ q₂)
    (h₃ : machine.code q₂ = .pop 0 e q₃ q₃)
    (h₄ : machine.code q₃ = .goto dst)
    (a b c : Bool) (src out spare ret p : Word) :
    Path (atPos q (a :: b :: c :: src) out spare ret p) 4
      (atPos dst src out spare ret p) := by
  have last : tick (atPos q₃ src out spare ret p) = some (atPos dst src out spare ret p) := by
    exact gotoTick h₄ _
  cases a <;> cases b <;> cases c <;>
    exact next (step_read q e q₁ q₁ h₁ _ _ _ _ _)
      (next (step_read q₁ e q₂ q₂ h₂ _ _ _ _ _)
        (next (step_read q₂ e q₃ q₃ h₃ _ _ _ _ _) (one last)))

private theorem putReturn (q dst : Fin 305) (bit : Bool)
    (op : machine.code q = .push 3 bit dst) (src out spare : Word) :
    Path (atPos q src out spare [] []) 1 (atPos dst src out spare [bit] []) := by
  apply one
  simp only [atPos, pushTick op] <;> register_step

private theorem takeReturn (q e z o : Fin 305)
    (op : machine.code q = .pop 3 e z o) (src out spare ret : Word) :
    Path (atPos q src out spare ret []) 1
      (atPos (branch ret e z o) src out spare ret.tail []) := by
  apply one
  simp only [atPos, popTick op] <;> register_step

private theorem putPending (q dst : Fin 305) (op : machine.code q = .push 4 true dst)
    (src out spare p : Word) :
    Path (atPos q src out spare [] p) 1 (atPos dst src out spare [] (true :: p)) := by
  apply one
  simp only [atPos, pushTick op] <;> register_step

private theorem startCopy (q e z o dst : Fin 305)
    (pop : machine.code q = .pop 2 e z o)
    (whenZero : machine.code z = .push 3 false q)
    (whenOne : machine.code o = .push 3 true q)
    (go : machine.code e = .goto dst)
    (src out w tmp : Word) :
    Path (atPos q src out w tmp []) (2 * w.length + 2)
      (atPos dst src out [] (w.reverse ++ tmp) []) := by
  induction w generalizing tmp with
  | nil =>
    apply next (q := atPos e src out [] tmp [])
    · simp only [atPos, popTick pop, branch] <;> register_step
    · apply one
      simp only [atPos, gotoTick go, List.reverse_nil, List.nil_append]
  | cons b w ih =>
    have first : tick (atPos q src out (b :: w) tmp []) =
        some (atPos (if b then o else z) src out w tmp []) := by
      cases b <;> simp [atPos, popTick pop, branch] <;> register_step
    have second : tick (atPos (if b then o else z) src out w tmp []) =
        some (atPos q src out w (b :: tmp) []) := by
      cases b <;> simp [atPos, pushTick whenZero, pushTick whenOne] <;> register_step
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    apply retime (next first (next second (ih (b :: tmp))))
    omega

private theorem fan (src out spare tmp : Word) :
    Path (atPos 189 src out spare tmp []) (3 * tmp.length + 2)
      (atPos 195 src (tmp.reverse ++ out) (tmp.reverse ++ spare) [] []) := by
  have pop : machine.code 189 = .pop 3 190 191 193 := by shared_code
  have go : machine.code 190 = .goto 195 := by shared_code
  have zeroOut : machine.code 191 = .push 1 false 192 := by shared_code
  have oneOut : machine.code 193 = .push 1 true 194 := by shared_code
  have zeroSpare : machine.code 192 = .push 2 false 189 := by shared_code
  have oneSpare : machine.code 194 = .push 2 true 189 := by shared_code
  induction tmp generalizing out spare with
  | nil =>
    apply next (q := atPos 190 src out spare [] [])
    · exact (popTick pop (slots src out spare [] [])).trans
        (sameRegisters _ (set3 src out spare [] [] []))
    · exact @one (atPos 190 src out spare [] []) (atPos 195 src out spare [] [])
        (gotoTick go (slots src out spare [] []))
  | cons b xs ih =>
    have first : tick (atPos 189 src out spare (b :: xs) []) =
        some (atPos (if b then 193 else 191) src out spare xs []) := by
      refine (popTick pop (slots src out spare (b :: xs) [])).trans ?_
      cases b <;> exact sameRegisters _ (set3 src out spare _ [] xs)
    have second : tick (atPos (if b then 193 else 191) src out spare xs []) =
        some (atPos (if b then 194 else 192) src (b :: out) spare xs []) := by
      cases b
      · exact (pushTick zeroOut (slots src out spare xs [])).trans
          (sameRegisters _ (set1 src out spare xs [] (false :: out)))
      · exact (pushTick oneOut (slots src out spare xs [])).trans
          (sameRegisters _ (set1 src out spare xs [] (true :: out)))
    have third : tick (atPos (if b then 194 else 192) src (b :: out) spare xs []) =
        some (atPos 189 src (b :: out) (b :: spare) xs []) := by
      cases b
      · exact (pushTick zeroSpare (slots src (false :: out) spare xs [])).trans
          (sameRegisters _ (set2 src (false :: out) spare xs [] (false :: spare)))
      · exact (pushTick oneSpare (slots src (true :: out) spare xs [])).trans
          (sameRegisters _ (set2 src (true :: out) spare xs [] (true :: spare)))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    apply retime (next first (next second (next third (ih (b :: out) (b :: spare)))))
    omega

private theorem replay (src out tmp : Word) :
    Path (atPos 237 src out [] tmp []) (2 * tmp.length + 2)
      (atPos 241 src (tmp.reverse ++ out) [] [] []) := by
  have pop : machine.code 237 = .pop 3 238 239 240 := by shared_code
  have go : machine.code 238 = .goto 241 := by shared_code
  have zeroOut : machine.code 239 = .push 1 false 237 := by shared_code
  have oneOut : machine.code 240 = .push 1 true 237 := by shared_code
  induction tmp generalizing out with
  | nil =>
    apply next (q := atPos 238 src out [] [] [])
    · exact (popTick pop (slots src out [] [] [])).trans
        (sameRegisters _ (set3 src out [] [] [] []))
    · exact @one (atPos 238 src out [] [] []) (atPos 241 src out [] [] [])
        (gotoTick go (slots src out [] [] []))
  | cons b xs ih =>
    have first : tick (atPos 237 src out [] (b :: xs) []) =
        some (atPos (if b then 240 else 239) src out [] xs []) := by
      refine (popTick pop (slots src out [] (b :: xs) [])).trans ?_
      cases b <;> exact sameRegisters _ (set3 src out [] _ [] xs)
    have second : tick (atPos (if b then 240 else 239) src out [] xs []) =
        some (atPos 237 src (b :: out) [] xs []) := by
      cases b
      · exact (pushTick zeroOut (slots src out [] xs [])).trans
          (sameRegisters _ (set1 src out [] xs [] (false :: out)))
      · exact (pushTick oneOut (slots src out [] xs [])).trans
          (sameRegisters _ (set1 src out [] xs [] (true :: out)))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    apply retime (next first (next second (ih (b :: out))))
    omega

private theorem clear (src out spare : Word) :
    Path (atPos 259 src out spare [] []) (spare.length + 2)
      (atPos 261 src out [] [] []) := by
  have pop : machine.code 259 = .pop 2 260 259 259 := by shared_code
  have go : machine.code 260 = .goto 261 := by shared_code
  induction spare with
  | nil =>
    apply next (q := atPos 260 src out [] [] [])
    · exact (popTick pop (slots src out [] [] [])).trans
        (sameRegisters _ (set2 src out [] [] [] []))
    · exact one (gotoTick go (slots src out [] [] []))
  | cons b xs ih =>
    apply next _ ih
    refine (popTick pop (slots src out (b :: xs) [] [])).trans ?_
    cases b <;> exact sameRegisters _ (set2 src out _ [] [] xs)

private theorem restore (src out : Word) :
    Path (atPos 261 src out [] [] []) (2 * out.length + 2)
      (atPos 266 (out.reverse ++ src) [] [] [] []) := by
  have pop : machine.code 261 = .pop 1 262 263 264 := by shared_code
  have go : machine.code 262 = .goto 266 := by shared_code
  have zeroSrc : machine.code 263 = .push 0 false 261 := by shared_code
  have oneSrc : machine.code 264 = .push 0 true 261 := by shared_code
  induction out generalizing src with
  | nil =>
    apply next (q := atPos 262 src [] [] [] [])
    · exact (popTick pop (slots src [] [] [] [])).trans
        (sameRegisters _ (set1 src [] [] [] [] []))
    · exact @one (atPos 262 src [] [] [] []) (atPos 266 src [] [] [] [])
        (gotoTick go (slots src [] [] [] []))
  | cons b xs ih =>
    have first : tick (atPos 261 src (b :: xs) [] [] []) =
        some (atPos (if b then 264 else 263) src xs [] [] []) := by
      refine (popTick pop (slots src (b :: xs) [] [] [])).trans ?_
      cases b <;> exact sameRegisters _ (set1 src _ [] [] [] xs)
    have second : tick (atPos (if b then 264 else 263) src xs [] [] []) =
        some (atPos 261 (b :: src) xs [] [] []) := by
      cases b
      · exact (pushTick zeroSrc (slots src xs [] [] [])).trans
          (sameRegisters _ (set0 src xs [] [] [] (false :: src)))
      · exact (pushTick oneSrc (slots src xs [] [] [])).trans
          (sameRegisters _ (set0 src xs [] [] [] (true :: src)))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    apply retime (next first (next second (ih (b :: src))))
    omega

private theorem writeBit (q dst : Fin 305) (b : Bool)
    (op : machine.code q = .push 1 b dst) (src out spare : Word) :
    Path (atPos q src out spare [] []) 1 (atPos dst src (b :: out) spare [] []) := by
  apply one
  simp only [atPos, pushTick op] <;> register_step

private theorem jump (q dst : Fin 305) (op : machine.code q = .goto dst)
    (src out spare : Word) :
    Path (atPos q src out spare [] []) 1 (atPos dst src out spare [] []) := by
  apply one
  exact gotoTick op _

private theorem jumpWrite (q write dst : Fin 305) (b : Bool)
    (go : machine.code q = .goto write) (push : machine.code write = .push 1 b dst)
    (src out spare : Word) :
    Path (atPos q src out spare [] []) 2 (atPos dst src (b :: out) spare [] []) :=
  chain (jump q write go src out spare) (writeBit write dst b push src out spare)

private abbrev app : Word := [true, false, true]

private theorem writeTwo (src out : Word) :
    Path (atPos 141 src out [] [] []) 13 (atPos 154 src (app ++ app ++ out) [] [] []) := by
  have first := jumpWrite 141 142 143 true (by shared_code) (by shared_code) src out []
  have second := jumpWrite 143 144 145 false (by shared_code) (by shared_code) src (true :: out) []
  have third := jumpWrite 145 146 147 true (by shared_code) (by shared_code)
    src (false :: true :: out) []
  have fourth := jumpWrite 147 148 149 true (by shared_code) (by shared_code) src (app ++ out) []
  have fifth := jumpWrite 149 150 151 false (by shared_code) (by shared_code)
    src (true :: (app ++ out)) []
  have sixth := jumpWrite 151 152 153 true (by shared_code) (by shared_code)
    src (false :: true :: (app ++ out)) []
  have last := jump 153 154 (by shared_code) src (app ++ app ++ out) []
  have firstPair : Path (atPos 141 src out [] [] []) 4
      (atPos 145 src (false :: true :: out) [] [] []) :=
    @chain (atPos 141 src out [] [] []) (atPos 143 src (true :: out) [] [] [])
      (atPos 145 src (false :: true :: out) [] [] []) 2 2 first second
  have oneApp : Path (atPos 141 src out [] [] []) 6 (atPos 147 src (app ++ out) [] [] []) :=
    @chain (atPos 141 src out [] [] []) (atPos 145 src (false :: true :: out) [] [] [])
      (atPos 147 src (app ++ out) [] [] []) 4 2 firstPair third
  have secondPair : Path (atPos 147 src (app ++ out) [] [] []) 4
      (atPos 151 src (false :: true :: (app ++ out)) [] [] []) :=
    @chain (atPos 147 src (app ++ out) [] [] []) (atPos 149 src (true :: (app ++ out)) [] [] [])
      (atPos 151 src (false :: true :: (app ++ out)) [] [] []) 2 2 fourth fifth
  have nextApp : Path (atPos 147 src (app ++ out) [] [] []) 6
      (atPos 153 src (app ++ app ++ out) [] [] []) :=
    @chain (atPos 147 src (app ++ out) [] [] [])
      (atPos 151 src (false :: true :: (app ++ out)) [] [] [])
      (atPos 153 src (app ++ app ++ out) [] [] []) 4 2 secondPair sixth
  have twoApps : Path (atPos 141 src out [] [] []) 12
      (atPos 153 src (app ++ app ++ out) [] [] []) :=
    @chain (atPos 141 src out [] [] []) (atPos 147 src (app ++ out) [] [] [])
      (atPos 153 src (app ++ app ++ out) [] [] []) 6 6 oneApp nextApp
  exact @chain (atPos 141 src out [] [] []) (atPos 153 src (app ++ app ++ out) [] [] [])
    (atPos 154 src (app ++ app ++ out) [] [] []) 12 1 twoApps last

private theorem writeOne (src out spare : Word) :
    Path (atPos 226 src out spare [] []) 7 (atPos 233 src (app ++ out) spare [] []) := by
  have first := jumpWrite 226 227 228 true (by shared_code) (by shared_code) src out spare
  have second := jumpWrite 228 229 230 false (by shared_code) (by shared_code) src (true :: out) spare
  have third := jumpWrite 230 231 232 true (by shared_code) (by shared_code)
    src (false :: true :: out) spare
  have last := jump 232 233 (by shared_code) src (app ++ out) spare
  have firstPair : Path (atPos 226 src out spare [] []) 4
      (atPos 230 src (false :: true :: out) spare [] []) :=
    @chain (atPos 226 src out spare [] []) (atPos 228 src (true :: out) spare [] [])
      (atPos 230 src (false :: true :: out) spare [] []) 2 2 first second
  have oneApp : Path (atPos 226 src out spare [] []) 6 (atPos 232 src (app ++ out) spare [] []) :=
    @chain (atPos 226 src out spare [] []) (atPos 230 src (false :: true :: out) spare [] [])
      (atPos 232 src (app ++ out) spare [] []) 4 2 firstPair third
  exact @chain (atPos 226 src out spare [] []) (atPos 232 src (app ++ out) spare [] [])
    (atPos 233 src (app ++ out) spare [] []) 6 1 oneApp last

/-- The annotation group uses one pending position per type tree. Only
the last tree pays for the empty pending test and the return dispatch. -/
private theorem two (b a : Subtree) (tail out spare : Word) :
    Path (atPos 258 (b.bits ++ (a.bits ++ tail)) out spare [] []) (fee b + fee a + 2)
      (atPos 259 tail out (a.bits.reverse ++ (b.bits.reverse ++ spare)) [] []) := by
  let src := b.bits ++ (a.bits ++ tail)
  let saved := a.bits.reverse ++ (b.bits.reverse ++ spare)
  have h := chain (putPending 258 155 (by shared_code) src out spare [])
    (chain (marker false 0 1 (by scan_code) src spare out [] [true])
    (chain (walk false b.valid (a.bits ++ tail) spare out [] [true])
    (chain (walk false a.valid tail (b.bits.reverse ++ spare) out [] [])
    (chain (empty false tail saved out [])
      (takeReturn 179 259 180 185 (by shared_code) tail out saved [])))))
  have hb := positive b.valid
  have ha := positive a.valid
  apply retime h
  unfold fee
  omega

private theorem three (c b a : Subtree) (tail out spare : Word) :
    Path (atPos 257 (c.bits ++ (b.bits ++ (a.bits ++ tail))) out spare [] [])
      (fee c + fee b + fee a + 2)
      (atPos 259 tail out (a.bits.reverse ++ (b.bits.reverse ++ (c.bits.reverse ++ spare))) [] []) := by
  let src := c.bits ++ (b.bits ++ (a.bits ++ tail))
  let saved := a.bits.reverse ++ (b.bits.reverse ++ (c.bits.reverse ++ spare))
  have h := chain (putPending 257 258 (by shared_code) src out spare [])
    (chain (putPending 258 155 (by shared_code) src out spare [true])
    (chain (marker false 0 1 (by scan_code) src spare out [] [true, true])
    (chain (walk false c.valid (b.bits ++ (a.bits ++ tail)) spare out [] [true, true])
    (chain (walk false b.valid (a.bits ++ tail) (c.bits.reverse ++ spare) out [] [true])
    (chain (walk false a.valid tail (b.bits.reverse ++ (c.bits.reverse ++ spare)) out [] [])
    (chain (empty false tail saved out [])
      (takeReturn 179 259 180 185 (by shared_code) tail out saved [])))))))
  have hc := positive c.valid
  have hb := positive b.valid
  have ha := positive a.valid
  apply retime h
  unfold fee
  omega

private theorem copyFirst (x src out : Word) :
    Path (atPos 185 src out (x.reverse ++ []) [] []) (5 * x.length + 4)
      (atPos 195 src (x.reverse ++ out) x.reverse [] []) := by
  have copied := startCopy 185 186 187 188 189
    (by shared_code) (by shared_code) (by shared_code) (by shared_code) src out x.reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at copied
  have h := chain copied (fan src out [] x)
  simp only [List.append_nil] at h ⊢
  apply retime h
  omega

private theorem copySecond (x src out : Word) :
    Path (atPos 233 src out x.reverse [] []) (4 * x.length + 4)
      (atPos 241 src (x.reverse ++ out) [] [] []) := by
  have copied := startCopy 233 234 235 236 237
    (by shared_code) (by shared_code) (by shared_code) (by shared_code) src out x.reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at copied
  have h := chain copied (replay src out x)
  apply retime h
  omega

private theorem finish (src out spare : Word) :
    Path (atPos 259 src out spare [] []) (spare.length + 2 + (2 * out.length + 2))
      (atPos 266 (out.reverse ++ src) [] [] [] []) := chain (clear src out spare) (restore src out)

def start (r : Redex) : Position := (129, (entry r).registers)

def finishAt (r : Redex) : Position := atPos 266 (outputWord r) [] [] [] []

private theorem kPath (pre : Word) (x y b a : Subtree) (tail : Word) :
    Path (start (.k pre x y b a tail)) (cost (.k pre x y b a tail) - 1)
      (finishAt (.k pre x y b a tail)) := by
  let ann := b.bits ++ (a.bits ++ tail)
  let body := y.bits ++ ([false, true, true] ++ ann)
  let arg := x.bits ++ (app ++ body)
  let spare := x.bits.reverse ++ []
  let out := y.bits.reverse ++ pre.reverse
  have h := chain (takeReturn 129 304 130 136 (by shared_code) (app ++ arg) pre.reverse [] [false])
    (chain (skip 130 134 131 132 133 135 (by shared_code) (by shared_code)
      (by shared_code) (by shared_code) true false true arg pre.reverse [] [] [])
    (chain (putReturn 135 155 false (by shared_code) arg pre.reverse [])
    (chain (readTree false x (app ++ body) [] pre.reverse [false])
    (chain (takeReturn 179 259 180 185 (by shared_code) (app ++ body) pre.reverse spare [false])
    (chain (skip 180 184 181 182 183 201 (by shared_code) (by shared_code)
      (by shared_code) (by shared_code) true false true body pre.reverse spare [] [])
    (chain (readTree true y ([false, true, true] ++ ann) pre.reverse spare [])
    (chain (takeReturn 225 247 226 252 (by shared_code) ([false, true, true] ++ ann) out spare [])
    (chain (skip 247 251 248 249 250 258 (by shared_code) (by shared_code)
      (by shared_code) (by shared_code) false true true ann out spare [] [])
    (chain (two b a tail out spare)
      (finish tail out (a.bits.reverse ++ (b.bits.reverse ++ spare))))))))))))
  have eq : inputWord (.k pre x y b a tail) = app ++ arg := by
    simp only [inputWord, arg, body, ann, List.append_assoc]
  simp only [start, entry, eq, finishAt, outputWord, List.append_assoc]
  simp only [out, spare, List.reverse_append, List.reverse_reverse, List.append_assoc] at h
  apply retime h
  simp only [cost, fee, List.length_append, List.length_reverse, List.length_nil]
  omega

private theorem sPath (pre : Word) (x h g c b a : Subtree) (tail : Word) :
    Path (start (.s pre x h g c b a tail)) (cost (.s pre x h g c b a tail) - 1)
      (finishAt (.s pre x h g c b a tail)) := by
  let ann := c.bits ++ (b.bits ++ (a.bits ++ tail))
  let gPart := g.bits ++ ([true, false, false] ++ ann)
  let hPart := h.bits ++ (app ++ gPart)
  let afterX := app ++ hPart
  let arg := x.bits ++ afterX
  let first := app ++ app ++ pre.reverse
  let firstX := x.bits.reverse ++ first
  let afterH := h.bits.reverse ++ firstX
  let secondX := x.bits.reverse ++ (app ++ afterH)
  let out := g.bits.reverse ++ secondX
  have p₁ := chain (takeReturn 129 304 130 136 (by shared_code) (app ++ arg) pre.reverse [] [true])
    (chain (skip 136 140 137 138 139 141 (by shared_code) (by shared_code)
      (by shared_code) (by shared_code) true false true arg pre.reverse [] [] [])
    (chain (writeTwo arg pre.reverse)
    (chain (putReturn 154 155 true (by shared_code) arg first [])
    (chain (readTree false x afterX [] first [true])
    (chain (takeReturn 179 259 180 185 (by shared_code) afterX first (x.bits.reverse ++ []) [true])
      (copyFirst x.bits afterX first))))))
  have p₂ := chain (skip 195 199 196 197 198 200 (by shared_code) (by shared_code)
    (by shared_code) (by shared_code) true false true hPart firstX x.bits.reverse [] [])
    (chain (putReturn 200 201 false (by shared_code) hPart firstX x.bits.reverse)
    (chain (readTree true h (app ++ gPart) firstX x.bits.reverse [false])
    (chain (takeReturn 225 247 226 252 (by shared_code) (app ++ gPart) afterH x.bits.reverse [false])
    (chain (writeOne (app ++ gPart) afterH x.bits.reverse)
      (copySecond x.bits (app ++ gPart) (app ++ afterH))))))
  have p₃ := chain (skip 241 245 242 243 244 246 (by shared_code) (by shared_code)
    (by shared_code) (by shared_code) true false true gPart secondX [] [] [])
    (chain (putReturn 246 201 true (by shared_code) gPart secondX [])
    (chain (readTree true g ([true, false, false] ++ ann) secondX [] [true])
    (chain (takeReturn 225 247 226 252 (by shared_code) ([true, false, false] ++ ann) out [] [true])
    (chain (skip 252 256 253 254 255 257 (by shared_code) (by shared_code)
      (by shared_code) (by shared_code) true false false ann out [] [] [])
    (chain (three c b a tail out [])
      (finish tail out (a.bits.reverse ++ (b.bits.reverse ++ (c.bits.reverse ++ [])))))))))
  have eq : inputWord (.s pre x h g c b a tail) = app ++ arg := by
    simp only [inputWord, arg, afterX, hPart, gPart, ann, List.append_assoc]
  have path := chain p₁ (chain p₂ p₃)
  simp only [start, entry, eq, finishAt, outputWord, List.append_assoc]
  simp only [out, secondX, afterH, firstX, first, List.reverse_append, List.reverse_reverse,
    List.append_assoc, show app.reverse = app from rfl] at path
  apply retime path
  simp only [cost, fee, app, List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  omega

/-- The segment has a genuine successor at every earlier instruction and
keeps every register within its initial length plus the elapsed instructions. -/
def Segment (r : Redex) (observed : Nat → Option Position) : Prop :=
  0 < cost r - 1 ∧ observed (cost r - 1) = some (finishAt r) ∧
    ∀ k, k ≤ cost r - 1 → ∃ p, observed k = some p ∧
      (∀ j, (p.2 j).length ≤ ((start r).2 j).length + k) ∧
      ∀ fuel, Complexity.StackMachine.run machine fuel ⟨(start r).1, (start r).2⟩ =
        Complexity.StackMachine.run machine (fuel - k) ⟨p.1, p.2⟩

def observe (r : Redex) (n : Nat) : Option Position := follow n (start r)

/-- From the actual dispatch to the restoration entry, the shared scans
consume one fewer stack instruction than the separate contraction machine. -/
theorem segment (r : Redex) : Segment r (observe r) := by
  have path : Path (start r) (cost r - 1) (finishAt r) := by
    cases r with
    | k pre x y b a tail => exact kPath pre x y b a tail
    | s pre x h g c b a tail => exact sPath pre x h g c b a tail
  refine ⟨?_, path, ?_⟩
  · cases r <;> simp only [cost] <;> omega
  · intro k hk
    obtain ⟨p, reached, space⟩ := within path k hk
    exact ⟨p, reached, space, prefixRun reached⟩

end D5.S0.Rewriting.TypedSKSharedRoot
