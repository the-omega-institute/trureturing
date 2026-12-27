/- GID: D5/S0/Rewriting/TypedSKSharedPass
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKSharedPass
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The shared SK loop executes the selected step and returns the exact normal form in the original codec. -/

import D5.S0.Rewriting.TypedSKFrame
import D5.S0.Rewriting.TypedSKSharedRoot
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKSharedPass

open Complexity.StackMachine
open TypedSK (Ty Term HasType)
open TypedSK.Normalization (step? advance terminates)
open TypedSKCodec (encodeInput)
open TypedSKSharedLoop (machine)
open TypedSKRootRewrite (slots cost outputWord entry)
open TypedSKPostfixLabels (traversal label labelBits trail width)
open TypedSKLocate (locate)
open TypedSKTokenTurn (turn)
open TypedSKFrame (frame_run request observe scanTime restoreTime reversed)

abbrev Observation := Option (Bool × Registers 4)

private def atState (q : Fin 305) (r : Registers 4) (fuel : Nat) : Observation :=
  run machine fuel ⟨q, r⟩

/-- A successful local halt is replaced by a jump in the shared machine.
Failure exits may differ, so the simulation below consumes only successful
runs. The special normal exit of the locator is treated separately. -/
private def mapped {k n : Nat} (loc : Fin (n + 1) → Fin 305) (index : Fin (k + 1) → Fin 5)
    (dst : Fin 305) (src : Instruction k n) (out : Instruction 4 304) : Prop :=
  match src with
  | .halt true => out = .goto dst
  | .halt false => True
  | .goto q => out = .goto (loc q)
  | .push j b q => out = .push (index j) b (loc q)
  | .pop j e z o => out = .pop (index j) (loc e) (loc z) (loc o)
  | .peek j e z o => out = .peek (index j) (loc e) (loc z) (loc o)

private structure Bridge (m : Machine) where
  loc : Fin (m.states + 1) → Fin 305
  index : Fin (m.stacks + 1) → Fin 5
  embed : Registers m.stacks → Registers 4
  dst : Fin 305
  read : ∀ r i, embed r (index i) = r i
  write : ∀ r i v, Complexity.StackMachine.set (embed r) (index i) v =
    embed (Complexity.StackMachine.set r i v)
  code : ∀ q, mapped loc index dst (m.code q) (machine.code (loc q))

open TypedSKSharedRoot (Position tick follow)

private def Relay (start last : Position) (n : Nat) : Prop :=
  follow n start = some last ∧ ∀ fuel,
    atState start.1 start.2 fuel = atState last.1 last.2 (fuel - n)

private theorem popTick {q e z o : Fin 305} {j : Fin 5}
    (op : machine.code q = .pop j e z o) (r : Registers 4) :
    tick (q, r) = some (branch (r j) e z o, Complexity.StackMachine.set r j (r j).tail) := by
  simp only [tick, op] <;> rfl

private theorem pushTick {q dst : Fin 305} {j : Fin 5} {b : Bool}
    (op : machine.code q = .push j b dst) (r : Registers 4) :
    tick (q, r) = some (dst, Complexity.StackMachine.set r j (b :: r j)) := by
  simp only [tick, op] <;> rfl

private theorem gotoTick {q dst : Fin 305} (op : machine.code q = .goto dst) (r : Registers 4) :
    tick (q, r) = some (dst, r) := by
  simp only [tick, op] <;> rfl

private theorem runTick {p q : Position} (step : tick p = some q) (fuel : Nat) :
    atState p.1 p.2 fuel = atState q.1 q.2 (fuel - 1) := by
  cases fuel with
  | zero => simp only [atState, Nat.zero_sub, run] <;> rfl
  | succ fuel =>
    unfold atState
    rw [Nat.succ_sub_one, run]
    unfold tick at step
    cases hc : machine.code p.1 <;> simp only [hc] at step ⊢
    all_goals cases step
    all_goals rfl

private theorem relayStep {p q last : Position} {n : Nat} (step : tick p = some q)
    (rest : Relay q last n) : Relay p last (n + 1) := by
  refine ⟨?_, ?_⟩
  · rw [follow, step]
    exact rest.1
  · intro fuel
    exact (runTick step fuel).trans ((rest.2 (fuel - 1)).trans
      (congrArg (atState last.1 last.2) (by omega)))

private theorem relay {m : Machine} (bridge : Bridge m) (c : Config m)
    (n : Nat) (out : Registers m.stacks)
    (done : run m n c = some (true, out))
    (short : ∀ k, k < n → run m k c = none) :
    Relay (bridge.loc c.state, bridge.embed c.registers)
      (bridge.dst, bridge.embed out) n := by
  induction n generalizing c with
  | zero => cases done
  | succ n ih =>
    have op := bridge.code c.state
    have advanceStep (next : Config m) (step : ∀ k, run m (k + 1) c = run m k next) :
        Relay (bridge.loc next.state, bridge.embed next.registers)
          (bridge.dst, bridge.embed out) n := by
      apply ih next
      · rw [← step]
        exact done
      · intro k hk
        rw [← step]
        exact short _ (by omega)
    cases hc : m.code c.state with
    | halt b =>
      have eq : (b, c.registers) = (true, out) := by simpa [run, hc] using done
      cases eq
      have hn : n = 0 := by
        by_cases ne : n = 0
        · exact ne
        · have bad := short 1 (by omega)
          simp [run, hc] at bad
      subst n
      simp only [hc, mapped] at op
      refine relayStep (q := (bridge.dst, bridge.embed c.registers)) ?_ ?_
      · exact gotoTick op (bridge.embed c.registers)
      · exact ⟨rfl, fun k => by simp only [Nat.sub_zero]⟩
    | goto q =>
      simp only [hc, mapped] at op
      refine relayStep (q := (bridge.loc q, bridge.embed c.registers)) ?_ ?_
      · exact gotoTick op (bridge.embed c.registers)
      · exact advanceStep ⟨q, c.registers⟩ (by intro k; simp only [run, hc])
    | push j b q =>
      simp only [hc, mapped] at op
      refine relayStep (q := (bridge.loc q, bridge.embed (set c.registers j (b :: c.registers j))))
        ?_ ?_
      · calc
          tick (bridge.loc c.state, bridge.embed c.registers) =
              some (bridge.loc q, Complexity.StackMachine.set (bridge.embed c.registers)
                (bridge.index j) (b :: bridge.embed c.registers (bridge.index j))) :=
                  pushTick op (bridge.embed c.registers)
          _ = _ := by rw [bridge.read, bridge.write]
      · exact advanceStep ⟨q, set c.registers j (b :: c.registers j)⟩
          (by intro k; simp only [run, hc])
    | pop j e z o =>
      simp only [hc, mapped] at op
      refine relayStep (q := (bridge.loc (branch (c.registers j) e z o),
        bridge.embed (set c.registers j (c.registers j).tail))) ?_ ?_
      · calc
          tick (bridge.loc c.state, bridge.embed c.registers) =
              some (branch (bridge.embed c.registers (bridge.index j))
                (bridge.loc e) (bridge.loc z) (bridge.loc o),
                Complexity.StackMachine.set (bridge.embed c.registers) (bridge.index j)
                  (bridge.embed c.registers (bridge.index j)).tail) :=
                    popTick op (bridge.embed c.registers)
          _ = _ := by rw [bridge.read, bridge.write, Complexity.StackProgram.branch_map]
      · exact advanceStep ⟨branch (c.registers j) e z o, set c.registers j (c.registers j).tail⟩
          (by intro k; simp only [run, hc])
    | peek j e z o =>
      simp only [hc, mapped] at op
      refine relayStep (q := (bridge.loc (branch (c.registers j) e z o), bridge.embed c.registers))
        ?_ ?_
      · calc
          tick (bridge.loc c.state, bridge.embed c.registers) =
              some (branch (bridge.embed c.registers (bridge.index j))
                (bridge.loc e) (bridge.loc z) (bridge.loc o), bridge.embed c.registers) := by
                  simp only [tick, op]
          _ = _ := by rw [bridge.read, Complexity.StackProgram.branch_map]
      · exact advanceStep ⟨branch (c.registers j) e z o, c.registers⟩
          (by intro k; simp only [run, hc])

private theorem port {m : Machine} (bridge : Bridge m) (c : Config m)
    (n : Nat) (out : Registers m.stacks)
    (h : ∀ fuel, run m fuel c = if n ≤ fuel then some (true, out) else none) :
    Relay (bridge.loc c.state, bridge.embed c.registers)
      (bridge.dst, bridge.embed out) n :=
  relay bridge c n out (by rw [h, ite_eq_left (Nat.le_refl _)])
    (by intro k hk; rw [h, ite_eq_right (by omega)])

private def position (offset : Nat) {n : Nat} (q : Fin n) : Fin 305 :=
  ⟨(offset + q.val) % 305, Nat.mod_lt _ (by decide)⟩


private def scanBridge : Bridge traversal where
  loc := position 0
  index := id
  embed := id
  dst := 77
  read := by intros; rfl
  write := by intros; rfl
  code := by
    intro q
    have small : q.val < 77 := q.isLt
    have bound : q.val < 305 := by omega
    simp only [machine, position, Nat.zero_add, Nat.mod_eq_of_lt bound, dite_eq_left small]
    cases h : traversal.code q with
    | halt b => cases b <;> simp only [mapped] <;> first | trivial | rfl
    | _ => simp only [mapped] <;> rfl

private def second : Bridge locate where
  loc := position 77
  index := id
  embed := id
  dst := 129
  read := by intros; rfl
  write := by intros; rfl
  code := by
    intro q
    have small : q.val < 52 := q.isLt
    have bound : 77 + q.val < 305 := by omega
    have start : ¬ 77 + q.val < 77 := by omega
    have last : 77 + q.val < 129 := by omega
    simp only [machine, position, Nat.mod_eq_of_lt bound, dite_eq_right start, dite_eq_left last,
      Nat.add_sub_cancel_left, Fin.eta]
    cases h : locate.code q with
    | halt b => cases b <;> simp only [mapped] <;> first | trivial | rfl
    | _ => simp only [mapped] <;> rfl

private def widen (j : Fin 3) : Fin 5 := Fin.castLE (by decide) j

private def extend (flag : Bool) (r : Registers 2) : Registers 4 :=
  slots (r 0) (r 1) (r 2) [flag] []

private theorem widenCases {P : Fin 3 → Prop} (j : Fin 3)
    (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) : P j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact h₀
  · refine Fin.cases ?_ (fun l => ?_) k
    · exact h₁
    · refine Fin.cases ?_ (fun x => Fin.elim0 x) l
      exact h₂

private theorem slotCases {P : Fin 5 → Prop} (j : Fin 5)
    (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) (h₄ : P 4) : P j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact h₀
  refine Fin.cases ?_ (fun k => ?_) k
  · exact h₁
  refine Fin.cases ?_ (fun k => ?_) k
  · exact h₂
  refine Fin.cases ?_ (fun k => ?_) k
  · exact h₃
  refine Fin.cases ?_ (fun k => Fin.elim0 k) k
  exact h₄

private def third (flag : Bool) : Bridge turn where
  loc := position 267
  index := widen
  embed := extend flag
  dst := 302
  read := by
    intro r j
    apply widenCases j <;> rfl
  write := by
    intro r j v
    funext i
    apply widenCases j
    · apply slotCases i <;> rfl
    · apply slotCases i <;> rfl
    · apply slotCases i <;> rfl
  code := by
    intro q
    have small : q.val < 35 := q.isLt
    have bound : 267 + q.val < 305 := by omega
    have h₁ : ¬ 267 + q.val < 77 := by omega
    have h₂ : ¬ 267 + q.val < 129 := by omega
    have h₃ : ¬ 267 + q.val < 267 := by omega
    have h₄ : 267 + q.val < 302 := by omega
    simp only [machine, position, Nat.mod_eq_of_lt bound, dite_eq_right h₁, dite_eq_right h₂,
      ite_eq_right h₃, dite_eq_left h₄, Nat.add_sub_cancel_left, Fin.eta]
    cases h : turn.code q with
    | halt b => cases b <;> simp only [mapped] <;> first | trivial | rfl
    | _ => simp only [mapped] <;> rfl

private theorem firstScan (Γ : List Ty) (t : Term) :
    Relay (0, (initial machine (encodeInput Γ t)).registers)
      (77, (TypedSKLocate.start (request Γ t)).registers) (scanTime Γ t) :=
  port scanBridge (initial traversal (encodeInput Γ t)) (scanTime Γ t)
    (TypedSKLocate.start (request Γ t)).registers (frame_run Γ t).1

private theorem locateRedex (Γ : List Ty) (t : Term) (n : Nat) (r : Registers 4)
    (h : ∀ fuel, (observe Γ t).position fuel = if n ≤ fuel then some (true, r) else none) :
    Relay (77, (TypedSKLocate.start (request Γ t)).registers) (129, r) n :=
  port second (TypedSKLocate.start (request Γ t)) n r h

private theorem turnFrame (Γ : List Ty) (t : Term) (flag : Bool) :
    Relay (267, slots (reversed Γ t) [] [] [flag] [])
      (302, slots (encodeInput Γ t) [] [] [flag] []) (restoreTime Γ t) :=
  port (third flag) (initial turn (reversed Γ t)) (restoreTime Γ t)
    (TypedSKTokenTurn.slots (encodeInput Γ t) [] []) (frame_run Γ t).2.2

private theorem appendPath {p q r : Position} {n m : Nat}
    (h : follow n p = some q) (g : follow m q = some r) :
    follow (n + m) p = some r := by
  induction n generalizing p with
  | zero =>
    have eq : p = q := Option.some.inj h
    subst p
    simpa only [Nat.zero_add] using g
  | succ n ih =>
    cases ht : tick p with
    | none => simp [follow, ht] at h
    | some p' =>
      rw [follow, ht] at h
      rw [Nat.succ_add, follow, ht]
      exact ih h

private def atBits (q : Fin 305) (src out labels actions tmp : Word) (fuel : Nat) : Observation :=
  atState q (slots src out labels actions tmp) fuel

private theorem set0 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 0 w = slots w out labels actions tmp := by
  funext j
  apply slotCases j <;> rfl

private theorem set1 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 1 w = slots src w labels actions tmp := by
  funext j
  apply slotCases j <;> rfl

private theorem set2 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 2 w = slots src out w actions tmp := by
  funext j
  apply slotCases j <;> rfl

private theorem set3 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 3 w = slots src out labels w tmp := by
  funext j
  apply slotCases j <;> rfl

private theorem set4 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 4 w = slots src out labels actions w := by
  funext j
  apply slotCases j <;> rfl

private theorem pop1 (q e z o : Fin 305) (op : machine.code q = .pop 1 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel =
      atBits (branch out e z o) src (out.tail) labels actions tmp (fuel - 1) := by
  refine runTick (p := (q, slots src out labels actions tmp))
    (q := (branch out e z o, slots src (out.tail) labels actions tmp)) ?_ fuel
  calc
    tick (q, slots src out labels actions tmp) =
      some (branch out e z o, Complexity.StackMachine.set
        (slots src out labels actions tmp) 1 out.tail) :=
          popTick op (slots src out labels actions tmp)
    _ = _ := congrArg (fun r : Registers 4 => some (branch out e z o, r))
      (set1 src out labels actions tmp out.tail)


private theorem pop2 (q e z o : Fin 305) (op : machine.code q = .pop 2 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel =
      atBits (branch labels e z o) src out (labels.tail) actions tmp (fuel - 1) := by
  refine runTick (p := (q, slots src out labels actions tmp))
    (q := (branch labels e z o, slots src out (labels.tail) actions tmp)) ?_ fuel
  calc
    tick (q, slots src out labels actions tmp) =
      some (branch labels e z o, Complexity.StackMachine.set
        (slots src out labels actions tmp) 2 labels.tail) :=
          popTick op (slots src out labels actions tmp)
    _ = _ := congrArg (fun r : Registers 4 => some (branch labels e z o, r))
      (set2 src out labels actions tmp labels.tail)

private theorem pop3 (q e z o : Fin 305) (op : machine.code q = .pop 3 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel =
      atBits (branch actions e z o) src out labels (actions.tail) tmp (fuel - 1) := by
  refine runTick (p := (q, slots src out labels actions tmp))
    (q := (branch actions e z o, slots src out labels (actions.tail) tmp)) ?_ fuel
  calc
    tick (q, slots src out labels actions tmp) =
      some (branch actions e z o, Complexity.StackMachine.set
        (slots src out labels actions tmp) 3 actions.tail) :=
          popTick op (slots src out labels actions tmp)
    _ = _ := congrArg (fun r : Registers 4 => some (branch actions e z o, r))
      (set3 src out labels actions tmp actions.tail)

private theorem pop4 (q e z o : Fin 305) (op : machine.code q = .pop 4 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel =
      atBits (branch tmp e z o) src out labels actions (tmp.tail) (fuel - 1) := by
  refine runTick (p := (q, slots src out labels actions tmp))
    (q := (branch tmp e z o, slots src out labels actions (tmp.tail))) ?_ fuel
  calc
    tick (q, slots src out labels actions tmp) =
      some (branch tmp e z o, Complexity.StackMachine.set
        (slots src out labels actions tmp) 4 tmp.tail) :=
          popTick op (slots src out labels actions tmp)
    _ = _ := congrArg (fun r : Registers 4 => some (branch tmp e z o, r))
      (set4 src out labels actions tmp tmp.tail)

private theorem push0 (q : Fin 305) (bit : Bool) (next : Fin 305)
    (op : machine.code q = .push 0 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel = atBits next (bit :: src) out labels actions tmp (fuel - 1) := by
  refine runTick (p := (q, slots src out labels actions tmp))
    (q := (next, slots (bit :: src) out labels actions tmp)) ?_ fuel
  calc
    tick (q, slots src out labels actions tmp) =
      some (next, Complexity.StackMachine.set
        (slots src out labels actions tmp) 0 (bit :: src)) :=
          pushTick op (slots src out labels actions tmp)
    _ = _ := congrArg (fun r : Registers 4 => some (next, r))
      (set0 src out labels actions tmp (bit :: src))

private theorem push3 (q : Fin 305) (bit : Bool) (next : Fin 305)
    (op : machine.code q = .push 3 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel = atBits next src out labels (bit :: actions) tmp (fuel - 1) := by
  refine runTick (p := (q, slots src out labels actions tmp))
    (q := (next, slots src out labels (bit :: actions) tmp)) ?_ fuel
  calc
    tick (q, slots src out labels actions tmp) =
      some (next, Complexity.StackMachine.set
        (slots src out labels actions tmp) 3 (bit :: actions)) :=
          pushTick op (slots src out labels actions tmp)
    _ = _ := congrArg (fun r : Registers 4 => some (next, r))
      (set3 src out labels actions tmp (bit :: actions))

private theorem push4 (q : Fin 305) (bit : Bool) (next : Fin 305)
    (op : machine.code q = .push 4 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel = atBits next src out labels actions (bit :: tmp) (fuel - 1) := by
  refine runTick (p := (q, slots src out labels actions tmp))
    (q := (next, slots src out labels actions (bit :: tmp))) ?_ fuel
  calc
    tick (q, slots src out labels actions tmp) =
      some (next, Complexity.StackMachine.set
        (slots src out labels actions tmp) 4 (bit :: tmp)) :=
          pushTick op (slots src out labels actions tmp)
    _ = _ := congrArg (fun r : Registers 4 => some (next, r))
      (set4 src out labels actions tmp (bit :: tmp))
private theorem clear3 (q next : Fin 305) (op : machine.code q = .pop 3 next q q)
    (src out actions : Word) (fuel : Nat) :
    atBits q src out [] actions [] fuel =
      atBits next src out [] [] [] (fuel - (actions.length + 1)) := by
  induction actions generalizing fuel with
  | nil => simp [pop3 q next q q op, branch]
  | cons bit xs ih =>
    rw [pop3 q next q q op]
    cases bit <;> simp only [branch, List.tail_cons, ih, Nat.sub_sub, List.length_cons] <;>
      congr 1 <;> omega

private theorem clear2 (q next : Fin 305) (op : machine.code q = .pop 2 next q q)
    (src labels actions : Word) (fuel : Nat) :
    atBits q src [] labels actions [] fuel =
      atBits next src [] [] actions [] (fuel - (labels.length + 1)) := by
  induction labels generalizing fuel with
  | nil => simp [pop2 q next q q op, branch]
  | cons bit xs ih =>
    rw [pop2 q next q q op]
    cases bit <;> simp only [branch, List.tail_cons, ih, Nat.sub_sub, List.length_cons] <;>
      congr 1 <;> omega

private theorem takeOne (word labels actions tmp : Word) (fuel : Nat) :
    atBits 77 [] word labels actions tmp fuel =
      atBits 80 [] [] labels actions (word.reverse ++ tmp) (fuel - (2 * word.length + 1)) := by
  induction word generalizing tmp fuel with
  | nil => simp [pop1 77 80 78 79 rfl, branch]
  | cons bit word ih =>
    rw [pop1 77 80 78 79 rfl]
    cases bit <;>
      simp only [branch, List.tail_cons, push4 78 false 77 rfl, push4 79 true 77 rfl, ih,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, Nat.sub_sub] <;>
      congr 1 <;> omega

private theorem takeFour (word src labels actions : Word) (fuel : Nat) :
    atBits 80 src [] labels actions word fuel =
      atBits 83 (word.reverse ++ src) [] labels actions [] (fuel - (2 * word.length + 1)) := by
  induction word generalizing src fuel with
  | nil => simp [pop4 80 83 81 82 rfl, branch]
  | cons bit word ih =>
    rw [pop4 80 83 81 82 rfl]
    cases bit <;>
      simp only [branch, List.tail_cons, push0 81 false 80 rfl, push0 82 true 80 rfl, ih,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, Nat.sub_sub] <;>
      congr 1 <;> omega

private theorem prepare (word labels actions : Word) (fuel : Nat) :
    atBits 77 [] word labels actions [] fuel =
      atBits 83 word [] labels actions [] (fuel - (4 * word.length + 2)) := by
  rw [takeOne, takeFour]
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, Nat.sub_sub]
  congr 1
  omega



private def normalTime (word head actions : Word) : Nat :=
  4 * word.length + 2 + 1 + (head.length + 1) + (actions.length + 1) + 1

/-- The normal branch reaches the halt at local label ten, whose shared
label is 87. Its redirect is separate from the failure exit at 128. -/
private theorem normal (word head actions : Word) (fuel : Nat) :
    atBits 77 [] word (false :: head) actions [] fuel =
      atBits 265 word [] [] [] [] (fuel - normalTime word head actions) := by
  rw [prepare, pop2 83 128 84 86 rfl]
  simp only [branch, List.tail_cons, clear2 84 85 rfl, clear3 85 87 rfl]
  have jump (n : Nat) : atBits 87 word [] [] [] [] n =
      atBits 265 word [] [] [] [] (n - 1) := by
    exact runTick (gotoTick (show machine.code 87 = .goto 265 from rfl) (slots word [] [] [] [])) n
  rw [jump]
  simp only [normalTime, Nat.sub_sub, Nat.add_assoc]

private theorem normalLabels (Γ : List Ty) (t : Term) (h : step? t = none) :
    (label t).red = false := by
  cases hb : (label t).red with
  | false => rfl
  | true =>
    obtain ⟨u, hu⟩ := (TypedSKPostfixLabels.traversal_run 0 (request Γ t).input).2.mp hb
    exact False.elim ((TypedSK.Normalization.step_none_iff t).mp h u hu)

private theorem normalRun (Γ : List Ty) (t : Term) (h : step? t = none) (fuel : Nat) :
    atState 77 (TypedSKLocate.start (request Γ t)).registers fuel =
      atState 265 (slots (reversed Γ t) [] [] [] [])
        (fuel - normalTime (reversed Γ t)
          (List.replicate (width (label t).head) true ++ [false]) (trail t)) := by
  have eq : reversed Γ t = ((request Γ t).input.context ++ (request Γ t).input.packets).reverse.flatten := by
    simp only [reversed, TypedSKFrame.stream, TypedSKFrame.blocks, List.map_append] <;> rfl
  rw [eq]
  change atBits 77 [] ((request Γ t).input.context ++ (request Γ t).input.packets).reverse.flatten
    (labelBits (label t)) (trail t) [] fuel = _
  rw [labelBits, normalLabels Γ t h]
  exact normal _ _ _ _

private theorem restore (Γ : List Ty) (t : Term) (q : Fin 305) (flag : Bool)
    (op : machine.code q = .push 3 flag 267) (fuel : Nat) :
    atState q (slots (reversed Γ t) [] [] [] []) fuel =
      atState (if flag then 0 else 303) (slots (encodeInput Γ t) [] [] [] [])
        (fuel - (1 + restoreTime Γ t + 1)) := by
  change atBits q (reversed Γ t) [] [] [] [] fuel = _
  rw [push3 q flag 267 op]
  change atState 267 (slots (reversed Γ t) [] [] [flag] []) (fuel - 1) = _
  rw [(turnFrame Γ t flag).2]
  change atBits 302 (encodeInput Γ t) [] [] [flag] [] (fuel - 1 - restoreTime Γ t) = _
  rw [pop3 302 304 303 0 rfl]
  cases flag <;> simp [branch, Nat.sub_sub, atBits, atState, Nat.add_assoc] <;> rfl

private def codeDecision (q : Fin 305) (op : Instruction 4 304) :
    Decidable (machine.code q = op) :=
  Complexity.StackMachine.instDecidableEqInstruction
    (show Instruction 4 304 from machine.code q) op

private theorem checkedCode (q : Fin 305) (op : Instruction 4 304)
    (check : @decide _ (codeDecision q op) = true) : machine.code q = op :=
  @of_decide_eq_true _ (codeDecision q op) check

private theorem normalReturnCode : machine.code 265 = .push 3 false 267 :=
  checkedCode 265 (.push 3 false 267) (by decide +kernel)

private theorem continuingReturnCode : machine.code 266 = .push 3 true 267 :=
  checkedCode 266 (.push 3 true 267) (by decide +kernel)

private theorem haltAt (q : Fin 305) (r : Registers 4) (n : Nat)
    (op : machine.code q = .halt true) : atState q r (n + 1) = some (true, r) := by
  simp only [atState, run, op] <;> rfl

private theorem finish (word : Word) (fuel : Nat) :
    atState 303 (slots word [] [] [] []) fuel =
      if 1 ≤ fuel then some (true, slots word [] [] [] []) else none := by
  cases fuel with
  | zero => rfl
  | succ n =>
    rw [ite_eq_left (by omega : 1 ≤ n + 1)]
    exact haltAt 303 (slots word [] [] [] []) n rfl

/-- The exact stack controller entry for the original context and term bytes. -/
def frame (Γ : List Ty) (t : Term) : Position :=
  (0, (initial machine (encodeInput Γ t)).registers)

private theorem entrySlots (word : Word) :
    (initial machine word).registers = slots word [] [] [] [] := by
  funext j
  apply slotCases j <;> rfl

/-- The continuing turn preserves every register in the next entry frame. -/
private theorem restorePath (Γ : List Ty) (t : Term) :
    follow (1 + restoreTime Γ t + 1) (266, slots (reversed Γ t) [] [] [] []) =
      some (frame Γ t) := by
  have pushStep : tick (266, slots (reversed Γ t) [] [] [] []) =
      some (267, slots (reversed Γ t) [] [] [true] []) := by
    exact (pushTick continuingReturnCode (slots (reversed Γ t) [] [] [] [])).trans
      (congrArg (fun r : Registers 4 => some (267, r))
        (set3 (reversed Γ t) [] [] [] [] [true]))
  have push : follow 1 (266, slots (reversed Γ t) [] [] [] []) =
      some (267, slots (reversed Γ t) [] [] [true] []) := by
    rw [follow, pushStep] <;> rfl
  have popStep : tick (302, slots (encodeInput Γ t) [] [] [true] []) =
      some (0, slots (encodeInput Γ t) [] [] [] []) := by
    exact (popTick (show machine.code 302 = .pop 3 304 303 0 from rfl) _).trans
      (congrArg (fun r : Registers 4 => some (0, r))
        (set3 (encodeInput Γ t) [] [] [true] [] []))
  have pop :
      follow 1 (302, slots (encodeInput Γ t) [] [] [true] []) = some (frame Γ t) := by
    rw [follow, popStep]
    change some (0, slots (encodeInput Γ t) [] [] [] []) =
      some (0, (initial machine (encodeInput Γ t)).registers)
    rw [entrySlots] <;> rfl
  have turned : follow (1 + restoreTime Γ t) (266, slots (reversed Γ t) [] [] [] []) =
      some (302, slots (encodeInput Γ t) [] [] [true] []) :=
    @appendPath (266, slots (reversed Γ t) [] [] [] [])
      (267, slots (reversed Γ t) [] [] [true] []) (302, slots (encodeInput Γ t) [] [] [true] [])
      1 (restoreTime Γ t) push (turnFrame Γ t true).1
  exact @appendPath (266, slots (reversed Γ t) [] [] [] [])
    (302, slots (encodeInput Γ t) [] [] [true] []) (frame Γ t)
    (1 + restoreTime Γ t) 1 turned pop

/-- Both branches have a positive duration. The continuing branch follows
the actual controller to the original-code entry for the successor. -/
def Round (Γ : List Ty) (t : Term) (trace : Nat → Observation) : Prop :=
  match step? t with
  | none => ∃ n, 0 < n ∧ ∀ fuel, trace fuel =
      if n ≤ fuel then some (true, slots (encodeInput Γ t) [] [] [] []) else none
  | some u => ∃ n, 0 < n ∧ follow n (frame Γ t) = some (frame Γ u) ∧ ∀ fuel, trace fuel =
      runInput machine (fuel - n) (encodeInput Γ u)

private theorem round (Γ : List Ty) (t : Term) :
    Round Γ t (fun fuel => runInput machine fuel (encodeInput Γ t)) := by
  unfold Round
  cases h : step? t with
  | none =>
    let head := List.replicate (width (label t).head) true ++ [false]
    refine ⟨scanTime Γ t + normalTime (reversed Γ t) head (trail t) +
      (1 + restoreTime Γ t + 1) + 1, by omega, ?_⟩
    intro fuel
    change atState 0 (initial machine (encodeInput Γ t)).registers fuel = _
    rw [(firstScan Γ t).2 fuel, normalRun Γ t h]
    have restored := restore Γ t 265 false normalReturnCode
      (fuel - scanTime Γ t -
        normalTime (reversed Γ t) (List.replicate (width (label t).head) true ++ [false]) (trail t))
    exact restored.trans (by
      change atState 303 (slots (encodeInput Γ t) [] [] [] []) _ = _
      rw [finish]
      simp only [head, Nat.sub_sub]
      split <;> split <;> first | rfl | omega)
  | some u =>
    obtain ⟨n, hn, b, r, output, chosen⟩ := (frame_run Γ t).2.1
    unfold TypedSKFrame.Decides at output
    rw [h] at output
    obtain ⟨hb, redex, _, he, hw⟩ := output
    subst b
    subst r
    have locate := locateRedex Γ t n (entry redex).registers chosen
    have seg := TypedSKSharedRoot.segment redex
    have reached := seg.2.1
    change follow (cost redex - 1) (129, (entry redex).registers) =
      some (266, slots (outputWord redex) [] [] [] []) at reached
    have located : follow (scanTime Γ t + n) (frame Γ t) =
        some (129, (entry redex).registers) :=
      @appendPath (frame Γ t) (77, (TypedSKLocate.start (request Γ t)).registers)
        (129, (entry redex).registers) (scanTime Γ t) n (firstScan Γ t).1 locate.1
    have path : follow (scanTime Γ t + n + (cost redex - 1)) (frame Γ t) =
        some (266, slots (outputWord redex) [] [] [] []) :=
      @appendPath (frame Γ t) (129, (entry redex).registers)
        (266, slots (outputWord redex) [] [] [] []) (scanTime Γ t + n) (cost redex - 1)
        located reached
    rw [hw] at path
    refine ⟨scanTime Γ t + n + (cost redex - 1) + (1 + restoreTime Γ u + 1), by omega,
      @appendPath (frame Γ t) (266, slots (reversed Γ u) [] [] [] []) (frame Γ u)
        (scanTime Γ t + n + (cost redex - 1)) (1 + restoreTime Γ u + 1)
        path (restorePath Γ u), ?_⟩
    intro fuel
    change atState 0 (initial machine (encodeInput Γ t)).registers fuel =
      atState 0 (initial machine (encodeInput Γ u)).registers _
    rw [(firstScan Γ t).2 fuel, locate.2]
    obtain ⟨p, actual, _, transit⟩ := seg.2.2 (cost redex - 1) (Nat.le_refl _)
    have eq : p = TypedSKSharedRoot.finishAt redex := Option.some.inj (actual.symm.trans seg.2.1)
    subst p
    have root : ∀ k, atState 129 (entry redex).registers k =
        atState 266 (slots (outputWord redex) [] [] [] []) (k - (cost redex - 1)) :=
      transit
    rw [root, hw]
    have restored := restore Γ u 266 true continuingReturnCode
      (fuel - scanTime Γ t - n - (cost redex - 1))
    exact restored.trans (by
      change atState 0 (slots (encodeInput Γ u) [] [] [] []) _ = _
      simp only [Nat.sub_sub]
      rw [entrySlots] <;> rfl)

private theorem finiteRun (Γ : List Ty) (n : Nat) (t u : Term)
    (steps : advance n t = some u) (normalForm : step? u = none) :
    ∃ time, 0 < time ∧ ∀ fuel, runInput machine fuel (encodeInput Γ t) =
      if time ≤ fuel then some (true, slots (encodeInput Γ u) [] [] [] []) else none := by
  induction n generalizing t with
  | zero =>
    have eq : t = u := Option.some.inj steps
    subst t
    have done := round Γ u
    unfold Round at done
    rw [normalForm] at done
    exact done
  | succ n ih =>
    rw [advance] at steps
    have pass := round Γ t
    unfold Round at pass
    cases h : step? t with
    | none => rw [h] at steps; cases steps
    | some v =>
      rw [h] at steps pass
      obtain ⟨time, pos, _, start⟩ := pass
      obtain ⟨rest, positive, stop⟩ := ih v steps
      refine ⟨time + rest, by omega, ?_⟩
      intro fuel
      calc
        runInput machine fuel (encodeInput Γ t) =
            runInput machine (fuel - time) (encodeInput Γ v) := start fuel
        _ = _ := (stop (fuel - time)).trans (by
          split <;> split <;> first | rfl | omega)

def Correct (Γ : List Ty) (t : Term) (trace : Nat → Observation) : Prop :=
  Round Γ t trace ∧ ∀ a, HasType Γ t a →
    ∃ n u, advance n t = some u ∧ step? u = none ∧ HasType Γ u a ∧
      ∃ time, 0 < time ∧ ∀ fuel, trace fuel =
        if time ≤ fuel then some (true, slots (encodeInput Γ u) [] [] [] []) else none

/-- Feed the original context and term bytes to the single machine. -/
def runFrame (Γ : List Ty) (t : Term) (fuel : Nat) : Observation :=
  runInput machine fuel (encodeInput Γ t)

/-- Every source step returns to the same machine entry with the exact
successor code. Every typable input reaches a normal form at a finite,
positive threshold and returns its complete original-format encoding. -/
theorem pass_run (Γ : List Ty) (t : Term) :
    Correct Γ t (runFrame Γ t) := by
  refine ⟨round Γ t, ?_⟩
  intro a typed
  obtain ⟨n, u, steps, normalForm, finalType⟩ := terminates Γ t a typed
  exact ⟨n, u, steps, normalForm, finalType, finiteRun Γ n t u steps normalForm⟩

end D5.S0.Rewriting.TypedSKSharedPass
