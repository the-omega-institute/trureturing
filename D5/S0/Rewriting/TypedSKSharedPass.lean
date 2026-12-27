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
  write : ∀ r i v, set (embed r) (index i) v = embed (set r i v)
  code : ∀ q, mapped loc index dst (m.code q) (machine.code (loc q))

private theorem relay {m : Machine} (bridge : Bridge m) (c : Config m)
    (n : Nat) (out : Registers m.stacks)
    (done : run m n c = some (true, out))
    (short : ∀ k, k < n → run m k c = none) (fuel : Nat) :
    atState (bridge.loc c.state) (bridge.embed c.registers) fuel =
      atState bridge.dst (bridge.embed out) (fuel - n) := by
  induction n generalizing c fuel with
  | zero => cases done
  | succ n ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have op := bridge.code c.state
      have advanceStep (next : Config m) (step : ∀ k, run m (k + 1) c = run m k next) :
          atState (bridge.loc next.state) (bridge.embed next.registers) fuel =
            atState bridge.dst (bridge.embed out) (fuel - n) := by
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
        simp only [atState, run, op, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      | goto q =>
        simp only [hc, mapped] at op
        simp only [atState, run, op, Nat.succ_sub_succ_eq_sub]
        exact advanceStep ⟨q, c.registers⟩ (by intro k; simp only [run, hc])
      | push j b q =>
        simp only [hc, mapped] at op
        simp only [atState, run, op, bridge.read, bridge.write, Nat.succ_sub_succ_eq_sub]
        exact advanceStep ⟨q, set c.registers j (b :: c.registers j)⟩
          (by intro k; simp only [run, hc])
      | pop j e z o =>
        simp only [hc, mapped] at op
        simp only [atState, run, op, bridge.read, bridge.write, Nat.succ_sub_succ_eq_sub,
          ← Complexity.StackProgram.branch_map]
        exact advanceStep ⟨branch (c.registers j) e z o, set c.registers j (c.registers j).tail⟩
          (by intro k; simp only [run, hc])
      | peek j e z o =>
        simp only [hc, mapped] at op
        simp only [atState, run, op, bridge.read, Nat.succ_sub_succ_eq_sub,
          ← Complexity.StackProgram.branch_map]
        exact advanceStep ⟨branch (c.registers j) e z o, c.registers⟩
          (by intro k; simp only [run, hc])

private theorem port {m : Machine} (bridge : Bridge m) (c : Config m)
    (n : Nat) (out : Registers m.stacks)
    (h : ∀ fuel, run m fuel c = if n ≤ fuel then some (true, out) else none)
    (fuel : Nat) :
    atState (bridge.loc c.state) (bridge.embed c.registers) fuel =
      atState bridge.dst (bridge.embed out) (fuel - n) :=
  relay bridge c n out (by rw [h, if_pos (Nat.le_refl _)])
    (by intro k hk; rw [h, if_neg (by omega)]) fuel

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
    simp only [machine, position, Nat.zero_add, Nat.mod_eq_of_lt bound, dite_eq_left small, Fin.eta]
    cases h : traversal.code q with
    | halt b => cases b <;> simp only [mapped, h] <;> first | trivial | rfl
    | _ => simp only [mapped, h] <;> rfl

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
    | halt b => cases b <;> simp only [mapped, h] <;> first | trivial | rfl
    | _ => simp only [mapped, h] <;> rfl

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
    · change set (extend flag r) 0 v i = extend flag (set r 0 v) i
      by_cases e : i = 0 <;> simp [extend, slots, set, e]
    · change set (extend flag r) 1 v i = extend flag (set r 1 v) i
      by_cases e : i = 1 <;> simp [extend, slots, set, e]
    · change set (extend flag r) 2 v i = extend flag (set r 2 v) i
      by_cases e : i = 2 <;> simp [extend, slots, set, e]
  code := by
    intro q
    have small : q.val < 35 := q.isLt
    have bound : 267 + q.val < 305 := by omega
    have h₁ : ¬ 267 + q.val < 77 := by omega
    have h₂ : ¬ 267 + q.val < 129 := by omega
    have h₃ : ¬ 267 + q.val < 267 := by omega
    have h₄ : 267 + q.val < 302 := by omega
    simp only [machine, position, Nat.mod_eq_of_lt bound, dite_eq_right h₁, dite_eq_right h₂,
      if_neg h₃, dite_eq_left h₄, Nat.add_sub_cancel_left, Fin.eta]
    cases h : turn.code q with
    | halt b => cases b <;> simp only [mapped, h] <;> first | trivial | rfl
    | _ => simp only [mapped, h] <;> rfl

private theorem firstRun (Γ : List Ty) (t : Term) (fuel : Nat) :
    runInput machine fuel (encodeInput Γ t) =
      atState 77 (TypedSKLocate.start (request Γ t)).registers (fuel - scanTime Γ t) := by
  have h := (frame_run Γ t).1
  exact port scanBridge (initial traversal (encodeInput Γ t)) (scanTime Γ t)
    (TypedSKLocate.start (request Γ t)).registers h fuel

private theorem secondRun (Γ : List Ty) (t : Term) (n : Nat) (r : Registers 4)
    (h : ∀ fuel, (observe Γ t).position fuel = if n ≤ fuel then some (true, r) else none)
    (fuel : Nat) :
    atState 77 (TypedSKLocate.start (request Γ t)).registers fuel =
      atState 129 r (fuel - n) :=
  port second (TypedSKLocate.start (request Γ t)) n r h fuel

private theorem thirdRun (Γ : List Ty) (t : Term) (flag : Bool) (fuel : Nat) :
    atState 267 (slots (reversed Γ t) [] [] [flag] []) fuel =
      atState 302 (slots (encodeInput Γ t) [] [] [flag] []) (fuel - restoreTime Γ t) := by
  have h := (frame_run Γ t).2.2
  exact port (third flag) (initial turn (reversed Γ t)) (restoreTime Γ t)
    (TypedSKTokenTurn.slots (encodeInput Γ t) [] []) h fuel


private def atBits (q : Fin 305) (src out labels actions tmp : Word) (fuel : Nat) :=
  run machine fuel ⟨q, slots src out labels actions tmp⟩

private theorem get0 (src out labels actions tmp : Word) : slots src out labels actions tmp 0 = src := rfl

private theorem set0 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 0 w = slots w out labels actions tmp := by
  funext j
  by_cases h : j = 0 <;> simp [slots, set, h]

private theorem get1 (src out labels actions tmp : Word) : slots src out labels actions tmp 1 = out := rfl

private theorem set1 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 1 w = slots src w labels actions tmp := by
  funext j
  by_cases h : j = 1 <;> simp [slots, set, h]

private theorem get2 (src out labels actions tmp : Word) : slots src out labels actions tmp 2 = labels := rfl

private theorem set2 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 2 w = slots src out w actions tmp := by
  funext j
  by_cases h : j = 2 <;> simp [slots, set, h]

private theorem get3 (src out labels actions tmp : Word) : slots src out labels actions tmp 3 = actions := rfl

private theorem set3 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 3 w = slots src out labels w tmp := by
  funext j
  by_cases h : j = 3 <;> simp [slots, set, h]

private theorem get4 (src out labels actions tmp : Word) : slots src out labels actions tmp 4 = tmp := rfl

private theorem set4 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 4 w = slots src out labels actions w := by
  funext j
  by_cases h : j = 4 <;> simp [slots, set, h]

private theorem pop1 (q e z o : Fin 305) (op : machine.code q = .pop 1 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel =
      atBits (branch out e z o) src (out.tail) labels actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atBits, run, op, get1, set1, Nat.succ_sub_one] <;> rfl


private theorem pop2 (q e z o : Fin 305) (op : machine.code q = .pop 2 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel =
      atBits (branch labels e z o) src out (labels.tail) actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atBits, run, op, get2, set2, Nat.succ_sub_one] <;> rfl

private theorem pop3 (q e z o : Fin 305) (op : machine.code q = .pop 3 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel =
      atBits (branch actions e z o) src out labels (actions.tail) tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atBits, run, op, get3, set3, Nat.succ_sub_one] <;> rfl

private theorem pop4 (q e z o : Fin 305) (op : machine.code q = .pop 4 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel =
      atBits (branch tmp e z o) src out labels actions (tmp.tail) (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atBits, run, op, get4, set4, Nat.succ_sub_one] <;> rfl

private theorem push0 (q : Fin 305) (bit : Bool) (next : Fin 305)
    (op : machine.code q = .push 0 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel = atBits next (bit :: src) out labels actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atBits, run, op, get0, set0, Nat.succ_sub_one] <;> rfl

private theorem push3 (q : Fin 305) (bit : Bool) (next : Fin 305)
    (op : machine.code q = .push 3 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel = atBits next src out labels (bit :: actions) tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atBits, run, op, get3, set3, Nat.succ_sub_one] <;> rfl

private theorem push4 (q : Fin 305) (bit : Bool) (next : Fin 305)
    (op : machine.code q = .push 4 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atBits q src out labels actions tmp fuel = atBits next src out labels actions (bit :: tmp) (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atBits, run, op, get4, set4, Nat.succ_sub_one] <;> rfl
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
    cases n with
    | zero => rfl
    | succ n =>
      simp only [atBits, run, show machine.code 87 = .goto 265 from rfl, Nat.succ_sub_one] <;> rfl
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
  rw [thirdRun]
  change atBits 302 (encodeInput Γ t) [] [] [flag] [] (fuel - 1 - restoreTime Γ t) = _
  rw [pop3 302 304 303 0 rfl]
  cases flag <;> simp [branch, Nat.sub_sub, atBits, atState, Nat.add_assoc]

private theorem finish (word : Word) (fuel : Nat) :
    atState 303 (slots word [] [] [] []) fuel =
      if 1 ≤ fuel then some (true, slots word [] [] [] []) else none := by
  cases fuel with
  | zero => rfl
  | succ n => simp [atState, run, show machine.code 303 = .halt true from rfl]

private theorem initialState (word : Word) (fuel : Nat) :
    atState 0 (slots word [] [] [] []) fuel = runInput machine fuel word := by
  have eq : (initial machine word).registers = slots word [] [] [] [] := by
    funext j
    by_cases h : j = 0 <;> simp [initial, slots, h]
  change _ = run machine fuel ⟨0, (initial machine word).registers⟩
  rw [eq] <;> rfl

/-- Both branches have a positive duration. The continuing branch changes
the actual input registers before the next scan. -/
def Round (Γ : List Ty) (t : Term) (trace : Nat → Observation) : Prop :=
  match step? t with
  | none => ∃ n, 0 < n ∧ ∀ fuel, trace fuel =
      if n ≤ fuel then some (true, slots (encodeInput Γ t) [] [] [] []) else none
  | some u => ∃ n, 0 < n ∧ ∀ fuel, trace fuel =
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
    rw [firstRun, normalRun Γ t h, restore Γ t 265 false rfl, finish]
    simp only [head, Nat.sub_sub]
    split <;> split <;> first | rfl | omega
  | some u =>
    obtain ⟨n, hn, b, r, output, chosen⟩ := (frame_run Γ t).2.1
    unfold TypedSKFrame.Decides at output
    rw [h] at output
    obtain ⟨hb, redex, _, he, hw⟩ := output
    subst b
    subst r
    have seg := TypedSKSharedRoot.segment redex
    have path := seg.2.2 (cost redex - 1) (Nat.le_refl _)
    obtain ⟨p, reached, _, transit⟩ := path
    have eq : p = TypedSKSharedRoot.finishAt redex := Option.some.inj (reached.symm.trans seg.2.1)
    subst p
    refine ⟨scanTime Γ t + n + (cost redex - 1) + (1 + restoreTime Γ u + 1), by omega, ?_⟩
    intro fuel
    rw [firstRun, secondRun Γ t n (entry redex).registers chosen]
    have root : ∀ k, atState 129 (entry redex).registers k =
        atState 266 (slots (outputWord redex) [] [] [] []) (k - (cost redex - 1)) :=
      transit
    rw [root, hw, restore Γ u 266 true rfl, initialState]
    simp only [Nat.sub_sub]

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
      obtain ⟨time, pos, start⟩ := pass
      obtain ⟨rest, positive, stop⟩ := ih v steps
      refine ⟨time + rest, by omega, ?_⟩
      intro fuel
      rw [start, stop]
      split <;> split <;> first | rfl | omega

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
