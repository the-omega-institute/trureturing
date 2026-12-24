/- GID: D5/S0/Automata/TerminalTree
   generality: G
   mirror-B: D5/B/S0/Automata/TerminalTree
   mirror-E: none(waiver:terminal-mode-language-separation)
   anchors: []
   utility: none
   digest: Two exhaustive components compare branch lengths beyond finite tree recognition. -/

import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation

/-! Terminal blocks in Ramanujan, arXiv:2612.32231v1, Definition 3.1 and Problem 6.1.
The fixed ranked alphabet has one symbol at each of arities zero, one and two. -/

set_option autoImplicit false

namespace D5.S0.Automata.TerminalTree

open Relation

/-- Partially evaluated trees, with states allowed only at leaves. -/
inductive Tree (Q : Type) where
  | state (q : Q)
  | a
  | u (x : Tree Q)
  | g (x y : Tree Q)

open Tree

abbrev Input := Tree Empty

variable {Q C : Type}

def start : Input → Tree Q
  | state q => nomatch q
  | a => a
  | u x => u (start x)
  | g x y => g (start x) (start y)

structure Rules (Q : Type) where
  leaf : Q → Prop
  unary : Q → Q → Prop
  binary : Q → Q → Q → Prop

/-- A single rewrite consumes exactly one input symbol. -/
inductive Step (R : Rules Q) : Tree Q → Tree Q → Prop
  | leaf {q} : R.leaf q → Step R a (state q)
  | unary {p q} : R.unary p q → Step R (u (state p)) (state q)
  | binary {p q r} : R.binary p q r → Step R (g (state p) (state q)) (state r)
  | under {x y} : Step R x y → Step R (u x) (u y)
  | left {x y z} : Step R x y → Step R (g x z) (g y z)
  | right {x y z} : Step R x y → Step R (g z x) (g z y)

/-- Check all applicable rules, independently of their output states. -/
def Stuck (R : Rules Q) (t : Tree Q) : Prop := ∀ v, ¬ Step R t v

def Block (D : C → Rules Q) (t v : Tree Q) : Prop :=
  ∃ c, TransGen (Step (D c)) t v ∧ Stuck (D c) v

def Terminal (D : C → Rules Q) (final : Set Q) (x : Input) : Prop :=
  ∃ q ∈ final, ReflTransGen (Block D) (start x) (state q)

/-- Ordinary nondeterministic bottom-up recognition. -/
def Eval (R : Rules Q) : Tree Q → Q → Prop
  | state p, q => p = q
  | a, q => R.leaf q
  | u x, q => ∃ p, Eval R x p ∧ R.unary p q
  | g x y, q => ∃ p r, Eval R x p ∧ Eval R y r ∧ R.binary p r q

def Recognizable (L : Input → Prop) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (R : Rules Q) (final : Set Q),
    ∀ x, L x ↔ ∃ q ∈ final, Eval R (start x) q

def WithComponents (C : Type) (L : Input → Prop) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (D : C → Rules Q) (final : Set Q),
    ∀ x, L x ↔ Terminal D final x

private theorem step_eval {R : Rules Q} {x y : Tree Q} (h : Step R x y) :
    ∀ q, Eval R y q → Eval R x q := by
  induction h with
  | leaf hr => intro q e; rw [Eval] at e; subst q; exact hr
  | unary hr => intro q e; rw [Eval] at e; subst q; exact ⟨_, rfl, hr⟩
  | binary hr => intro q e; rw [Eval] at e; subst q; exact ⟨_, _, rfl, rfl, hr⟩
  | under _ ih =>
    intro q e
    obtain ⟨p, hp, hr⟩ := e
    exact ⟨p, ih p hp, hr⟩
  | left _ ih =>
    intro q e
    obtain ⟨p, r, hp, hr, hpr⟩ := e
    exact ⟨p, r, ih p hp, hr, hpr⟩
  | right _ ih =>
    intro q e
    obtain ⟨p, r, hp, hr, hpr⟩ := e
    exact ⟨p, r, hp, ih r hr, hpr⟩

private theorem eval_steps (R : Rules Q) (x : Tree Q) (q : Q) (h : Eval R x q) :
    ReflTransGen (Step R) x (state q) := by
  induction x generalizing q with
  | state p => rw [Eval] at h; subst q; exact .refl
  | a => exact .single (.leaf h)
  | u x ih =>
    obtain ⟨p, hp, hr⟩ := h
    exact (ReflTransGen.lift u (fun _ _ => Step.under) _ _ (ih p hp)).tail (.unary hr)
  | g x y ix iy =>
    obtain ⟨p, r, hp, hr, hpr⟩ := h
    have left : ReflTransGen (Step R) (g x y) (g (state p) y) :=
      ReflTransGen.lift (fun t => g t y) (fun _ _ => Step.left) _ _ (ix p hp)
    have right : ReflTransGen (Step R) (g (state p) y) (g (state p) (state r)) :=
      ReflTransGen.lift (g (state p)) (fun _ _ => Step.right) _ _ (iy r hr)
    exact (left.trans right).tail (.binary hpr)

private theorem state_stuck (R : Rules Q) (q : Q) : Stuck R (state q) := by
  intro v h
  cases h

private theorem one_run (R : Rules Q) (final : Set Q) (x : Input) :
    Terminal (fun _ : Unit => R) final x ↔ ∃ q ∈ final, Eval R (start x) q := by
  refine exists_congr fun q => and_congr_right fun _ => ?_
  constructor
  · intro h
    have hs : ReflTransGen (Step R) (start x) (state q) :=
      ReflTransGen.lift' id (fun _ _ ⟨_, h', _⟩ => h'.to_reflTransGen) _ _ h
    have aux : ∀ t : Tree Q, ReflTransGen (Step R) (start x) t → Eval R t q →
        Eval R (start x) q := by
      intro t ht
      induction ht with
      | refl => exact id
      | tail _ he ih => exact fun e => ih (step_eval he q e)
    exact aux _ hs rfl
  · intro e
    rcases reflTransGen_iff_eq_or_transGen.mp (eval_steps R _ _ e) with h | h
    · rw [h]
    · exact .single ⟨(), h, state_stuck R q⟩

/-- On this alphabet a single exhaustive component gives exactly the recognizable languages. -/
theorem one_iff_recognizable (L : Input → Prop) :
    WithComponents Unit L ↔ Recognizable L := by
  constructor
  · rintro ⟨Q, hQ, D, F, h⟩
    refine ⟨Q, hQ, D (), F, fun x => (h x).trans ?_⟩
    have hd : D = fun _ => D () := by funext c; cases c; rfl
    rw [hd]
    exact one_run (D ()) F x
  · rintro ⟨Q, hQ, R, F, h⟩
    exact ⟨Q, hQ, fun _ => R, F, fun x => (h x).trans (one_run R F x).symm⟩

/-- True names component A and false names component B.
At the binary root both components are enabled and only A accepts. -/
def compareRules (c : Bool) : Rules Bool where
  leaf q := c = true ∧ q = false
  unary p q := p = c ∧ q = !c
  binary p q r := p = false ∧ q = true ∧ r = c

private def push (c : Bool) (x : Tree Bool) : Tree Bool :=
  match x with
  | state p => if p = c then state (!c) else u x
  | _ => u x

private def join (c : Bool) (x y : Tree Bool) : Tree Bool :=
  match x, y with
  | state false, state true => state c
  | _, _ => g x y

private def sweep (c : Bool) : Tree Bool → Tree Bool
  | state p => state p
  | a => if c then state false else a
  | u x => push c (sweep c x)
  | g x y => join c (sweep c x) (sweep c y)

private theorem invariant {c : Bool} {x y : Tree Bool} (h : Step (compareRules c) x y) :
    sweep c x = sweep c y := by
  induction h with
  | leaf h => obtain ⟨rfl, rfl⟩ := h; rfl
  | unary h => obtain ⟨rfl, rfl⟩ := h; simp [sweep, push]
  | binary h => obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | under _ ih => rw [sweep, sweep, ih]
  | left _ ih => rw [sweep, sweep, ih]
  | right _ ih => rw [sweep, sweep, ih]

private theorem swept (c : Bool) (x : Tree Bool) :
    ReflTransGen (Step (compareRules c)) x (sweep c x) := by
  induction x with
  | state => exact .refl
  | a =>
    cases c
    · exact .refl
    · exact .single (.leaf ⟨rfl, rfl⟩)
  | u x ih =>
    rw [sweep]
    have h : ReflTransGen (Step (compareRules c)) (u x) (u (sweep c x)) :=
      ReflTransGen.lift u (fun _ _ => Step.under) _ _ ih
    refine h.trans ?_
    generalize sweep c x = t
    cases t with
    | state p =>
      by_cases e : p = c
      · subst p; simp only [push]; exact .single (.unary ⟨rfl, rfl⟩)
      · simp only [push, e, ↓reduceIte]; exact .refl
    | _ => exact .refl
  | g x y ix iy =>
    rw [sweep]
    have hl : ReflTransGen (Step (compareRules c)) (g x y) (g (sweep c x) y) :=
      ReflTransGen.lift (fun t => g t y) (fun _ _ => Step.left) _ _ ix
    have hr : ReflTransGen (Step (compareRules c)) (g (sweep c x) y) (g (sweep c x) (sweep c y)) :=
      ReflTransGen.lift (g (sweep c x)) (fun _ _ => Step.right) _ _ iy
    refine (hl.trans hr).trans ?_
    generalize sweep c x = t
    generalize sweep c y = v
    unfold join
    split
    · exact .single (.binary ⟨rfl, rfl, rfl⟩)
    · exact .refl

private theorem exhausted (c : Bool) (t : Tree Bool) : Stuck (compareRules c) (sweep c t) := by
  induction t with
  | state p => exact state_stuck _ _
  | a =>
    cases c
    · intro v h
      change Step (compareRules false) a v at h
      cases h with
      | leaf he => exact Bool.false_ne_true he.1
    · exact state_stuck _ _
  | u x ih =>
    rw [sweep]
    generalize sweep c x = y at ih ⊢
    intro v h
    unfold push at h
    split at h
    · split at h
      · cases h
      · rename_i hn
        cases h with
        | unary he => exact hn he.1
        | under he => exact ih _ he
    · cases h with
      | unary _ => grind
      | under he => exact ih _ he
  | g x y ix iy =>
    rw [sweep]
    generalize sweep c x = l at ix ⊢
    generalize sweep c y = r at iy ⊢
    intro v h
    unfold join at h
    split at h
    · cases h
    · rename_i hne
      cases h with
      | binary he =>
        obtain ⟨rfl, rfl, _⟩ := he
        exact hne rfl rfl
      | left he => exact ix _ he
      | right he => exact iy _ he

private def Wins (x : Tree Bool) : Prop :=
  ReflTransGen (Block compareRules) x (state true)

private theorem block_unique {c : Bool} {x y : Tree Bool}
    (h : TransGen (Step (compareRules c)) x y) (e : Stuck (compareRules c) y) :
    sweep c x = y := by
  have he : sweep c x = sweep c y := by
    clear e
    induction h with
    | single h => exact invariant h
    | tail _ h ih => exact ih.trans (invariant h)
  exact he.trans ((reflTransGen_iff_eq e).mp (swept c y))

/-- When the other component is already exhausted, the next sweep preserves acceptance. -/
private theorem advance (c : Bool) (x : Tree Bool) (h : sweep (!c) x = x) :
    Wins x ↔ Wins (sweep c x) := by
  constructor
  · intro hw
    rcases ReflTransGen.cases_head hw with e | ⟨z, ⟨d, hd, hz⟩, rest⟩
    · subst x; exact .refl
    have e := block_unique hd hz
    by_cases eq : d = c
    · subst d; rw [e]; exact rest
    · have ed : d = !c := by cases d <;> cases c <;> simp_all
      rw [ed, h] at e
      subst z
      have hx : Stuck (compareRules (!c)) x := h ▸ exhausted (!c) x
      obtain ⟨v, hv, _⟩ := TransGen.head'_iff.mp hd
      exact False.elim (hx v (ed ▸ hv))
  · intro hw
    rcases reflTransGen_iff_eq_or_transGen.mp (swept c x) with e | e
    · rwa [e] at hw
    · exact ReflTransGen.head ⟨c, e, exhausted c x⟩ hw

private theorem wins_state (b : Bool) : Wins (state b) ↔ b = true := by
  have h : ∀ y, ¬ Block compareRules (state b) y := by
    rintro y ⟨c, hs, _⟩
    obtain ⟨v, hv, _⟩ := TransGen.head'_iff.mp hs
    exact state_stuck _ _ v hv
  rw [Wins, reflTransGen_iff_eq h, Tree.state.injEq, eq_comm]

def tower (x : Tree Q) : Nat → Tree Q
  | 0 => x
  | n + 1 => u (tower x n)

private def finish (c : Bool) : Nat → Bool
  | 0 => c
  | n + 1 => finish (!c) n

private theorem sweep_idle (c : Bool) (n : Nat) :
    sweep (!c) (tower (state c) n) = tower (state c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tower, sweep, ih]
    cases n with
    | zero => cases c <;> rfl
    | succ => rfl

private theorem sweep_turn (c : Bool) (n : Nat) :
    sweep c (tower (state c) (n+1)) = tower (state (!c)) n := by
  induction n with
  | zero => simp [tower, sweep, push]
  | succ n ih =>
    rw [tower, sweep, ih]
    cases n with
    | zero => cases c <;> rfl
    | succ => rfl

private def branch (endBit c : Bool) : Nat → Tree Bool
  | 0 => state endBit
  | n + 1 => tower (state c) (n+1)

private theorem branch_idle (b c : Bool) (n : Nat) :
    sweep (!c) (branch b c n) = branch b c n := by
  cases n with
  | zero => rfl
  | succ => exact sweep_idle _ _

private theorem branch_turn (b c : Bool) (n : Nat) (h : n = 0 ∨ finish c n = b) :
    sweep c (branch b c n) = branch b (!c) (n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [branch, sweep_turn]
    cases n with
    | zero =>
      have h' : (!c) = b := h.resolve_left (by decide)
      subst b
      rfl
    | succ => rfl

private theorem race (c : Bool) (i j : Nat) (hi : i = 0 ∨ finish c i = false)
    (hj : j = 0 ∨ finish c j = true) (hne : i ≠ j) :
    Wins (g (branch false c i) (branch true c j)) ↔ j < i := by
  have idle : sweep (!c) (g (branch false c i) (branch true c j)) =
      g (branch false c i) (branch true c j) := by
    rw [sweep, branch_idle, branch_idle]
    cases i <;> cases j <;> first | rfl | contradiction
  rw [advance c _ idle, sweep, branch_turn false c i hi, branch_turn true c j hj]
  by_cases e : i - 1 = j - 1
  · rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hc : (!c) = false := hi.resolve_left (by decide)
      cases c <;> simp_all [branch, join, wins_state]
    · have hc : (!c) = true := hj.resolve_left (by decide)
      cases c <;> simp_all [branch, join, wins_state]
  · have h₁ : i-1 = 0 ∨ finish (!c) (i-1) = false := by
      cases i with
      | zero => exact .inl rfl
      | succ => exact .inr (hi.resolve_left (by omega))
    have h₂ : j-1 = 0 ∨ finish (!c) (j-1) = true := by
      cases j with
      | zero => exact .inl rfl
      | succ => exact .inr (hj.resolve_left (by omega))
    have hjoin : join c (branch false (!c) (i-1)) (branch true (!c) (j-1)) =
        g (branch false (!c) (i-1)) (branch true (!c) (j-1)) := by
      generalize i-1 = r at e ⊢
      generalize j-1 = s at e ⊢
      cases r <;> cases s <;> first | rfl | contradiction
    rw [hjoin, race (!c) (i-1) (j-1) h₁ h₂ e]
    omega
termination_by i + j
decreasing_by omega


private theorem idle_leaves (n : Nat) :
    sweep false (tower a n) = tower a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tower, sweep, ih]
    cases n <;> rfl

private theorem take_leaves (n : Nat) :
    sweep true (tower a n) = tower (state false) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tower, sweep, ih]
    cases n <;> rfl

private theorem start_tower (n : Nat) :
    (start (tower a n) : Tree Bool) = tower a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower, start, ih]; rfl

private theorem two_turns (c : Bool) (i : Nat) : finish c (2*i) = c := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.mul_succ, finish, finish, Bool.not_not, ih]

def sample (r s : Nat) : Input := g (tower a (2*r)) (tower a (2*s+1))

def language : Input → Prop := Terminal compareRules {true}

/-- The left and right branches have 2r+1 and 2s+2 nodes, including their leaves. -/
theorem accepts_comparison (r s : Nat) : language (sample r s) ↔ s < r := by
  have first : sweep (!true) (g (tower a (2*r)) (tower a (2*s+1))) =
      g (tower a (2*r)) (tower a (2*s+1)) := by
    rw [Bool.not_true, sweep, idle_leaves, idle_leaves]
    cases 2*r <;> rfl
  have e : language (sample r s) ↔ Wins (g (tower a (2*r)) (tower a (2*s+1))) := by
    simp only [language, Terminal, sample, start, start_tower, Set.mem_singleton_iff, Wins]
    exact ⟨fun ⟨_, h, p⟩ => h ▸ p, fun p => ⟨true, rfl, p⟩⟩
  have hj : finish false (2*s+1) = true := by
    rw [finish, two_turns]
    rfl
  have key := race false (2*r) (2*s+1) (.inr (two_turns _ _)) (.inr hj) (by omega)
  rw [e, advance true _ first, sweep, take_leaves, take_leaves]
  have he : join true (tower (state false) (2*r)) (tower (state false) (2*s+1)) =
      g (branch false false (2*r)) (branch true false (2*s+1)) := by
    cases 2*r <;> rfl
  rw [he, key]
  omega

/-- No finite nondeterministic bottom-up automaton can realize these comparisons. -/
theorem not_recognizable_of_comparison (L : Input → Prop)
    (compare : ∀ r s, L (sample r s) ↔ s < r) : ¬ Recognizable L := by
  rintro ⟨Q, hQ, R, F, he⟩
  let states : Nat → Set Q := fun i => {p | Eval R (start (tower a (2*i))) p}
  apply not_injective_infinite_finite states
  intro i j eq
  have test (s : Nat) : s < i ↔ s < j := by
    rw [← compare, ← compare, he, he]
    have ep (p : Q) := Set.ext_iff.mp eq p
    simp only [states, Set.mem_setOf_eq] at ep
    simp only [sample, start, Eval, ep]
  have ei := test i
  have ej := test j
  omega

/-- Duplicating the transition set preserves any one-component language.
The length comparison separates two components from all one-component machines. -/
theorem result : {L | WithComponents Unit L} ⊂ {L | WithComponents Bool L} := by
  constructor
  · rintro L ⟨Q, hQ, D, F, e⟩
    refine ⟨Q, hQ, fun _ => D (), F, fun x => (e x).trans ?_⟩
    have hb : Block D = Block (fun _ : Bool => D ()) := by
      funext t v
      apply propext
      exact ⟨fun ⟨_, h, hs⟩ => ⟨true, h, hs⟩, fun ⟨_, h, hs⟩ => ⟨(), h, hs⟩⟩
    unfold Terminal
    rw [hb]
  · intro sub
    have ht : WithComponents Bool language := ⟨Bool, inferInstance, compareRules, {true}, fun _ => Iff.rfl⟩
    exact not_recognizable_of_comparison language accepts_comparison
      ((one_iff_recognizable language).mp (sub ht))

end D5.S0.Automata.TerminalTree
