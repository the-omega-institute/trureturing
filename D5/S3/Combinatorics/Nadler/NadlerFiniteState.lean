/- GID: D5/S3/Combinatorics/Nadler/NadlerFiniteState
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Nadler/NadlerFiniteState
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: An effective DFA and exact length counts for finite pattern avoidance. -/

import D5.S3.Combinatorics.Nadler.NadlerSuccessorCode
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite-word monitors and Boolean-track quantification. -/

namespace WordTracks

structure Machine (α : Type) where
  State : Type
  states : Fintype State
  stateEq : DecidableEq State
  start : State
  step : State → α → State
  accept : State → Bool

attribute [instance] Machine.states Machine.stateEq

def Machine.dfa (M : Machine α) : DFA α M.State :=
  ⟨M.step, M.start, {q | M.accept q = true}⟩

def Machine.run (M : Machine α) (w : List α) : Bool :=
  M.accept (w.foldl M.step M.start)

def Predicate (α : Type) := (n : ℕ) → (Fin n → α) → Prop

structure Formula (α : Type) (P : Predicate α) where
  machine : Machine α
  correct : ∀ n w, machine.run (List.ofFn w) = true ↔ P n w

def Formula.congr (F : Formula α P) (h : ∀ n w, P n w ↔ Q n w) :
    Formula α Q := ⟨F.machine, fun n w => (F.correct n w).trans (h n w)⟩

def constant (b : Bool) : Formula α (fun _ _ => b = true) :=
  ⟨⟨Unit, inferInstance, inferInstance, (), fun _ _ => (), fun _ => b⟩, by
    intro n w
    rfl⟩

def Formula.neg (F : Formula α P) : Formula α (fun n w => ¬ P n w) :=
  ⟨{ F.machine with accept := fun q => !F.machine.accept q }, by
    intro n w
    simpa [Machine.run] using not_congr (F.correct n w)⟩

private theorem fold_prod (f : σ → α → σ) (g : τ → α → τ) (s : σ) (t : τ) (l : List α) :
    l.foldl (fun q a => (f q.1 a, g q.2 a)) (s, t) = (l.foldl f s, l.foldl g t) := by
  induction l generalizing s t with
  | nil => rfl
  | cons a l ih => exact ih (f s a) (g t a)

def Formula.and (F : Formula α P) (G : Formula α Q) :
    Formula α (fun n w => P n w ∧ Q n w) :=
  ⟨⟨F.machine.State × G.machine.State, inferInstance, inferInstance,
      (F.machine.start, G.machine.start), fun q a => (F.machine.step q.1 a, G.machine.step q.2 a),
      fun q => F.machine.accept q.1 && G.machine.accept q.2⟩, by
    intro n w
    simp only [Machine.run, fold_prod, Bool.and_eq_true]
    exact and_congr (F.correct n w) (G.correct n w)⟩

def Formula.or (F : Formula α P) (G : Formula α Q) :
    Formula α (fun n w => P n w ∨ Q n w) :=
  (F.neg.and G.neg).neg.congr (by intro n w; tauto)

def Formula.implies (F : Formula α P) (G : Formula α Q) :
    Formula α (fun n w => P n w → Q n w) :=
  (F.and G.neg).neg.congr (by intro n w; tauto)

def Formula.iff (F : Formula α P) (G : Formula α Q) :
    Formula α (fun n w => P n w ↔ Q n w) :=
  ((F.implies G).and (G.implies F)).congr (by intro n w; tauto)

def allList (L : List β) (P : β → Predicate α)
    (F : ∀ b, Formula α (P b)) :
    Formula α (fun n w => ∀ b ∈ L, P b n w) :=
  match L with
  | [] => (constant true).congr (by simp)
  | b :: L => ((F b).and (allList L P F)).congr (by simp)

def allFinite (β : Type) [Fintype β] [DecidableEq β] (P : β → Predicate α)
    (F : ∀ b, Formula α (P b)) :
    Formula α (fun n w => ∀ b, P b n w) := by
  -- Fold products over a finite index using a computable finite enumeration.
  let M : Machine α :=
    ⟨(b : β) → (F b).machine.State, inferInstance, inferInstance,
      fun b => (F b).machine.start, fun q a b => (F b).machine.step (q b) a,
      fun q => decide (∀ b, (F b).machine.accept (q b) = true)⟩
  refine ⟨M, fun n w => ?_⟩
  have fold (l : List α) (q : (b : β) → (F b).machine.State) (b : β) :
      l.foldl M.step q b = l.foldl (F b).machine.step (q b) := by
    induction l generalizing q with
    | nil => rfl
    | cons a l ih => exact ih (M.step q a)
  change (decide (∀ b, (F b).machine.accept ((List.ofFn w).foldl M.step M.start b) = true)
    = true) ↔ _
  simp only [decide_eq_true_eq, fold]
  exact forall_congr' fun b => (F b).correct n w

private theorem fold_or (f : α → Bool) (b : Bool) (l : List α) :
    l.foldl (fun q a => q || f a) b = (b || l.any f) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [ih, Bool.or_assoc]

def hit (test : α → Bool) : Formula α (fun _n w => ∃ i, test (w i) = true) :=
  ⟨⟨Bool, inferInstance, inferInstance, false, fun q a => q || test a, id⟩, by
    intro n w
    change (List.ofFn w).foldl (fun q a => q || test a) false = true ↔ _
    simp [fold_or, List.any_eq_true, List.mem_ofFn']⟩

private def pairStep (near : Bool) (P Q : α → Bool) (s : Bool × Bool) (a : α) :
    Bool × Bool :=
  (P a || (!near && s.1), s.2 || (s.1 && Q a))

def PairAt (near : Bool) (P Q : α → Bool) (n : ℕ) (w : Fin n → α) : Prop :=
  ∃ i j, i < j ∧ (near = true → j.val = i.val + 1) ∧ P (w i) = true ∧ Q (w j) = true

private theorem pair_cons (near : Bool) (P Q : α → Bool) (w : Fin (n + 1) → α) :
    PairAt near P Q (n + 1) w ↔ PairAt near P Q n (w ∘ Fin.succ) ∨
      P (w 0) = true ∧ ∃ j : Fin n, (near = true → j.val = 0) ∧ Q (w j.succ) = true := by
  unfold PairAt
  constructor
  · rintro ⟨i, j, hij, hd, hx, hy⟩
    refine Fin.cases (fun hij hd hx => ?_) (fun i hij hd hx => ?_) i hij hd hx
    · refine Fin.cases (fun hij _ _ => (lt_irrefl _ hij).elim) (fun j _ hd hy => ?_) j hij hd hy
      exact Or.inr ⟨hx, j, fun h => by specialize hd h; simp at hd; omega, hy⟩
    · refine Fin.cases (fun hij _ _ => (Fin.not_lt_zero _ hij).elim)
        (fun j hij hd hy => ?_) j hij hd hy
      exact Or.inl ⟨i, j, Fin.succ_lt_succ_iff.mp hij, fun h => by
        specialize hd h
        simp only [Fin.val_succ] at hd
        omega, hx, hy⟩
  · rintro (⟨i, j, hij, hd, hx, hy⟩ | ⟨hx, j, hd, hy⟩)
    · exact ⟨i.succ, j.succ, Fin.succ_lt_succ_iff.mpr hij, fun h => by
        specialize hd h
        simp only [Fin.val_succ]
        omega, hx, hy⟩
    · exact ⟨0, j.succ, Fin.succ_pos j, fun h => by simp [hd h], hx, hy⟩

private theorem fold_pair (near : Bool) (P Q : α → Bool) (w : Fin n → α) (s : Bool × Bool) :
    ((List.ofFn w).foldl (pairStep near P Q) s).2 = true ↔
      s.2 = true ∨
      (s.1 = true ∧ ∃ j : Fin n, (near = true → j.val = 0) ∧ Q (w j) = true) ∨
      PairAt near P Q n w := by
  induction n generalizing s with
  | zero => simp [PairAt]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldl_cons, ih, pair_cons]
    have splitQ : (∃ j : Fin (n + 1), (near = true → j.val = 0) ∧ Q (w j) = true) ↔
        Q (w 0) = true ∨ (near = false ∧ ∃ j : Fin n, Q (w j.succ) = true) := by
      rw [Fin.exists_fin_succ]
      cases near <;> simp
    rw [splitQ]
    cases near
    · simp [pairStep, Function.comp_def]
      tauto
    · simp [pairStep, Function.comp_def, or_assoc, or_comm]

def pair (near : Bool) (P Q : α → Bool) : Formula α (PairAt near P Q) :=
  ⟨⟨Bool × Bool, inferInstance, inferInstance, (false, false), pairStep near P Q, Prod.snd⟩, by
    intro n w
    change ((List.ofFn w).foldl (pairStep near P Q) (false, false)).2 = true ↔ _
    simp [fold_pair]⟩

private def Machine.relabel (M : Machine (α × Bool)) : NFA α M.State :=
  ⟨fun q a => {r | M.step q (a, false) = r ∨ M.step q (a, true) = r},
    {M.start}, {q | M.accept q = true}⟩

private def Machine.subsetStep (M : Machine (α × Bool)) (S : Finset M.State) (a : α) :
    Finset M.State :=
  S.image (fun q => M.step q (a, false)) ∪ S.image (fun q => M.step q (a, true))

private def Machine.project (M : Machine (α × Bool)) : Machine α :=
  ⟨Finset M.State, inferInstance, inferInstance, {M.start}, M.subsetStep,
    fun S => decide (∃ q ∈ S, M.accept q = true)⟩

private theorem project_eval (M : Machine (α × Bool)) (S : Finset M.State) (w : List α) :
    ((w.foldl M.subsetStep S : Finset M.State) : Set M.State) =
      M.relabel.evalFrom (↑S) w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons, ih, NFA.evalFrom_cons]
    congr 1
    ext q
    simp only [Machine.subsetStep, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
      NFA.mem_stepSet, Machine.relabel, Set.mem_ofPred_eq]
    aesop

private theorem relabel_eval (M : Machine (α × Bool)) (S : Set M.State) (w : List α) (q : M.State) :
    q ∈ M.relabel.evalFrom S w ↔
      ∃ z : List (α × Bool), z.map Prod.fst = w ∧ ∃ s ∈ S, z.foldl M.step s = q := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨z, hz, r, hr, he⟩
      obtain ⟨s, hs, hfalse | htrue⟩ := NFA.mem_stepSet.mp hr
      · exact ⟨(a, false) :: z, by simp [hz], s, hs, by simpa [hfalse] using he⟩
      · exact ⟨(a, true) :: z, by simp [hz], s, hs, by simpa [htrue] using he⟩
    · rintro ⟨z, hz, s, hs, he⟩
      cases z with
      | nil => simp at hz
      | cons c z =>
        obtain ⟨b, bit⟩ := c
        simp only [List.map_cons, List.cons.injEq] at hz
        obtain ⟨rfl, hz⟩ := hz
        refine ⟨z, hz, M.step s (b, bit), NFA.mem_stepSet.mpr ⟨s, hs, ?_⟩, he⟩
        cases bit <;> simp [Machine.relabel]

private theorem project_run (M : Machine (α × Bool)) (w : List α) :
    M.project.run w = true ↔
      ∃ z : List (α × Bool), z.map Prod.fst = w ∧ M.run z = true := by
  change (decide (∃ q ∈ w.foldl M.subsetStep {M.start}, M.accept q = true) = true) ↔ _
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, hacc⟩
    have hr : q ∈ M.relabel.evalFrom (({M.start} : Finset M.State) : Set M.State) w := by
      rw [← project_eval]
      exact hq
    obtain ⟨z, hz, s, hs, h⟩ := (relabel_eval M _ _ _).mp hr
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hs
    subst s
    exact ⟨z, hz, by simpa only [Machine.run, h] using hacc⟩
  · rintro ⟨z, hz, hacc⟩
    refine ⟨z.foldl M.step M.start, ?_, hacc⟩
    change _ ∈ ((w.foldl M.subsetStep {M.start} : Finset M.State) : Set M.State)
    rw [project_eval]
    exact (relabel_eval M _ _ _).mpr ⟨z, hz, M.start, by simp, rfl⟩

/-- Existential projection via nondeterministic relabeling and a finite subset state. -/
def Formula.exSet (F : Formula (α × Bool) P) :
    Formula α (fun n w => ∃ X : Fin n → Bool, P n (fun i => (w i, X i))) :=
  ⟨F.machine.project, by
    intro n w
    rw [project_run]
    constructor
    · rintro ⟨z, hz, h⟩
      have hn : z.length = n := by
        simpa using congrArg List.length hz
      obtain ⟨f, rfl⟩ : ∃ f : Fin n → α × Bool, List.ofFn f = z := by
        subst n
        exact ⟨z.get, List.ofFn_get z⟩
      have he : (fun i => (f i).1) = w := by
        apply List.ofFn_injective
        simpa [List.ofFn_comp'] using hz
      refine ⟨fun i => (f i).2, (F.correct _ _).mp ?_⟩
      have hf : (fun i => (w i, (f i).2)) = f := by
        funext i
        rw [← he]
      simpa only [hf] using h
    · rintro ⟨X, hx⟩
      exact ⟨List.ofFn (fun i => (w i, X i)), by simp [Function.comp_def], (F.correct _ _).mpr hx⟩⟩

def singleton (X : α → Bool) :
    Formula α (fun _n w => ∃ i, ∀ j, X (w j) = true ↔ j = i) :=
  ((hit X).and (pair false X X).neg).congr (by
    intro n w
    constructor
    · rintro ⟨⟨i, hi⟩, h⟩
      refine ⟨i, fun j => ⟨fun hj => ?_, fun eq => eq ▸ hi⟩⟩
      rcases lt_trichotomy j i with hji | eq | hij
      · exact (h ⟨j, i, hji, by simp, hj, hi⟩).elim
      · exact eq
      · exact (h ⟨i, j, hij, by simp, hi, hj⟩).elim
    · rintro ⟨i, hi⟩
      refine ⟨⟨i, (hi i).mpr rfl⟩, ?_⟩
      rintro ⟨j, k, hjk, _, hj, hk⟩
      exact hjk.ne (((hi j).mp hj).trans ((hi k).mp hk).symm))

def mark {n : ℕ} (x : Fin n) (i : Fin n) : Bool := decide (i = x)

theorem mark_spec (x i : Fin n) : mark x i = true ↔ i = x := by simp [mark]

/-- First-order existential quantification restricts the projected track to a singleton. -/
def Formula.exPoint (F : Formula (α × Bool) P) :
    Formula α (fun n w => ∃ x : Fin n, P n (fun i => (w i, mark x i))) :=
  ((singleton Prod.snd).and F).exSet.congr (by
    intro n w
    constructor
    · rintro ⟨X, ⟨x, hx⟩, h⟩
      have he : X = mark x := by
        funext i
        apply Bool.eq_iff_iff.mpr
        exact (hx i).trans (mark_spec x i).symm
      exact ⟨x, he ▸ h⟩
    · rintro ⟨x, h⟩
      exact ⟨mark x, ⟨x, mark_spec x⟩, h⟩)

def Formula.allPoint (F : Formula (α × Bool) P) :
    Formula α (fun n w => ∀ x : Fin n, P n (fun i => (w i, mark x i))) :=
  F.neg.exPoint.neg.congr (by intro n w; rw [not_exists]; simp)

def Formula.allSet (F : Formula (α × Bool) P) :
    Formula α (fun n w => ∀ X : Fin n → Bool, P n (fun i => (w i, X i))) :=
  F.neg.exSet.neg.congr (by intro n w; rw [not_exists]; simp)

private theorem fold_comap (step : σ → α → σ) (get : β → α) (s : σ) (l : List β) :
    l.foldl (fun q a => step q (get a)) s = (l.map get).foldl step s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (step s (get a))

def Formula.comap (F : Formula α P) (get : β → α) :
    Formula β (fun n w => P n (get ∘ w)) :=
  ⟨⟨F.machine.State, F.machine.states, F.machine.stateEq, F.machine.start,
      fun q a => F.machine.step q (get a), F.machine.accept⟩, by
    intro n w
    change F.machine.accept ((List.ofFn w).foldl
      (fun q a => F.machine.step q (get a)) F.machine.start) = true ↔ _
    rw [fold_comap, ← List.ofFn_comp']
    exact F.correct n _⟩

/-- Introduce one singleton track per coordinate of a finite tuple of positions. -/
def Formula.exPoints {k : ℕ} {P : Predicate (α × (Fin k → Bool))}
    (F : Formula (α × (Fin k → Bool)) P) :
    Formula α (fun n w => ∃ xs : Fin k → Fin n, P n (fun i => (w i, fun j => mark (xs j) i))) :=
  match k with
  | 0 =>
    (F.comap fun a => (a, Fin.elim0)).congr (by
      intro n w
      have eq (xs : Fin 0 → Fin n) :
          (fun i => (w i, fun j => mark (xs j) i)) = fun i => (w i, Fin.elim0) := by
        funext i
        congr 1
        funext j
        exact Fin.elim0 j
      change P n (fun i => (w i, Fin.elim0)) ↔ _
      exact ⟨fun h => ⟨Fin.elim0, (eq _) ▸ h⟩, fun ⟨xs, h⟩ => eq xs ▸ h⟩)
  | k + 1 =>
    (((F.comap fun a : (α × Bool) × (Fin k → Bool) =>
        (a.1.1, Fin.cons a.1.2 a.2)).exPoints).exPoint).congr (by
      intro n w
      have eq (x : Fin n) (xs : Fin k → Fin n) (i : Fin n) :
          Fin.cons (mark x i) (fun j => mark (xs j) i) =
            fun j => mark (Fin.cons (α := fun _ => Fin n) x xs j) i := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
      constructor
      · rintro ⟨x, xs, hx⟩
        change P n (fun i => (w i, Fin.cons (mark x i) (fun j => mark (xs j) i))) at hx
        exact ⟨Fin.cons (α := fun _ => Fin n) x xs, by simpa only [eq] using hx⟩
      · rintro ⟨xs, hx⟩
        refine ⟨xs 0, xs ∘ Fin.succ, ?_⟩
        have he : Fin.cons (α := fun _ => Fin n) (xs 0) (xs ∘ Fin.succ) = xs := by
          funext j
          refine Fin.cases ?_ (fun j => ?_) j <;> simp
        change P n (fun i => (w i, Fin.cons (mark (xs 0) i) (fun j => mark ((xs ∘ Fin.succ) j) i)))
        simpa only [eq, he] using hx)

end WordTracks

/-! Effective finite-state recognition of bounded-jump pattern avoidance. -/

namespace Nadler
open WordTracks

private def pairDist (d : ℕ) (X Y : α → Bool) : Predicate α :=
  fun n w => ∃ i j : Fin n, j.val = i.val + d ∧ X (w i) = true ∧ Y (w j) = true

private def distance (d : ℕ) (X Y : α → Bool) : Formula α (pairDist d X Y) :=
  match d with
  | 0 => (hit fun a => X a && Y a).congr (by
      intro n w
      simp only [Bool.and_eq_true, pairDist, Nat.add_zero]
      exact ⟨fun ⟨i, hx, hy⟩ => ⟨i, i, rfl, hx, hy⟩,
        fun ⟨i, j, h, hx, hy⟩ => ⟨i, hx, Fin.ext h ▸ hy⟩⟩)
  | d + 1 =>
    ((distance d (X ∘ Prod.fst) Prod.snd).and
      (pair true Prod.snd (Y ∘ Prod.fst))).exPoint.congr (by
      intro n w
      simp only [pairDist, PairAt, Function.comp_apply, mark_spec, forall_const]
      constructor
      · rintro ⟨u, ⟨i, a, ha, hx, rfl⟩, b, j, _, hj, rfl, hy⟩
        exact ⟨i, j, by omega, hx, hy⟩
      · rintro ⟨i, j, hj, hx, hy⟩
        let u : Fin n := ⟨i.val + d, by have := j.isLt; omega⟩
        exact ⟨u, ⟨i, u, rfl, hx, rfl⟩, u, j, (show u.val < j.val by
          dsimp [u]; omega), by dsimp [u]; omega, rfl, hy⟩)

private def linked (get : α → Letter m) (X Y : α → Bool) : Predicate α :=
  fun n w => ∃ i j : Fin n, X (w i) = true ∧ Y (w j) = true ∧ Edge (get ∘ w) i j

private def edgeFormula (get : α → Letter m) (X Y : α → Bool) :
    Formula α (linked get X Y) := by
  let P (a : Letter m) := fun (n : ℕ) (w : Fin n → α) =>
    ∃ i j : Fin n, X (w i) = true ∧ Y (w j) = true ∧ get (w i) = a ∧
      (a : ℤ) ≠ 0 ∧ (j.val : ℤ) = (i.val : ℤ) + (a : ℤ)
  have each (a : Letter m) : Formula α (P a) := by
    let Z := fun c => X c && decide (get c = a)
    if ha : (a : ℤ) = 0 then
      exact (constant false).congr (by intro n w; simp [P, ha])
    else if hp : 0 ≤ (a : ℤ) then
      exact (distance (a : ℤ).toNat Z Y).congr (by
        intro n w
        simp only [P, pairDist, Z, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨i, j, h, ⟨hx, he⟩, hy⟩
          exact ⟨i, j, hx, hy, he, by omega⟩
        · rintro ⟨i, j, hx, hy, he, h⟩
          exact ⟨i, j, by omega, ⟨hx, he⟩, hy⟩)
    else
      exact (distance (-(a : ℤ)).toNat Y Z).congr (by
        intro n w
        simp only [P, pairDist, Z, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨j, i, h, hy, hx, he⟩
          exact ⟨i, j, hx, hy, he, by omega⟩
        · rintro ⟨i, j, hx, hy, he, h⟩
          exact ⟨j, i, by omega, hy, hx, he⟩)
  refine (allFinite (Letter m) (fun a n w => ¬ P a n w) (fun a => (each a).neg)).neg.congr ?_
  intro n w
  rw [not_forall]
  simp only [not_not]
  constructor
  · rintro ⟨a, i, j, hx, hy, he, hn, hd⟩
    exact ⟨i, j, hx, hy, by simpa [Edge, Function.comp_apply, he] using And.intro hn hd⟩
  · rintro ⟨i, j, hx, hy, he⟩
    exact ⟨get (w i), i, j, hx, hy, rfl, he.1, he.2⟩

private def members (X S : α → Bool) : Predicate α :=
  fun n w => ∃ i : Fin n, X (w i) = true ∧ S (w i) = true

private def inSet (X S : α → Bool) : Formula α (members X S) :=
  (hit fun a => X a && S a).congr (by intro n w; simp [members])

private def closed (get : α → Letter m) (S : α → Bool) : Predicate α :=
  fun _ w => ∀ i j, Edge (get ∘ w) i j → S (w i) = true → S (w j) = true

private def closure (get : α → Letter m) (S : α → Bool) : Formula α (closed get S) :=
  (edgeFormula get S (fun a => !S a)).neg.congr (by
    intro n w
    simp only [linked, Bool.not_eq_true', closed]
    constructor
    · intro h i j e hi
      cases hj : S (w j)
      · exact (h ⟨i, j, hi, hj, e⟩).elim
      · rfl
    · rintro h ⟨i, j, hi, hj, e⟩
      exact Bool.noConfusion (hj.symm.trans (h i j e hi)))

private def trackReach (get : α → Letter m) (X Y : α → Bool) : Predicate α :=
  fun n w => ∀ S : Fin n → Bool,
    (∃ i, X (w i) = true ∧ S i = true) →
    (∀ i j, Edge (get ∘ w) i j → S i = true → S j = true) →
    ∃ j, Y (w j) = true ∧ S j = true

private def reachFormula (get : α → Letter m) (X Y : α → Bool) :
    Formula α (trackReach get X Y) :=
  ((inSet (X ∘ Prod.fst) Prod.snd).implies
    ((closure (get ∘ Prod.fst) Prod.snd).implies
      (inSet (Y ∘ Prod.fst) Prod.snd))).allSet.congr (by
        intro n w
        rfl)

private theorem reach_track_iff (get : α → Letter m) (X Y : α → Bool) (w : Fin n → α)
    {x y : Fin n} (hx : ∀ i, X (w i) = true ↔ i = x) (hy : ∀ j, Y (w j) = true ↔ j = y) :
    trackReach get X Y n w ↔ Reach (Edge (get ∘ w)) x y := by
  simp only [trackReach, hx, hy, exists_eq_left]
  constructor
  · intro h S hs hc
    classical
    exact of_decide_eq_true (h (fun i => decide (S i)) (decide_eq_true hs)
      (fun i j e hi => decide_eq_true (hc i j e (of_decide_eq_true hi))))
  · intro h S
    exact h (fun i => S i = true)

private def everyPosition (S : α → Bool) : Formula α (fun _ w => ∀ i, S (w i) = true) :=
  (hit fun a => !S a).neg.congr (by
    intro n w
    simp only [not_exists, Bool.not_eq_true']
    exact forall_congr' fun i => by cases S (w i) <;> simp)

private def terminal (get : α → Letter m) : Formula α
    (fun _ w => ∃! t, (get (w t) : ℤ) = 0) :=
  (singleton fun a => decide ((get a : ℤ) = 0)).congr (by
    intro n w
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, (hi i).mpr rfl, fun j => (hi j).mp⟩,
      fun ⟨i, hi, h⟩ => ⟨i, fun j => ⟨h j, fun e => e ▸ hi⟩⟩⟩)

private def successors (get : α → Letter m) : Formula α
    (fun _ w => ∀ i, (get (w i) : ℤ) ≠ 0 → ∃ j, Edge (get ∘ w) i j) :=
  ((inSet Prod.snd (fun a => decide ((get a.1 : ℤ) ≠ 0))).implies
    (edgeFormula (get ∘ Prod.fst) Prod.snd (fun _ => true))).allPoint.congr (by
      intro n w
      simp [members, linked, mark_spec, Function.comp_def])

private def connected (get : α → Letter m) :
    Formula α (fun _ w => ∃ s, ∀ y, Reach (Edge (get ∘ w)) s y) :=
  ((inSet (Prod.snd ∘ Prod.fst) Prod.snd).implies
    ((closure (get ∘ Prod.fst ∘ Prod.fst) Prod.snd).implies
      (everyPosition Prod.snd))).allSet.exPoint.congr (by
    intro n w
    simp only [members, closed, Function.comp_apply, mark_spec, exists_eq_left]
    constructor
    · rintro ⟨s, h⟩
      refine ⟨s, fun y S hs hc => ?_⟩
      classical
      exact of_decide_eq_true (h (fun i => decide (S i)) (decide_eq_true hs)
        (fun i j e hSi => decide_eq_true (hc i j e (of_decide_eq_true hSi))) y)
    · rintro ⟨s, h⟩
      exact ⟨s, fun S hs hc y => h y (fun i => S i = true) hs hc⟩)

private def pathFormula (m : ℕ) : Formula (Letter m) (fun _ w => PathCode w) :=
  ((hit fun _ : Letter m => true).neg.or
    ((terminal id).and ((successors id).and (connected id)))).congr (by
      intro n w
      simp [PathCode, Function.comp_def])

private def patternBody (m : ℕ) (τ : Pattern) :
    Formula (Letter m × (Fin τ.1 → Bool)) (fun n w =>
      ∀ i j, let X := fun a : Letter m × (Fin τ.1 → Bool) => a.2 i
             let Y := fun a : Letter m × (Fin τ.1 → Bool) => a.2 j
        (i < j → ¬ members X Y n w ∧ trackReach Prod.fst X Y n w) ∧
        (PairAt false X Y n w ↔ τ.2 i < τ.2 j)) := by
  apply allFinite (Fin τ.1)
  intro i
  apply allFinite (Fin τ.1)
  intro j
  let X := fun a : Letter m × (Fin τ.1 → Bool) => a.2 i
  let Y := fun a : Letter m × (Fin τ.1 → Bool) => a.2 j
  exact (((constant (decide (i < j))).implies
    ((inSet X Y).neg.and (reachFormula Prod.fst X Y))).and
    ((pair false X Y).iff (constant (decide (τ.2 i < τ.2 j))))).congr (by
      intro n w
      simp [X, Y])

private def patternFormula (m : ℕ) (τ : Pattern) :
    Formula (Letter m) (fun _ w => CodeOccurs w τ) :=
  (patternBody m τ).exPoints.congr (by
    intro n w
    unfold CodeOccurs
    apply exists_congr
    intro xs
    let v (i : Fin n) : Letter m × (Fin τ.1 → Bool) := (w i, fun j => mark (xs j) i)
    have marked (i : Fin τ.1) (u : Fin n) : (v u).2 i = true ↔ u = xs i := mark_spec _ _
    have hr (i j : Fin τ.1) :
        trackReach Prod.fst (fun a : Letter m × (Fin τ.1 → Bool) => a.2 i) (fun a => a.2 j) n v ↔
          Reach (Edge w) (xs i) (xs j) :=
      reach_track_iff Prod.fst _ _ v (marked i) (marked j)
    have hd (i j : Fin τ.1) :
        members (fun a : Letter m × (Fin τ.1 → Bool) => a.2 i)
          (fun a => a.2 j) n v ↔ xs i = xs j := by
      simp only [members, marked, exists_eq_left]
    have hl (i j : Fin τ.1) :
        PairAt false (fun a : Letter m × (Fin τ.1 → Bool) => a.2 i)
          (fun a => a.2 j) n v ↔ xs i < xs j := by
      simp only [PairAt, Bool.false_eq_true, false_implies, true_and, marked]
      constructor
      · rintro ⟨a, b, h, rfl, rfl⟩
        exact h
      · intro h
        exact ⟨xs i, xs j, h, rfl, rfl⟩
    change (∀ i j, (_ →
      ¬ members (fun a : Letter m × (Fin τ.1 → Bool) => a.2 i) (fun a => a.2 j) n v ∧
      trackReach Prod.fst (fun a : Letter m × (Fin τ.1 → Bool) => a.2 i) (fun a => a.2 j) n v) ∧
      (PairAt false (fun a : Letter m × (Fin τ.1 → Bool) => a.2 i) (fun a => a.2 j) n v ↔ _)) ↔ _
    simp only [hd, hr, hl]
    exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩,
      fun h i j => ⟨h.1 i j, h.2 i j⟩⟩)

/-- A finite, computable DFA for the successor codes that avoid the given patterns. -/
def avoidanceFormula (m : ℕ) (forbidden : List Pattern) :
    Formula (Letter m) (fun _ w => ValidCode forbidden w) :=
  (pathFormula m).and
    (allList forbidden (fun τ _ w => ¬ CodeOccurs w τ) (fun τ => (patternFormula m τ).neg))

def automaton (m : ℕ) (forbidden : List Pattern) : Machine (Letter m) :=
  (avoidanceFormula m forbidden).machine

private theorem accepts_code (m : ℕ) (forbidden : List Pattern) (w : Code m n) :
    List.ofFn w ∈ (automaton m forbidden).dfa.accepts ↔ ValidCode forbidden w :=
  (avoidanceFormula m forbidden).correct n w

/-- The source permutations are in bijection with length-n words accepted by the constructed DFA. -/
noncomputable def acceptedWordsEquiv (m n : ℕ) (forbidden : List Pattern) :
    Permutations m n forbidden ≃
      {w : List (Letter m) // w.length = n ∧ w ∈ (automaton m forbidden).dfa.accepts} := by
  refine (successorCodeEquiv m n forbidden).trans (Equiv.ofBijective
    (fun w => ⟨List.ofFn w.1, List.length_ofFn, (accepts_code m forbidden w.1).mpr w.2⟩) ?_)
  constructor
  · intro x y h
    exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  · rintro ⟨w, hn, hw⟩
    subst n
    refine ⟨⟨w.get, (accepts_code m forbidden w.get).mp (by rwa [List.ofFn_get])⟩, ?_⟩
    exact Subtype.ext (List.ofFn_get _)

end Nadler

/-! Exact length enumeration by dynamic programming over DFA states. -/

namespace WordTracks
open scoped BigOperators

private def tabulate (M : Machine α) (f : M.State → ℕ) : Finset (M.State × ℕ) :=
  Finset.univ.map ⟨fun q => (q, f q), fun _ _ h => congrArg Prod.fst h⟩

def lookup (M : Machine α) (T : Finset (M.State × ℕ)) (q : M.State) : ℕ :=
  ∑ row ∈ T with row.1 = q, row.2

private theorem lookup_tabulate (M : Machine α) (f : M.State → ℕ) (q : M.State) :
    lookup M (tabulate M f) q = f q := by
  rw [lookup, Finset.sum_filter, tabulate, Finset.sum_map]
  change (∑ x : M.State, if x = q then f x else 0) = f q
  simp

/-- Maintain one suffix count per state. The previous table is computed once. -/
def table [Fintype α] (M : Machine α) : ℕ → Finset (M.State × ℕ)
  | 0 => tabulate M fun q => if M.accept q then 1 else 0
  | n + 1 =>
    let prev := table M n
    tabulate M fun q => ∑ a, lookup M prev (M.step q a)

def Machine.count [Fintype α] (M : Machine α) (n : ℕ) : ℕ :=
  lookup M (table M n) M.start

private def indicator (M : Machine α) (q : M.State) (w : List α) : ℕ :=
  if M.accept (w.foldl M.step q) = true then 1 else 0

private def suffixSpec [Fintype α] (M : Machine α) (n : ℕ) (q : M.State) : ℕ :=
  ∑ w : Fin n → α, indicator M q (List.ofFn w)

private theorem suffix_succ [Fintype α] (M : Machine α) (n : ℕ) (q : M.State) :
    suffixSpec M (n + 1) q = ∑ a, suffixSpec M n (M.step q a) := by
  unfold suffixSpec
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => α)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp [e, Fin.consEquiv, indicator]

private theorem lookup_table [Fintype α] (M : Machine α) (n : ℕ) (q : M.State) :
    lookup M (table M n) q = suffixSpec M n q := by
  induction n generalizing q with
  | zero => simp [table, lookup_tabulate, suffixSpec, indicator]
  | succ n ih => simp [table, lookup_tabulate, ih, suffix_succ]

private noncomputable def lengthWordEquiv (M : Machine α) (n : ℕ) :
    {w : Fin n → α // M.run (List.ofFn w) = true} ≃
    {w : List α // w.length = n ∧ w ∈ M.dfa.accepts} :=
  Equiv.ofBijective (fun w => ⟨List.ofFn w.1, List.length_ofFn, w.2⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
    · rintro ⟨w, hn, hw⟩
      subst n
      refine ⟨⟨w.get, ?_⟩, Subtype.ext (List.ofFn_get _)⟩
      rw [List.ofFn_get]
      exact hw)

private theorem Machine.count_eq_card [Fintype α] (M : Machine α) (n : ℕ) :
    M.count n = Nat.card {w : List α // w.length = n ∧ w ∈ M.dfa.accepts} := by
  rw [← Nat.card_congr (lengthWordEquiv M n), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Machine.count, lookup_table, suffixSpec]
  change (∑ w : Fin n → α, if M.run (List.ofFn w) = true then 1 else 0) = _
  simp

private theorem suffix_bound [Fintype α] (M : Machine α) (n : ℕ) (q : M.State) :
    suffixSpec M n q ≤ Fintype.card α ^ n := calc
  _ ≤ ∑ _ : Fin n → α, 1 := Finset.sum_le_sum fun w _ => by simp [indicator]; split <;> omega
  _ = _ := by simp

/-- Every entry of the suffix table fits in the indicated number of binary digits. -/
private theorem lookup_table_binary_bound [Fintype α] (M : Machine α) (n : ℕ) (q : M.State) :
    lookup M (table M n) q < 2 ^ ((Fintype.card α).log2.succ * n + 1) := by
  have hbase : Fintype.card α < 2 ^ (Fintype.card α).log2.succ := Nat.lt_log2_self
  rw [lookup_table]
  calc
    _ ≤ Fintype.card α ^ n := suffix_bound M n q
    _ ≤ (2 ^ (Fintype.card α).log2.succ) ^ n := Nat.pow_le_pow_left hbase.le n
    _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end WordTracks

namespace Nadler

/-- Exact finite-state enumeration with the given maximum jump and forbidden patterns. -/
def count (m : ℕ) (forbidden : List Pattern) (n : ℕ) : ℕ :=
  (automaton m forbidden).count n

theorem count_eq (m : ℕ) (forbidden : List Pattern) (n : ℕ) :
    count m forbidden n = Nat.card (Permutations m n forbidden) :=
  ((automaton m forbidden).count_eq_card n).trans
    (Nat.card_congr (acceptedWordsEquiv m n forbidden)).symm

private theorem letter_card (m : ℕ) : Fintype.card (Letter m) = 2 * m + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

theorem table_binary_bound (m : ℕ) (forbidden : List Pattern) (n : ℕ)
    (q : (automaton m forbidden).State) :
    WordTracks.lookup (automaton m forbidden)
        (WordTracks.table (automaton m forbidden) n) q <
      2 ^ ((2 * m + 1).log2.succ * n + 1) := by
  rw [← letter_card]
  exact WordTracks.lookup_table_binary_bound (automaton m forbidden) n q

end Nadler
