/- GID: D5/S3/ConceptDynamics/Control/LeastDeviationCover
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Control/LeastDeviationCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A least touched set for deterministic recovery relative to a default action. -/

import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Bounds.Defs

namespace D5.S3.ConceptDynamics.Control.LeastDeviationCover

open Set
open scoped Classical

set_option autoImplicit false

universe u v w z
variable {X : Type u} {A : Type v} {O : Type w} {Y : Type z}

/-- Each observation is calculated from the hidden initial state and the
entire action and observation history. -/
def Observation (X : Type u) (A : Type v) (O : Type w) :=
  List (A × O) → A → X → O

/-- A deterministic policy of the prescribed depth. Each continuation depends
only on the observation returned after the chosen action. -/
inductive Policy (A : Type v) (O : Type w) : ℕ → Type (max v w)
  | stop : Policy A O 0
  | step {n : ℕ} (action : A) (next : O → Policy A O n) : Policy A O (n + 1)

/-- Full transcript after the supplied starting history. -/
def transcript (read : Observation X A O) :
    {n : ℕ} → Policy A O n → List (A × O) → X → List (A × O)
  | _, .stop, _, _ => []
  | _, .step a next, h, x =>
    let o := read h a x
    (a,o) :: transcript read (next o) (h ++ [(a,o)]) x

/-- The child support obtained from one deterministic observation. -/
def child (read : Observation X A O) (h : List (A × O)) (B : Set X)
    (a : A) (o : O) : Set X := {x ∈ B | read h a x = o}

/-- A policy recovers the target when equal transcripts have the same target
on the admissible initial states. -/
def Success (read : Observation X A O) (target : X → Y) {n : ℕ}
    (h : List (A × O)) (B : Set X) (p : Policy A O n) : Prop :=
  (fun x : B => target x).FactorsThrough (fun x : B => transcript read p h x)

/-- Admissible initial states whose actual policy transcript uses a
nondefault action. -/
def touches (read : Observation X A O) (base : A) {n : ℕ}
    (h : List (A × O)) (B : Set X) (p : Policy A O n) : Set X :=
  {x ∈ B | ∃ pair ∈ transcript read p h x, pair.1 ≠ base}

private theorem success_step (read : Observation X A O) (target : X → Y)
    {n : ℕ} (h : List (A × O)) (B : Set X) (a : A) (next : O → Policy A O n) :
    Success read target h B (.step a next) ↔
      ∀ o, Success read target (h ++ [(a,o)]) (child read h B a o) (next o) := by
  constructor
  · intro hs o x y equality
    have hx := x.2.2
    have hy := y.2.2
    apply hs (a := ⟨x, x.2.1⟩) (b := ⟨y, y.2.1⟩)
    change transcript read (.step a next) h (x : X) =
      transcript read (.step a next) h (y : X)
    simp only [transcript, hx, hy, List.cons.injEq, true_and]
    exact equality
  · intro hs x y equality
    change transcript read (.step a next) h (x : X) =
      transcript read (.step a next) h (y : X) at equality
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and] at equality
    obtain ⟨obs, run⟩ := equality
    exact hs (read h a x) (a := ⟨x, x.2, rfl⟩) (b := ⟨y, y.2, obs.symm⟩)
      (by simpa only [obs] using run)

private theorem touches_step_of_nondefault (read : Observation X A O) (base : A)
    {n : ℕ} (h : List (A × O)) (B : Set X) (a : A) (next : O → Policy A O n)
    (ha : a ≠ base) : touches read base h B (.step a next) = B := by
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    exact ⟨hx, (a, read h a x), by simp [transcript], ha⟩

private theorem touches_step_default (read : Observation X A O) (base : A)
    {n : ℕ} (h : List (A × O)) (B : Set X) (next : O → Policy A O n) :
    touches read base h B (.step base next) =
      ⋃ o, touches read base (h ++ [(base,o)]) (child read h B base o) (next o) := by
  ext x
  constructor
  · rintro ⟨hx, pair, hm, ha⟩
    apply Set.mem_iUnion.mpr
    refine ⟨read h base x, ⟨hx,rfl⟩, pair, ?_, ha⟩
    simp only [transcript, List.mem_cons] at hm
    exact hm.resolve_left (fun e => ha (congrArg Prod.fst e))
  · intro hx
    obtain ⟨o, ⟨hx, obs⟩, pair, hm, ha⟩ := Set.mem_iUnion.mp hx
    exact ⟨hx, pair, by simp [transcript, obs, hm], ha⟩

/-- Feasibility of a successful continuation at a history and belief. -/
def Feasible (read : Observation X A O) (target : X → Y) (n : ℕ)
    (h : List (A × O)) (B : Set X) : Prop := ∃ p : Policy A O n, Success read target h B p

/-- Combine the least touched sets of the default children when all of them
are feasible. If one child is infeasible, include the entire current support. -/
noncomputable def leastTouch (read : Observation X A O) (base : A) (target : X → Y) :
    ℕ → List (A × O) → Set X → Set X
  | 0, _, _ => ∅
  | n+1, h, B =>
    if ∀ o, Feasible read target n (h ++ [(base,o)]) (child read h B base o)
    then ⋃ o, leastTouch read base target n (h ++ [(base,o)]) (child read h B base o)
    else B

/-- Whenever successful recovery is possible, the recursion gives the unique
least touched set by inclusion, and a policy attains it. -/
private theorem least_touch_attained (read : Observation X A O) (base : A) (target : X → Y) (n : ℕ)
    (h : List (A × O)) (B : Set X) (hf : Feasible read target n h B) :
    IsLeast {S : Set X | ∃ p : Policy A O n,
      Success read target h B p ∧ touches read base h B p = S}
      (leastTouch read base target n h B) := by
  classical
  induction n generalizing h B with
  | zero =>
    obtain ⟨p,hp⟩ := hf
    cases p
    refine ⟨⟨.stop, hp, by simp [touches, transcript, leastTouch]⟩, ?_⟩
    intro S _
    exact Set.empty_subset S
  | succ n ih =>
    let cs (o : O) := child read h B base o
    let hist (o : O) := h ++ [(base,o)]
    by_cases hd : ∀ o, Feasible read target n (hist o) (cs o)
    · have sets (o : O) := ih (hist o) (cs o) (hd o)
      choose p hp ht using fun o => (sets o).1
      refine ⟨⟨.step base p, (success_step read target h B base p).mpr hp, ?_⟩, ?_⟩
      · rw [leastTouch, ite_eq_left hd, touches_step_default]
        exact congrArg iUnion (funext ht)
      rintro S ⟨p', hp', rfl⟩
      cases p' with
      | step a p' =>
        by_cases ha : a = base
        · subst a
          rw [leastTouch, ite_eq_left hd, touches_step_default]
          apply Set.iUnion_mono
          intro o
          exact (sets o).2 ⟨p' o, (success_step read target h B base p').mp hp' o, rfl⟩
        · rw [touches_step_of_nondefault _ _ _ _ _ _ ha, leastTouch, ite_eq_left hd]
          intro x hx
          obtain ⟨o, hx⟩ := Set.mem_iUnion.mp hx
          rw [← ht o] at hx
          exact hx.1.1
    · have all (p : Policy A O (n+1)) (hp : Success read target h B p) :
          touches read base h B p = B := by
        cases p with
        | step a next =>
          have hn : a ≠ base := by
            intro eq
            subst a
            exact hd (fun o => ⟨next o, (success_step read target h B base next).mp hp o⟩)
          exact touches_step_of_nondefault _ _ _ _ _ _ hn
      obtain ⟨p,hp⟩ := hf
      refine ⟨⟨p,hp,?_⟩,?_⟩
      · rw [all p hp, leastTouch, ite_eq_right hd]
      rintro S ⟨p', hp', rfl⟩
      rw [all p' hp', leastTouch, ite_eq_right hd]

/-- Feasibility by backward recursion. A terminal support must be target-constant;
at an earlier node a single action must allow success in every child. -/
def canRecover (read : Observation X A O) (target : X → Y) :
    ℕ → List (A × O) → Set X → Prop
  | 0, _, B => ∀ x ∈ B, ∀ y ∈ B, target x = target y
  | n+1, h, B => ∃ a, ∀ o, canRecover read target n (h ++ [(a,o)]) (child read h B a o)

private theorem feasible_iff_recursion (read : Observation X A O) (target : X → Y) (n : ℕ)
    (h : List (A × O)) (B : Set X) : Feasible read target n h B ↔ canRecover read target n h B := by
  induction n generalizing h B with
  | zero =>
    constructor
    · rintro ⟨p, hp⟩ x hx y hy
      cases p
      exact hp (a := ⟨x,hx⟩) (b := ⟨y,hy⟩) rfl
    · intro h
      exact ⟨.stop, fun ⟨x,hx⟩ ⟨y,hy⟩ _ => h x hx y hy⟩
  | succ n ih =>
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | step a p =>
        refine ⟨a, ?_⟩
        intro o
        exact (ih _ _).mp ⟨p o, (success_step read target h B a p).mp hp o⟩
    · rintro ⟨a, ha⟩
      choose p hp using fun o => (ih _ _).mpr (ha o)
      exact ⟨.step a p, (success_step read target h B a p).mpr hp⟩

/-- An all-default path that remains infeasible down to a target-mixed leaf. -/
def blockedPath (read : Observation X A O) (base : A) (target : X → Y) :
    ℕ → List (A × O) → Set X → Prop
  | 0, h, B => ¬ canRecover read target 0 h B
  | n+1, h, B => ¬ canRecover read target (n+1) h B ∧
      ∃ o, blockedPath read base target n (h ++ [(base,o)]) (child read h B base o)

private theorem blocked_iff (read : Observation X A O) (base : A) (target : X → Y) (n : ℕ)
    (h : List (A × O)) (B : Set X) :
    blockedPath read base target n h B ↔ ¬ canRecover read target n h B := by
  induction n generalizing h B with
  | zero => rfl
  | succ n ih =>
    refine ⟨And.left, fun hb => ⟨hb, ?_⟩⟩
    have hd : ¬ ∀ o, canRecover read target n (h ++ [(base,o)]) (child read h B base o) :=
      fun hh => hb ⟨base, hh⟩
    obtain ⟨o, ho⟩ := not_forall.mp hd
    exact ⟨o, (ih _ _).mpr ho⟩

/-- Union of supports of the last rescuable histories of target-mixed
all-default leaves. A node contributes if it is feasible but a default
child has a path of infeasible nodes down to a mixed leaf. -/
noncomputable def lastRescueCover (read : Observation X A O) (base : A) (target : X → Y) :
    ℕ → List (A × O) → Set X → Set X
  | 0, _, _ => ∅
  | n+1, h, B =>
    (if canRecover read target (n+1) h B ∧
        ∃ o, blockedPath read base target n (h ++ [(base,o)]) (child read h B base o)
      then B else ∅) ∪
      ⋃ o, lastRescueCover read base target n (h ++ [(base,o)]) (child read h B base o)

private theorem cover_subset (read : Observation X A O) (base : A) (target : X → Y) (n : ℕ)
    (h : List (A × O)) (B : Set X) : lastRescueCover read base target n h B ⊆ B := by
  induction n generalizing h B with
  | zero => exact Set.empty_subset B
  | succ n ih =>
    rw [lastRescueCover]
    apply Set.union_subset
    · split <;> simp
    · apply Set.iUnion_subset
      intro o
      exact (ih _ _).trans (fun _ hx => hx.1)

private theorem leastTouch_eq_cover (read : Observation X A O) (base : A) (target : X → Y)
    (n : ℕ) (h : List (A × O)) (B : Set X) (hf : Feasible read target n h B) :
    leastTouch read base target n h B = lastRescueCover read base target n h B := by
  induction n generalizing h B with
  | zero => rfl
  | succ n ih =>
    by_cases hd : ∀ o, Feasible read target n (h ++ [(base,o)]) (child read h B base o)
    · have hn : ¬ (canRecover read target (n+1) h B ∧
          ∃ o, blockedPath read base target n (h ++ [(base,o)]) (child read h B base o)) := by
        rintro ⟨_, o, ho⟩
        exact (blocked_iff read base target n _ _).mp ho
          ((feasible_iff_recursion read target n _ _).mp (hd o))
      rw [leastTouch, ite_eq_left hd, lastRescueCover, ite_eq_right hn, empty_union]
      exact congrArg iUnion (funext fun o => ih _ _ (hd o))
    · have hb : canRecover read target (n+1) h B ∧
          ∃ o, blockedPath read base target n (h ++ [(base,o)]) (child read h B base o) := by
        obtain ⟨o, ho⟩ := not_forall.mp hd
        exact ⟨(feasible_iff_recursion read target _ _ _).mp hf, o,
          (blocked_iff read base target n _ _).mpr
            (fun hn => ho ((feasible_iff_recursion read target n _ _).mpr hn))⟩
      rw [leastTouch, ite_eq_right hd]
      apply Set.Subset.antisymm
      · rw [lastRescueCover, ite_eq_left hb]
        exact Set.subset_union_left
      · exact cover_subset read base target _ _ _

/-- Backward recursion decides feasibility and, when feasible, its touched
set is attained, least by inclusion, and exactly the last-rescuable cover. -/
theorem least_deviation_cover (read : Observation X A O) (base : A) (target : X → Y)
    (n : ℕ) (h : List (A × O)) (B : Set X) :
    (Feasible read target n h B ↔ canRecover read target n h B) ∧
      (Feasible read target n h B →
        IsLeast {S : Set X | ∃ p : Policy A O n, Success read target h B p ∧
          touches read base h B p = S} (leastTouch read base target n h B) ∧
        leastTouch read base target n h B = lastRescueCover read base target n h B) :=
  ⟨feasible_iff_recursion read target n h B, fun hf =>
    ⟨least_touch_attained read base target n h B hf, leastTouch_eq_cover read base target n h B hf⟩⟩

section LastAction

variable {H C : Type*}

/-- At the last action the selector sees the compressed history. The decoder
still sees the full history and the response, and equality of full histories
already implies equality of the chosen actions. -/
def LastSuccess (history : X → H) (compress : H → C) (read : A → X → O)
    (target : X → Y) (select : C → A) : Prop :=
  target.FactorsThrough (fun x => (history x, read (select (compress (history x))) x))

/-- One action succeeds in a compression class if it recovers targets
on each full-history fiber of that class. -/
def ClassGood (history : X → H) (compress : H → C) (read : A → X → O)
    (target : X → Y) (k : C) (a : A) : Prop :=
  ∀ x y, compress (history x) = k → history x = history y →
    read a x = read a y → target x = target y

private theorem last_success_iff_class (history : X → H) (compress : H → C)
    (read : A → X → O) (target : X → Y) (select : C → A) :
    LastSuccess history compress read target select ↔
      ∀ k, ClassGood history compress read target k (select k) := by
  constructor
  · intro h k x y hx he hr
    apply h (a := x) (b := y)
    apply Prod.ext he
    simpa only [← he, hx] using hr
  · intro h x y he
    have hist : history x = history y := congrArg Prod.fst he
    have ans : read (select (compress (history x))) x =
        read (select (compress (history y))) y := congrArg Prod.snd he
    rw [← hist] at ans
    exact h (compress (history x)) x y rfl hist ans

/-- The forced compression classes are precisely those where the default
action fails on at least one realized full-history fiber. -/
def forcedClasses (history : X → H) (compress : H → C) (read : A → X → O)
    (target : X → Y) (base : A) : Set X :=
  {x | ¬ ClassGood history compress read target (compress (history x)) base}

/-- A compressed last-action selector is feasible exactly when each class has
a common successful action. In the feasible case, the full forced classes
form its attained least touched set. -/
theorem compressed_last_action (history : X → H) (compress : H → C)
    (read : A → X → O) (target : X → Y) (base : A) :
    ((∃ select : C → A, LastSuccess history compress read target select) ↔
      ∀ k, ∃ a, ClassGood history compress read target k a) ∧
    ((∀ k, ∃ a, ClassGood history compress read target k a) →
      IsLeast {S : Set X | ∃ select : C → A, LastSuccess history compress read target select ∧
        {x | select (compress (history x)) ≠ base} = S}
        (forcedClasses history compress read target base)) := by
  constructor
  · constructor
    · rintro ⟨select, hs⟩ k
      exact ⟨select k, (last_success_iff_class history compress read target select).mp hs k⟩
    · intro common
      choose select good using common
      exact ⟨select, (last_success_iff_class history compress read target select).mpr good⟩
  · intro common
    choose select good using common
    constructor
    · let next (k : C) := if ClassGood history compress read target k base then base else select k
      refine ⟨next, (last_success_iff_class history compress read target next).mpr ?_, ?_⟩
      · intro k
        dsimp only [next]
        split
        · assumption
        · exact good k
      · ext x
        change (next (compress (history x)) ≠ base) ↔
          ¬ ClassGood history compress read target (compress (history x)) base
        dsimp only [next]
        split
        · rename_i h
          simp [h]
        · rename_i h
          exact ⟨fun _ => h, fun _ eq => h (eq ▸ good _)⟩
    · rintro S ⟨p, hp,rfl⟩ x hx eq
      exact hx (eq ▸ (last_success_iff_class history compress read target p).mp hp _)

end LastAction

end D5.S3.ConceptDynamics.Control.LeastDeviationCover
