/- GID: D5/S3/Observer/Budget/EggTree
   generality: I
   mirror-B: D5/B/S3/Observer/Budget/EggTree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A query tree fits both budgets exactly when each prefix leaf can pay for its continuation. -/

import D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
import Lean.Elab.Tactic.Omega

/-!
# Adaptive composition of threshold searches

At a leaf of the first search, the number of eggs already broken can
determine which search to run next. A bound on each resource separately
can lose the correlation between the two costs. The exact structural
criterion below retains it. The compiled strategy uses only the binary
outcomes specified by Cao, Chen and Miller.

The application to a pair of coordinates followed by three more is
from the-omega-institute/trureturing-research#525.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation

/-- Unindexed syntax; resource bounds are computed independently. -/
inductive SmallTree {d : Nat} (N : Fin d → Nat) : Type where
  | leaf (guess : Point N) : SmallTree N
  | ask (query : Query N) (broken intact : SmallTree N) : SmallTree N

namespace SmallTree

/-- Maximum number of queries on a structural path. -/
def depth {d : Nat} {N : Fin d → Nat} : SmallTree N → Nat
  | .leaf _ => 0
  | .ask _ broken intact => Nat.succ (max (depth broken) (depth intact))

/-- Structural egg requirement, including unreachable branches. -/
def eggBound {d : Nat} {N : Fin d → Nat} : SmallTree N → Nat
  | .leaf _ => 0
  | .ask _ broken intact => max (Nat.succ (eggBound broken)) (eggBound intact)

/-- Return the guess reached on the given hidden point. -/
def eval {d : Nat} {N : Fin d → Nat} :
    SmallTree N → Point N → Point N
  | .leaf guess, _ => guess
  | .ask query broken intact, hidden =>
      if dropOutcome query hidden = 0 then
        eval broken hidden
      else
        eval intact hidden

/-- Compose searches; the continuation receives the preceding break count. -/
def andThen {d : Nat} {N : Fin d → Nat} :
    SmallTree N → (Nat → Point N → SmallTree N) → SmallTree N
  | .leaf guess, next => next 0 guess
  | .ask query broken intact, next =>
      .ask query
        (andThen broken (fun used guess => next (used + 1) guess))
        (andThen intact next)

/-- Attach resource indices to every node, allowing early stopping. -/
def compile {d : Nat} {N : Fin d → Nat} :
    (tree : SmallTree N) → (eggs drops : Nat) →
      eggBound tree ≤ eggs → depth tree ≤ drops →
      EggStrategy N eggs drops
  | .leaf guess, _, _, _, _ => .stop guess
  | .ask _ broken _, 0, _, he, _ =>
      False.elim
        (Nat.not_succ_le_zero _
          ((Nat.le_max_left _ _).trans he))
  | .ask _ _ _, Nat.succ _, 0, _, hd =>
      False.elim (Nat.not_succ_le_zero _ hd)
  | .ask query broken intact, Nat.succ eggs, Nat.succ drops, he, hd =>
      .drop query
        (compile broken eggs drops
          (Nat.le_of_succ_le_succ
            ((Nat.le_max_left _ _).trans he))
          ((Nat.le_max_left _ _).trans
            (Nat.le_of_succ_le_succ hd)))
        (compile intact (Nat.succ eggs) drops
          ((Nat.le_max_right _ _).trans he)
          ((Nat.le_max_right _ _).trans
            (Nat.le_of_succ_le_succ hd)))

/-- Attaching the budget indices preserves every terminal guess. -/
theorem prediction_compile {d : Nat} {N : Fin d → Nat}
    (tree : SmallTree N) :
    ∀ (eggs drops : Nat)
      (he : eggBound tree ≤ eggs) (hd : depth tree ≤ drops)
      (hidden : Point N),
      prediction (compile tree eggs drops he hd) hidden = eval tree hidden := by
  induction tree with
  | leaf guess =>
      intro eggs drops he hd hidden
      rfl
  | ask query broken intact broken_ih intact_ih =>
      intro eggs drops he hd hidden
      cases eggs with
      | zero =>
          exact
            (Nat.not_succ_le_zero _
              ((Nat.le_max_left _ _).trans he)).elim
      | succ eggs =>
          cases drops with
          | zero =>
              exact (Nat.not_succ_le_zero _ hd).elim
          | succ drops =>
              simp only [compile, prediction, eval, broken_ih, intact_ih]

variable {d : Nat} {N : Fin d → Nat}

/-- A structural leaf with its exact label, break count, and drop count. -/
inductive Terminal : SmallTree N → Nat → Nat → Point N → Prop where
  | leaf (guess : Point N) :
      Terminal (.leaf guess) 0 0 guess
  | broken (query : Query N) (left right : SmallTree N)
      (used spent : Nat) (guess : Point N) :
      Terminal left used spent guess →
      Terminal (.ask query left right) (used + 1) (spent + 1) guess
  | intact (query : Query N) (left right : SmallTree N)
      (used spent : Nat) (guess : Point N) :
      Terminal right used spent guess →
      Terminal (.ask query left right) used (spent + 1) guess

/-- Breaks observed during execution of the first tree. -/
def breakCount : SmallTree N → Point N → Nat
  | .leaf _, _ => 0
  | .ask query broken intact, hidden =>
      if dropOutcome query hidden = 0 then
        breakCount broken hidden + 1
      else
        breakCount intact hidden

/-- Substitution preserves the exact first-phase prediction as suffix input. -/
private theorem eval_andThen (tree : SmallTree N) :
    ∀ (next : Nat → Point N → SmallTree N) (hidden : Point N),
      eval (andThen tree next) hidden =
        eval (next (breakCount tree hidden) (eval tree hidden)) hidden := by
  induction tree with
  | leaf guess =>
      intro next hidden
      rfl
  | ask query broken intact broken_ih intact_ih =>
      intro next hidden
      by_cases h : dropOutcome query hidden = 0
      · simpa only [andThen, eval, breakCount, if_pos h] using
          broken_ih (fun used guess => next (used + 1) guess) hidden
      · simpa only [andThen, eval, breakCount, if_neg h] using
          intact_ih next hidden

/-- Prefix accounting for substitution. Bounds cover all structural leaves,
including branches unreachable by any hidden point. -/
private theorem andThen_bounds_from (tree : SmallTree N) :
    ∀ (next : Nat → Point N → SmallTree N)
      (eggs drops used spent : Nat),
      (∀ (b t : Nat) (guess : Point N),
        Terminal tree b t guess →
          used + b + eggBound (next b guess) ≤ eggs ∧
          spent + t + depth (next b guess) ≤ drops) →
      used + eggBound (andThen tree next) ≤ eggs ∧
        spent + depth (andThen tree next) ≤ drops := by
  induction tree with
  | leaf guess =>
      intro next eggs drops used spent budget
      simpa only [andThen, Nat.add_zero] using
        budget 0 0 guess (Terminal.leaf guess)
  | ask query broken intact broken_ih intact_ih =>
      intro next eggs drops used spent budget
      obtain ⟨broken_eggs, broken_drops⟩ :=
        broken_ih (fun b guess => next (b + 1) guess)
          eggs drops (used + 1) (spent + 1) (by
            intro b t guess terminal
            have h := budget (b + 1) (t + 1) guess
              (Terminal.broken query broken intact b t guess terminal)
            simpa only [Nat.add_assoc, Nat.add_comm,
              Nat.add_left_comm] using h)
      obtain ⟨intact_eggs, intact_drops⟩ :=
        intact_ih next eggs drops used (spent + 1) (by
          intro b t guess terminal
          have h := budget b (t + 1) guess
            (Terminal.intact query broken intact b t guess terminal)
          simpa only [Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using h)
      simp only [andThen, eggBound, depth]
      constructor <;> omega

/-- Each path cost plus the corresponding continuation cost is bounded
by the two maxima of the substituted tree. -/
private theorem path_bounds {tree : SmallTree N} {b t : Nat} {x : Point N}
    (path : Terminal tree b t x) (next : Nat → Point N → SmallTree N) :
    b + eggBound (next b x) ≤ eggBound (andThen tree next) ∧
    t + depth (next b x) ≤ depth (andThen tree next) := by
  induction path generalizing next with
  | leaf guess => simp [andThen]
  | broken query left right used spent guess _ ih =>
      obtain ⟨he, hd⟩ := ih (fun u y => next (u + 1) y)
      simp only [andThen, eggBound, depth]
      omega
  | intact query left right used spent guess _ ih =>
      obtain ⟨he, hd⟩ := ih next
      simp only [andThen, eggBound, depth]
      omega

/-- Test the two budgets at each prefix leaf, including those never
reached by a hidden point. The maxima need not occur on the same path. -/
theorem andThen_bounds_iff
    (tree : SmallTree N) (next : Nat → Point N → SmallTree N)
    (eggs drops : Nat) :
    eggBound (andThen tree next) ≤ eggs ∧ depth (andThen tree next) ≤ drops ↔
      ∀ (used spent : Nat) (guess : Point N),
        Terminal tree used spent guess →
          used + eggBound (next used guess) ≤ eggs ∧
          spent + depth (next used guess) ≤ drops := by
  constructor
  · rintro ⟨he, hd⟩ used spent guess path
    obtain ⟨he', hd'⟩ := path_bounds path next
    exact ⟨he'.trans he, hd'.trans hd⟩
  · intro budget
    simpa only [Nat.zero_add] using
      andThen_bounds_from tree next eggs drops 0 0
        (by simpa only [Nat.zero_add] using budget)

/-- The suffix receives exactly the break count and guess of the prefix.
It is evaluated on the original hidden point. -/
theorem prediction_compileAndThen
    (tree : SmallTree N) (next : Nat → Point N → SmallTree N)
    (eggs drops : Nat)
    (he : eggBound (andThen tree next) ≤ eggs)
    (hd : depth (andThen tree next) ≤ drops)
    (hidden : Point N) :
    prediction (compile (andThen tree next) eggs drops he hd) hidden =
      eval (next (breakCount tree hidden) (eval tree hidden)) hidden := by
  rw [prediction_compile, eval_andThen]

end SmallTree
end D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
