/- GID: D5/S3/Observer/Budget/EggRefinement
   generality: I
   mirror-B: D5/B/S3/Observer/Budget/EggRefinement
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recover both digits on each axis and account for the two adaptive search budgets. -/

import D5.S3.Observer.Budget.EggTree
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

/-!
# Adaptive threshold search on a product of grids

Scale the first search and translate each selected continuation.
Both stages use only the original one-bit response. The choices for
the second search may depend on the first guess and the break count.

The motivating split into two and three coordinates comes from
the-omega-institute/trureturing-research#525. The general question and
statement are recorded in the-omega-institute/trureturing#48504.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
namespace EggRefinement

open SmallTree

variable {d : Nat} {N M : Fin d → Nat}

/-- The coarse and residual digits can have different radices on each axis. -/
def pack (x : Point N) (y : Point M) : Point (fun i => N i * M i) :=
  fun i => finProdFinEquiv (x i, y i)

/-- A coarse cut lies on the boundary of two adjacent blocks. -/
def scale (M : Fin d → Nat) (q : Query N) : Query (fun i => N i * M i) :=
  fun i => ⟨(q i).val * M i,
    Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (q i).isLt))⟩

/-- A residual cut is translated by the lower corner of the selected block. -/
def shift (x : Point N) (q : Query M) : Query (fun i => N i * M i) :=
  fun i => ⟨(x i).val * M i + (q i).val, Nat.lt_succ_of_le (by
    have h := Nat.mul_le_mul_right (M i) (Nat.succ_le_of_lt (x i).isLt)
    rw [Nat.succ_mul] at h
    exact (Nat.add_le_add_left (Nat.le_of_lt_succ (q i).isLt) _).trans h)⟩

/-- Embed a search in a single block, translating its guesses as well. -/
def embed (x : Point N) : SmallTree M → SmallTree (fun i => N i * M i)
  | .leaf y => .leaf (pack x y)
  | .ask q l r => .ask (shift x q) (embed x l) (embed x r)

/-- Search a product grid using only one-bit outcomes.
The residual search sees the actual break count and the coarse guess. -/
def compose : SmallTree N → (Nat → Point N → SmallTree M) →
    SmallTree (fun i => N i * M i)
  | .leaf x, next => embed x (next 0 x)
  | .ask q l r, next => .ask (scale M q)
      (compose l (fun b => next (b + 1))) (compose r next)

/-- Copy the branching shape onto the coarse grid solely for cost accounting.
The zero queries and constant guesses never enter the executed strategy. -/
private def shape (x : Point N) : SmallTree M → SmallTree N
  | .leaf _ => .leaf x
  | .ask _ l r => .ask (fun _ => ⟨0, Nat.zero_lt_succ _⟩) (shape x l) (shape x r)

private theorem cost_shape (x : Point N) (t : SmallTree M) :
    eggBound (shape x t) = eggBound t ∧ depth (shape x t) = depth t ∧
      eggBound (embed x t) = eggBound t ∧ depth (embed x t) = depth t := by
  induction t with
  | leaf => exact ⟨rfl, rfl, rfl, rfl⟩
  | ask q l r il ir =>
      simp only [shape, embed, eggBound, depth, il.1, il.2.1, il.2.2.1, il.2.2.2,
        ir.1, ir.2.1, ir.2.2.1, ir.2.2.2, and_self]

/-- Compare branching costs with ordinary substitution on the first grid. -/
private theorem cost_compose (tree : SmallTree N)
    (next : Nat → Point N → SmallTree M) :
    eggBound (compose tree next) =
        eggBound (andThen tree (fun b x => shape x (next b x))) ∧
      depth (compose tree next) =
        depth (andThen tree (fun b x => shape x (next b x))) := by
  induction tree generalizing next with
  | leaf x =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := cost_shape x (next 0 x)
      exact ⟨h₃.trans h₁.symm, h₄.trans h₂.symm⟩
  | ask q l r il ir =>
      obtain ⟨a, b⟩ := il (fun u => next (u + 1))
      obtain ⟨c, e⟩ := ir next
      simp only [compose, andThen, eggBound, depth, a, b, c, e, and_self]

/-- Both resources must fit on every structural branch of the coarse search. -/
theorem compose_bounds_iff
    (tree : SmallTree N) (next : Nat → Point N → SmallTree M)
    (eggs drops : Nat) :
    eggBound (compose tree next) ≤ eggs ∧ depth (compose tree next) ≤ drops ↔
      ∀ (used spent : Nat) (guess : Point N),
        Terminal tree used spent guess →
          used + eggBound (next used guess) ≤ eggs ∧
          spent + depth (next used guess) ≤ drops := by
  obtain ⟨he, hd⟩ := cost_compose tree next
  rw [he, hd, andThen_bounds_iff]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro t
  apply forall_congr'
  intro x
  rw [(cost_shape x (next b x)).1, (cost_shape x (next b x)).2.1]

private theorem scale_outcome (q : Query N) (x : Point N) (y : Point M) :
    dropOutcome (scale M q) (pack x y) = dropOutcome q x := by
  have cuts : (∀ i, (scale M q i).val ≤ (pack x y i).val) ↔
      ∀ i, (q i).val ≤ (x i).val := by
    apply forall_congr'
    intro i
    change (q i).val * M i ≤ (y i).val + M i * (x i).val ↔ _
    rw [Nat.mul_comm (M i)]
    constructor
    · intro h
      by_contra hq
      have hmul := Nat.mul_le_mul_right (M i) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hq))
      rw [Nat.succ_mul] at hmul
      have := (y i).isLt
      omega
    · intro h
      have := Nat.mul_le_mul_right (M i) h
      omega
  simp only [dropOutcome, cuts]

private theorem shift_outcome (q : Query M) (x : Point N) (y : Point M) :
    dropOutcome (shift x q) (pack x y) = dropOutcome q y := by
  have cuts : (∀ i, (shift x q i).val ≤ (pack x y i).val) ↔
      ∀ i, (q i).val ≤ (y i).val := by
    apply forall_congr'
    intro i
    change (x i).val * M i + (q i).val ≤ (y i).val + M i * (x i).val ↔ _
    rw [Nat.mul_comm (M i)]
    omega
  simp only [dropOutcome, cuts]

private theorem eval_embed (x : Point N) (y : Point M) (t : SmallTree M) :
    eval (embed x t) (pack x y) = pack x (eval t y) := by
  induction t with
  | leaf => rfl
  | ask q l r il ir =>
      by_cases h : dropOutcome q y = 0 <;>
        simp only [embed, eval, shift_outcome, h, ↓reduceIte, il, ir]

/-- Even if the input lies outside the selected block, the final guess
still belongs to that block. A wrong coarse guess cannot be repaired. -/
private theorem coarse_of_embed (a x : Point N) (y : Point M)
    (t : SmallTree M) (ok : eval (embed a t) (pack x y) = pack x y) :
    a = x := by
  induction t with
  | leaf z =>
      change pack a z = pack x y at ok
      funext i
      have eq : (a i, z i) = (x i, y i) :=
        finProdFinEquiv.injective (congrFun ok i)
      have ha := congrArg Prod.fst eq
      exact ha
  | ask q l r il ir =>
      simp only [embed, eval] at ok
      split at ok
      · exact il ok
      · exact ir ok

private theorem eval_compose (tree : SmallTree N)
    (next : Nat → Point N → SmallTree M) (x : Point N) (y : Point M) :
    eval (compose tree next) (pack x y) =
      eval (embed (eval tree x) (next (breakCount tree x) (eval tree x)))
        (pack x y) := by
  induction tree generalizing next with
  | leaf => rfl
  | ask q l r il ir =>
      by_cases h : dropOutcome q x = 0
      · simpa only [compose, eval, breakCount, scale_outcome, h, ↓reduceIte] using
          il (fun u => next (u + 1))
      · simpa only [compose, eval, breakCount, scale_outcome, h, ↓reduceIte] using
          ir next

/-- Recovery on the full grid is equivalent to recovering both digits.
Only residual searches reached on actual inputs must be correct. -/
theorem correct_compose_iff
    (tree : SmallTree N) (next : Nat → Point N → SmallTree M)
    (eggs drops : Nat)
    (he : eggBound (compose tree next) ≤ eggs)
    (hd : depth (compose tree next) ≤ drops) :
    Correct (compile (compose tree next) eggs drops he hd) ↔
      ∀ (x : Point N) (y : Point M),
        eval tree x = x ∧ eval (next (breakCount tree x) x) y = y := by
  constructor
  · intro correct x y
    have h := correct (pack x y)
    rw [prediction_compile, eval_compose] at h
    have hx := coarse_of_embed _ _ _ _ h
    rw [hx, eval_embed] at h
    refine ⟨hx, ?_⟩
    funext i
    have eq : (x i, eval (next (breakCount tree x) x) y i) = (x i, y i) :=
      finProdFinEquiv.injective (congrFun h i)
    have hs := congrArg Prod.snd eq
    exact hs
  · intro solves hidden
    let x : Point N := fun i => (finProdFinEquiv.symm (hidden i)).1
    let y : Point M := fun i => (finProdFinEquiv.symm (hidden i)).2
    have hp : pack x y = hidden := by
      funext i
      exact finProdFinEquiv.apply_symm_apply (hidden i)
    obtain ⟨hx, hy⟩ := solves x y
    rw [prediction_compile, ← hp, eval_compose, hx, eval_embed, hy]

end EggRefinement
end D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
