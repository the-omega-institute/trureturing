/- GID: D5/S0/Rewriting/TypedSKNormalization
   generality: G
   mirror-B: D5/B/S0/Rewriting/TypedSKNormalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Leftmost outermost reduction normalizes every simply typed SK term. -/

import D5.S0.Rewriting.TypedSK

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Rewriting.TypedSK.Normalization

open Ty Term

private def rootStep (f x : Term) : Option Term :=
  match f with
  | app (k _ _) y => some y
  | app (app (s _ _ _) g) h => some (app (app g x) (app h x))
  | _ => none

/-- Try the root, then the function, then the argument, including under a variable head. -/
def step? : Term → Option Term
  | app f x =>
    match rootStep f x with
    | some u => some u
    | none =>
      match step? f with
      | some g => some (app g x)
      | none => (step? x).map (app f)
  | _ => none

private theorem root_sound (f x u : Term) :
    rootStep f x = some u → Step (app f x) u := by
  intro h
  unfold rootStep at h
  split at h
  · cases h
    exact .k
  · cases h
    exact .s
  · cases h

/-- Every selected successor is an allowed contextual contraction. -/
theorem step_sound (t u : Term) : step? t = some u → Step t u := by
  induction t generalizing u with
  | var | k | s => intro h; cases h
  | app f x ihf ihx =>
    intro h
    rw [step?] at h
    cases hr : rootStep f x with
    | some y =>
      rw [hr] at h
      exact root_sound f x u (hr.trans h)
    | none =>
      rw [hr] at h
      cases hf : step? f with
      | some g =>
        rw [hf] at h
        cases h
        exact .left (ihf g hf)
      | none =>
        rw [hf] at h
        cases hx : step? x with
        | some y =>
          rw [hx] at h
          cases h
          exact .right (ihx y hx)
        | none => rw [hx] at h; cases h

private theorem children_none {f x : Term} (h : step? (app f x) = none) :
    step? f = none ∧ step? x = none := by
  rw [step?] at h
  cases hr : rootStep f x with
  | some y => rw [hr] at h; cases h
  | none =>
    rw [hr] at h
    cases hf : step? f with
    | some g => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      cases hx : step? x with
      | some y => rw [hx] at h; cases h
      | none => exact ⟨rfl, rfl⟩

/-- A failed search excludes every redex, including those in arguments. -/
theorem step_none_iff (t : Term) : step? t = none ↔ ∀ u, ¬ Step t u := by
  constructor
  · intro h u e
    induction e with
    | k | s => cases h
    | left _ ih => exact ih (children_none h).1
    | right _ ih => exact ih (children_none h).2
  · intro h
    cases e : step? t with
    | none => rfl
    | some u => exact False.elim (h u (step_sound t u e))

/-- The selected contraction preserves the original type and context. -/
theorem step_preserves (Γ : List Ty) (t u : Term) (a : Ty) :
    step? t = some u → HasType Γ t a → HasType Γ u a := by
  intro e ht
  exact (infer_iff Γ u a).mp
    (preservation Γ t u a (step_sound t u e) ((infer_iff Γ t a).mpr ht))

/-- Perform exactly the requested number of steps, failing if a normal form occurs earlier. -/
def advance : Nat → Term → Option Term
  | 0, t => some t
  | n + 1, t =>
    match step? t with
    | none => none
    | some u => advance n u

private abbrev SN (t : Term) : Prop := Acc (fun u v => Step v u) t

/-- The test arguments range over raw annotated terms, independently of any context. -/
private def Red : Ty → Term → Prop
  | atom _ => SN
  | arr a b => fun t => ∀ x, Red a x → Red b (app t x)

private theorem red_step (a : Ty) {t u : Term} (ht : Red a t) (e : Step t u) :
    Red a u := by
  induction a generalizing t u with
  | atom => exact Acc.inv ht e
  | arr a b _ ih =>
    intro x hx
    exact ih (ht x hx) (.left e)

/-- These heads cannot create a root contraction by taking one more argument. -/
private inductive Neutral : Term → Prop where
  | var (i : Nat) : Neutral (.var i)
  | k (a b : Ty) (x y : Term) : Neutral (app (app (.k a b) x) y)
  | s (a b c : Ty) (f g x : Term) : Neutral (app (app (app (.s a b c) f) g) x)
  | app {t : Term} : Neutral t → (x : Term) → Neutral (.app t x)

private theorem neutral_step {t x u : Term} (ht : Neutral t) (e : Step (app t x) u) :
    (∃ f, Step t f ∧ u = app f x) ∨ (∃ y, Step x y ∧ u = app t y) := by
  cases e with
  | k =>
    cases ht with
    | app h _ => cases h
  | s =>
    cases ht with
    | app h _ =>
      cases h with
      | app h' _ => cases h'
  | left e => exact .inl ⟨_, e, rfl⟩
  | right e => exact .inr ⟨_, e, rfl⟩

private theorem sn_left {t : Term} (ht : SN t) : ∀ f x, t = app f x → SN f := by
  induction ht with
  | intro t _ ih =>
    intro f x e
    subst t
    exact Acc.intro f (fun g hg => ih (app g x) (.left hg) g x rfl)

/-- Simultaneously extract accessibility and introduce neutral terms at every type. -/
private theorem candidates (a : Ty) :
    (∀ t, Red a t → SN t) ∧
    (∀ t, Neutral t → (∀ u, Step t u → Red a u) → Red a t) := by
  induction a with
  | atom =>
    exact ⟨fun _ h => h, fun t _ h => Acc.intro t h⟩
  | arr a b ha hb =>
    constructor
    · intro t ht
      have v : Red a (.var 0) := ha.2 _ (.var 0) (by intro u e; cases e)
      exact sn_left (hb.1 _ (ht _ v)) t (.var 0) rfl
    · intro t ht successors x hx
      have ax := ha.1 x hx
      induction ax with
      | intro x _ ih =>
        apply hb.2 _ (.app ht x)
        intro u e
        rcases neutral_step ht e with ⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩
        · exact successors f hf x hx
        · exact ih y hy (red_step a hx hy)

private theorem red_k (a b : Ty) : Red (arr a (arr b a)) (k a b) := by
  intro x hx
  have ax := (candidates a).1 x hx
  induction ax with
  | intro x _ ihx =>
    intro y hy
    have ay := (candidates b).1 y hy
    induction ay with
    | intro y _ ihy =>
      apply (candidates a).2 _ (.k a b x y)
      intro u e
      cases e with
      | k => exact hx
      | left e =>
        cases e with
        | left e => cases e
        | right e => exact ihx _ e (red_step a hx e) y hy
      | right e => exact ihy _ e (red_step b hy e)

private theorem red_s (a b c : Ty) :
    Red (arr (arr a (arr b c)) (arr (arr a b) (arr a c))) (s a b c) := by
  intro f hf
  have af := (candidates (arr a (arr b c))).1 f hf
  induction af with
  | intro f _ ihf =>
    intro g hg
    have ag := (candidates (arr a b)).1 g hg
    induction ag with
    | intro g _ ihg =>
      intro x hx
      have ax := (candidates a).1 x hx
      induction ax with
      | intro x _ ihx =>
        apply (candidates c).2 _ (.s a b c f g x)
        intro u e
        cases e with
        | s => exact hf x hx (app g x) (hg x hx)
        | left e =>
          cases e with
          | left e =>
            cases e with
            | left e => cases e
            | right e => exact ihf _ e (red_step _ hf e) g hg x hx
          | right e => exact ihg _ e (red_step _ hg e) x hx
        | right e => exact ihx _ e (red_step a hx e)

private theorem typed_red {Γ : List Ty} {t : Term} {a : Ty} (ht : HasType Γ t a) :
    Red a t := by
  induction ht with
  | var _ => exact (candidates _).2 _ (.var _) (by intro u e; cases e)
  | k a b => exact red_k a b
  | s a b c => exact red_s a b c
  | app _ _ ihf ihx => exact ihf _ ihx

/-- Accessibility for the full contextual relation includes every strategy path. -/
theorem terminates (Γ : List Ty) (t : Term) (a : Ty) :
    HasType Γ t a → ∃ n u, advance n t = some u ∧ step? u = none ∧ HasType Γ u a := by
  intro ht
  have atTerm : SN t := (candidates a).1 t (typed_red ht)
  induction atTerm with
  | intro t _ ih =>
    cases e : step? t with
    | none => exact ⟨0, t, rfl, e, ht⟩
    | some u =>
      obtain ⟨n, v, path, stop, hv⟩ := ih u (step_sound t u e) (step_preserves Γ t u a e ht)
      exact ⟨n + 1, v, by rw [advance, e]; exact path, stop, hv⟩

-- Two redex positions are available. The left one is taken first.
example :
    let a := atom 0
    let v := var 0
    let f := var 1
    let r := app (identity a) v
    let r' := app (app (k a (arr a a)) v) (app (k a a) v)
    let t := app (app f r) r
    let u := app (app f v) v
    infer [a, arr a (arr a a)] t = some a ∧
      Step t (app (app f r) r') ∧ step? t = some (app (app f r') r) ∧
      advance 4 t = some u ∧ step? u = none :=
  ⟨rfl, .right .s, rfl, rfl, rfl⟩

-- An open head and a partially applied constant both admit argument reduction.
example :
    let a := atom 0
    let v := var 0
    let r := app (identity a) v
    let g := var 1
    let p := k a a
    infer [a, arr a a] (app g r) = some a ∧
      advance 2 (app g r) = some (app g v) ∧ step? (app g v) = none ∧
      infer [a] (app p r) = some (arr a a) ∧
      advance 2 (app p r) = some (app p v) ∧ step? (app p v) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The root K discards a reducible argument before visiting it.
example :
    let a := atom 0
    let v := var 0
    let r := app (identity a) v
    let t := app (app (k a a) v) r
    infer [a] t = some a ∧ step? t = some v ∧ step? v = none :=
  ⟨rfl, rfl, rfl⟩

-- The root S copies the argument before either of its two occurrences is reduced.
example :
    let a := atom 0
    let v := var 0
    let f := var 1
    let g := var 2
    let r := app (identity a) v
    let t := app (app (app (s a a a) f) g) r
    let u := app (app f v) (app g v)
    infer [a, arr a (arr a a), arr a a] t = some a ∧
      step? t = some (app (app f r) (app g r)) ∧
      advance 5 t = some u ∧ step? u = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end D5.S0.Rewriting.TypedSK.Normalization
