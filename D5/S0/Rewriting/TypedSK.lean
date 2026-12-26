/- GID: D5/S0/Rewriting/TypedSK
   generality: G
   mirror-B: D5/B/S0/Rewriting/TypedSK
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/Rewriting/TypedSK.erasure_boundary; instance=D5/S0/Rewriting/TypedSK.closedIdentity
   digest: Checking annotated SK terms realizes implication proofs and preserves types under contextual contraction. -/

import Init.Data.List.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Rewriting.TypedSK

/-- Atomic propositions have distinct natural number names. -/
inductive Ty where
  | atom (name : Nat)
  | arr (domain codomain : Ty)
  deriving DecidableEq

/-- A variable is a zero-based position in the assumption list. -/
inductive Term where
  | var (i : Nat)
  | k (a b : Ty)
  | s (a b c : Ty)
  | app (f x : Term)

open Ty Term

/-- A failing lookup, non-function or mismatched argument rejects the term. -/
def infer (Γ : List Ty) : Term → Option Ty
  | var i => Γ[i]?
  | k a b => some (arr a (arr b a))
  | s a b c => some (arr (arr a (arr b c)) (arr (arr a b) (arr a c)))
  | app f x =>
    match infer Γ f, infer Γ x with
    | some (arr a b), some c => if a = c then some b else none
    | _, _ => none

/-- Declarative typing, with one instance of each schema per annotation. -/
inductive HasType (Γ : List Ty) : Term → Ty → Prop where
  | var {i a} : Γ[i]? = some a → HasType Γ (.var i) a
  | k (a b) : HasType Γ (.k a b) (arr a (arr b a))
  | s (a b c) : HasType Γ (.s a b c) (arr (arr a (arr b c)) (arr (arr a b) (arr a c)))
  | app {f x a b} : HasType Γ f (arr a b) → HasType Γ x a → HasType Γ (.app f x) b

/-- Hilbert derivations carry formulas but no terms or variable positions. -/
inductive Derives (Γ : List Ty) : Ty → Prop where
  | hyp {a} : a ∈ Γ → Derives Γ a
  | k (a b) : Derives Γ (arr a (arr b a))
  | s (a b c) : Derives Γ (arr (arr a (arr b c)) (arr (arr a b) (arr a c)))
  | mp {a b} : Derives Γ (arr a b) → Derives Γ a → Derives Γ b

/-- One contraction, allowed on either side of any application. -/
inductive Step : Term → Term → Prop where
  | k {a b x y} : Step (app (app (.k a b) x) y) x
  | s {a b c f g x} : Step (app (app (app (.s a b c) f) g) x) (app (app f x) (app g x))
  | left {f f' x} : Step f f' → Step (app f x) (app f' x)
  | right {f x x'} : Step x x' → Step (app f x) (app f x')

/-- Erasure keeps the whole syntax tree, including variable indices. -/
inductive Raw where
  | var (i : Nat)
  | k
  | s
  | app (f x : Raw)

/-- Remove exactly the type labels on K and S. -/
def erase : Term → Raw
  | var i => .var i
  | k .. => .k
  | s .. => .s
  | app f x => .app (erase f) (erase x)

/-- The second K supplies a function from a to a → a. -/
def identity (a : Ty) : Term :=
  app (app (s a (arr a a) a) (k a (arr a a))) (k a a)

/-- A closed input for the identity check at the first atomic type. -/
def closedIdentity : Term := identity (atom 0)

/-- Successful inference and declarative typing agree at every type. -/
theorem infer_iff (Γ : List Ty) (t : Term) (a : Ty) :
    infer Γ t = some a ↔ HasType Γ t a := by
  constructor
  · induction t generalizing a with
    | var i => exact HasType.var
    | k b c =>
      intro h
      cases Option.some.inj h
      exact .k b c
    | s b c d =>
      intro h
      cases Option.some.inj h
      exact .s b c d
    | app f x ihf ihx =>
      intro h
      rw [infer] at h
      split at h
      · split at h
        · subst_vars
          cases Option.some.inj h
          exact .app (ihf _ ‹_›) (ihx _ ‹_›)
        · contradiction
      · contradiction
  · intro ht
    induction ht with
    | var h => exact h
    | k | s => rfl
    | app _ _ ihf ihx => simp [infer, ihf, ihx]

/-- A Hilbert proof exists exactly when an annotated term checks. -/
theorem derives_iff (Γ : List Ty) (a : Ty) :
    Derives Γ a ↔ ∃ t, infer Γ t = some a := by
  constructor
  · intro d
    induction d with
    | hyp h =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
      exact ⟨var i, hi⟩
    | k a b => exact ⟨k a b, rfl⟩
    | s a b c => exact ⟨s a b c, rfl⟩
    | mp _ _ ihf ihx =>
      obtain ⟨f, hf⟩ := ihf
      obtain ⟨x, hx⟩ := ihx
      exact ⟨app f x, by simp [infer, hf, hx]⟩
  · rintro ⟨t, ht⟩
    have typed := (infer_iff Γ t a).mp ht
    clear ht
    induction typed with
    | var h => exact .hyp (List.mem_iff_getElem?.mpr ⟨_, h⟩)
    | k a b => exact .k a b
    | s a b c => exact .s a b c
    | app _ _ ihf ihx => exact .mp ihf ihx

/-- Inverting the head typing determines all the intermediate arrow types. -/
private theorem step_typed {Γ : List Ty} {t u : Term} {a : Ty} (step : Step t u)
    (ht : HasType Γ t a) : HasType Γ u a := by
  induction step generalizing a with
  | k =>
    cases ht with
    | app hkx _ =>
      cases hkx with
      | app hk hx =>
        cases hk
        exact hx
  | s =>
    cases ht with
    | app hsfg hx =>
      cases hsfg with
      | app hsf hg =>
        cases hsf with
        | app hs hf =>
          cases hs
          exact .app (.app hf hx) (.app hg hx)
  | left _ ih =>
    cases ht with
    | app hf hx => exact .app (ih hf) hx
  | right _ ih =>
    cases ht with
    | app hf hx => exact .app hf (ih hx)

/-- Every allowed step preserves the exact successful answer. -/
theorem preservation (Γ : List Ty) (t u : Term) (a : Ty) :
    Step t u → infer Γ t = some a → infer Γ u = some a := by
  rw [infer_iff, infer_iff]
  exact step_typed

private theorem not_domain (a b : Ty) : a ≠ arr a b := by
  induction a generalizing b with
  | atom => intro h; cases h
  | arr d c ih _ => exact fun h => ih c (Ty.arr.inj h).1

/-- In particular, taking the same term twice always fails. -/
theorem same_type_application (Γ : List Ty) (f x : Term) :
    infer Γ f = infer Γ x → infer Γ (app f x) = none := by
  intro h
  rw [infer, h]
  cases infer Γ x with
  | none => rfl
  | some t =>
    cases t with
    | atom => rfl
    | arr a b => simp [not_domain]

/-- Erasing the annotations of SKK loses both the result type and acceptance. -/
theorem erasure_boundary.{w} (Γ : List Ty) (a : Ty) :
    infer Γ (identity a) = some (arr a a) ∧
    ∃ u v, (∀ (O : Sort w) (observe : Raw → O),
        observe (erase u) = observe (erase (identity a)) ∧
        observe (erase v) = observe (erase (identity a))) ∧
      infer Γ u = some (arr (arr a a) (arr a a)) ∧ arr a a ≠ arr (arr a a) (arr a a) ∧
      infer Γ v = none := by
  have hi (b : Ty) : infer Γ (identity b) = some (arr b b) := by
    simp [identity, infer]
  refine ⟨hi a, identity (arr a a), app (app (s a (arr a a) a) (k a (arr a a)))
    (k a (arr a a)), fun _ _ => ⟨rfl, rfl⟩, hi _, not_domain _ _, ?_⟩
  simp [infer, not_domain]

example : HasType [] closedIdentity (arr (atom 0) (atom 0)) :=
  (infer_iff [] closedIdentity _).mp rfl

example : infer [atom 0] (app (var 0) (var 0)) = none :=
  same_type_application _ _ _ rfl

example : infer [arr (atom 0) (atom 0), atom 1] (app (var 0) (var 1)) = none := rfl

end D5.S0.Rewriting.TypedSK
