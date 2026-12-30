/- GID: D5/S3/Combinatorics/Probability/SparseChannelMarginalSplit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/SparseChannelMarginalSplit
   mirror-E: none(waiver:exact-categorical-multichannel-incidence)
   anchors: []
   utility: none
   digest: Sparse active categorical slots preserve pooled signed marginals including defaults. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.SparseChannelMarginalSplit

variable {I P C : Type*} [Fintype I] [Fintype P] [DecidableEq P] [DecidableEq C]

def push {Q : Type*} [DecidableEq Q] (f : I → Q) (x : I → ℤ) (a : Q) : ℤ :=
  ∑ i, if f i = a then x i else 0

def readSlot (owner : P → C) (c : C) : Option P → Option P
  | none => none
  | some a => if owner a = c then some a else none

omit [Fintype P] [DecidableEq P] in
theorem readSlot_some (owner : P → C) (c : C) (p : Option P) (a : P) :
    readSlot owner c p = some a ↔ p = some a ∧ owner a = c := by
  rcases p with _|b
  · simp [readSlot]
  · by_cases h : owner b = c
    · simp [readSlot,h]
      rintro rfl
      exact h
    · simp [readSlot,h]
      intro h' ha
      exact h (h' ▸ ha)

omit [Fintype P] in
theorem marginal_active (owner : P → C) (f : I → Option P)
    (x : I → ℤ) (c : C) (a : P) :
    push (readSlot owner c ∘ f) x (some a) =
      if owner a = c then push f x (some a) else 0 := by
  unfold push
  simp only [Function.comp_apply,readSlot_some]
  by_cases h : owner a = c <;> simp [h]

theorem push_total {Q : Type*} [Fintype Q] [DecidableEq Q] (f : I → Q) (x : I → ℤ) :
    (∑ a, push f x a) = ∑ i, x i := by
  classical
  unfold push
  rw [Finset.sum_comm]
  simp

theorem none_from_total (f : I → Option P) (x y : I → ℤ)
    (h : (∑ i, x i) = ∑ i, y i)
    (hs : ∀ a : P, push f x (some a) = push f y (some a)) :
    push f x none = push f y none := by
  have H := (push_total f x).trans (h.trans (push_total f y).symm)
  rw [Fintype.sum_option,Fintype.sum_option] at H
  simp_rw [hs] at H
  exact add_right_cancel H

/-- Sparse channels split a pooled label without losing the integral marginal kernel,
including all baseline values. Each nondefault label is assigned to its owner. -/
theorem split_marginal_iff (owner : P → C) (f : I → Option P) (x y : I → ℤ)
    (h : (∑ i, x i) = ∑ i, y i) :
    (∀ c a, push (readSlot owner c ∘ f) x a = push (readSlot owner c ∘ f) y a) ↔
    ∀ a, push f x a = push f y a := by
  constructor
  · intro hc
    have hs (a : P) : push f x (some a) = push f y (some a) := by
      have H := hc (owner a) (some a)
      simpa [marginal_active] using H
    intro a
    cases a with
    | none => exact none_from_total f x y h hs
    | some a => exact hs a
  · intro hf c
    have hs (a : P) : push (readSlot owner c ∘ f) x (some a) =
        push (readSlot owner c ∘ f) y (some a) := by
      rw [marginal_active,marginal_active,hf]
    intro a
    cases a with
    | none => exact none_from_total _ x y h hs
    | some a => exact hs a

end D5.S3.Combinatorics.Probability.SparseChannelMarginalSplit
