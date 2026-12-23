/- GID: D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: none
   digest: The literal bounded inversion sequences avoid the order type 110. -/

import Mathlib.Data.List.Basic

/-! The literal bounded inversion sequences avoid the order type 110. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110

open scoped List

/-- One-based inversion bound, starting at position i. -/
def Bounded : Nat → List Nat → Prop
  | _, [] => True
  | i, a :: xs => a < i ∧ Bounded (i + 1) xs

/-- An occurrence of 110 is an ordered subsequence a,a,b with b < a. -/
def Avoids (xs : List Nat) : Prop :=
  ∀ a b : Nat, b < a → ¬ [a, a, b] <+ xs

def Valid (xs : List Nat) : Prop := Bounded 1 xs ∧ Avoids xs

abbrev Sequences (n : Nat) := {xs : List Nat // Valid xs ∧ xs.length = n}

def collapse (xs : List Nat) : List Nat := xs.map Nat.pred
def low (xs : List Nat) : List Nat := xs.filter (· ≤ 1)

theorem bounded_head_zero {a : Nat} {xs : List Nat} (h : Bounded 1 (a :: xs)) :
    a = 0 := by
  have := h.1
  omega

private theorem bounded_collapse {i : Nat} (hi : 0 < i) (xs : List Nat) :
    Bounded (i + 1) xs ↔ Bounded i (collapse xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    change (a < i + 1 ∧ Bounded (i + 1 + 1) xs) ↔
      (a.pred < i ∧ Bounded (i + 1) (collapse xs))
    rw [ih (by omega : 0 < i + 1)]
    exact and_congr (by simp only [Nat.pred_eq_sub_one]; omega) Iff.rfl

private theorem avoids_zero_cons (xs : List Nat) : Avoids (0 :: xs) ↔ Avoids xs := by
  constructor
  · intro h a b hab hs
    exact h a b hab (hs.cons 0)
  · intro h a b hab hs
    rcases List.cons_sublist_cons'.mp hs with hs | ⟨ha, _⟩
    · exact h a b hab hs
    · omega

private theorem avoids_collapse (xs : List Nat) :
    Avoids xs ↔ Avoids (collapse xs) ∧ ¬ [1, 1, 0] <+ xs := by
  constructor
  · intro h
    refine ⟨?_, h 1 0 (by decide)⟩
    intro a b hab hs
    obtain ⟨ys, hsub, hy⟩ := List.sublist_map_iff.mp hs
    obtain ⟨p, q, r, rfl⟩ : ∃ p q r, ys = [p, q, r] := by
      cases ys with
      | nil => simp at hy
      | cons p ys =>
        cases ys with
        | nil => simp at hy
        | cons q ys =>
          cases ys with
          | nil => simp at hy
          | cons r ys =>
            have : ys = [] := (by simpa using hy : a = p - 1 ∧ a = q - 1 ∧ b = r - 1 ∧ ys = []).2.2.2
            exact ⟨p, q, r, by rw [this]⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hy
    obtain ⟨hp, hq, hr⟩ := hy
    simp only [Nat.pred_eq_sub_one] at hp hq hr
    have hpq : p = q := by omega
    have hrp : r < p := by omega
    subst q
    exact h p r hrp hsub
  · rintro ⟨h, h110⟩ a b hab hs
    by_cases ha : a = 1
    · have hb : b = 0 := by omega
      exact h110 (by simpa [ha, hb] using hs)
    · have hba : b.pred < a.pred := by simp only [Nat.pred_eq_sub_one]; omega
      exact h a.pred b.pred hba (hs.map _)

private theorem sublist_low_iff {ys xs : List Nat} (hy : ∀ a ∈ ys, a ≤ 1) :
    ys <+ low xs ↔ ys <+ xs := by
  constructor
  · exact fun h => h.trans List.filter_sublist
  · intro h
    have hh := h.filter (· ≤ 1)
    have hy' : ys.filter (fun a => decide (a ≤ 1)) = ys := by
      apply List.filter_eq_self.mpr
      simpa using hy
    rwa [hy'] at hh

theorem valid_cons_iff {a : Nat} {xs : List Nat} :
    Valid (a :: xs) ↔ a = 0 ∧ Valid (collapse xs) ∧ ¬ [1, 1, 0] <+ low xs := by
  have hb := bounded_collapse (by decide : 0 < 1) xs
  have hl : [1, 1, 0] <+ low xs ↔ [1, 1, 0] <+ xs :=
    sublist_low_iff (by simp)
  unfold Valid
  change ( (a < 1 ∧ Bounded 2 xs) ∧ Avoids (a :: xs)) ↔ _
  rw [show (a < 1) ↔ a = 0 by omega, hb, hl]
  constructor
  · rintro ⟨⟨rfl, hb⟩, ha⟩
    exact ⟨rfl, ⟨hb, (avoids_collapse xs).mp ((avoids_zero_cons xs).mp ha) |>.1⟩,
      (avoids_collapse xs).mp ((avoids_zero_cons xs).mp ha) |>.2⟩
  · rintro ⟨rfl, ⟨hb, ha⟩, hp⟩
    exact ⟨⟨rfl, hb⟩, (avoids_zero_cons xs).mpr ((avoids_collapse xs).mpr ⟨ha, hp⟩)⟩

end D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110
