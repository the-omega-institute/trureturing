/- GID: D5/S3/Combinatorics/CleanHandshake/Model
   generality: G
   mirror-B: D5/B/S3/Combinatorics/CleanHandshake/Model
   mirror-E: none(waiver:no-independent-evidence-module)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Basic]
   utility: none
   digest: Finite clean handshake schedules with exact side label updates and a used-glove cost. -/


import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Union
import Mathlib.Order.Monotone.Basic

/-! Exact finite schedules, contamination transitions, cleanliness, and used-glove cost. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.CleanHandshake

open SimpleGraph

variable {P A : Type*}

/-- A physical glove and a choice of one of its two sides. -/
abbrev Side (A : Type*) := A × Bool

/-- The opposite side of the same glove. -/
def flip (a : Side A) : Side A := (a.1, !a.2)

@[simp] theorem flip_flip (a : Side A) : flip (flip a) = a := by
  cases a with
  | mk g b => cases b <;> rfl

@[simp] theorem flip_ne (a : Side A) : flip a ≠ a := by
  rcases a with ⟨g, b⟩
  intro h
  have hb := congrArg Prod.snd h
  cases b <;> cases hb

/-- A move records the inside side for each worn glove. A two-sided choice in
Definition 1 requires distinct oriented sides. -/
inductive Move (P A : Type*)
  | one (x y : P) (a : Side A)
  | two (x y : P) (a b : Side A) (distinct : a ≠ b)

namespace Move

/-- The unordered pair covered by the move. -/
def edge : Move P A → Sym2 P
  | .one x y _ | .two x y _ _ _ => s(x, y)

/-- A direct contact occurs between a player and their adjacent glove side. -/
def touches : Move P A → Side A → P → Prop
  | .one x y a, s, p => (s = a ∧ p = x) ∨ (s = flip a ∧ p = y)
  | .two x y a b _, s, p => (s = a ∧ p = x) ∨ (s = b ∧ p = y)

/-- The physical gloves appearing in a move. -/
noncomputable def gloves (move : Move P A) : Finset A := by
  classical
  exact match move with
  | .one _ _ a => {a.1}
  | .two _ _ a b _ => {a.1, b.1}

theorem mem_gloves_iff (move : Move P A) (g : A) :
    g ∈ move.gloves ↔ ∃ (s : Side A) (p : P), s.1 = g ∧ move.touches s p := by
  classical
  cases move with
  | one x y a =>
    simp only [gloves, Finset.mem_singleton, touches]
    constructor
    · rintro rfl
      exact ⟨a, x, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨s, p, hs, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact hs.symm
  | two x y a b hab =>
    simp only [gloves, Finset.mem_insert, Finset.mem_singleton, touches]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨a, x, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, y, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨s, p, hs, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact Or.inl hs.symm
      · exact Or.inr hs.symm

/-- Each direct contact sees only the touching player's own label, if any. -/
def Clean (move : Move P A) (before : Side A → Set P) : Prop :=
  ∀ s p, move.touches s p → before s ⊆ {p}

/-- Simultaneous equations for one step of Definition 1. The two outside-side
equations both apply if an outside side is also a direct contact side. -/
def Transition : Move P A → (Side A → Set P) → (Side A → Set P) → Prop
  | .one x y a, before, after =>
    after a = before a ∪ {x} ∧
    after (flip a) = before (flip a) ∪ {y} ∧
    (∀ s, s ≠ a → s ≠ flip a → after s = before s)
  | .two x y a b _, before, after =>
    after a = before a ∪ {x} ∧
    after b = before b ∪ {y} ∧
    after (flip a) = before (flip a) ∪ before (flip b) ∧
    after (flip b) = before (flip a) ∪ before (flip b) ∧
    (∀ s, s ≠ a → s ≠ b → s ≠ flip a → s ≠ flip b → after s = before s)

theorem Transition.subset {move : Move P A} {before after : Side A → Set P}
    (h : move.Transition before after) (s : Side A) : before s ⊆ after s := by
  cases move with
  | one x y a =>
    rcases h with ⟨ha, hb, hrest⟩
    by_cases hsa : s = a
    · rw [hsa, ha]
      exact Set.subset_union_left
    by_cases hsb : s = flip a
    · rw [hsb, hb]
      exact Set.subset_union_left
    rw [hrest s hsa hsb]
  | two x y a b hab =>
    rcases h with ⟨ha, hb, hfa, hfb, hrest⟩
    by_cases hsa : s = a
    · rw [hsa, ha]
      exact Set.subset_union_left
    by_cases hsb : s = b
    · rw [hsb, hb]
      exact Set.subset_union_left
    by_cases hsfa : s = flip a
    · rw [hsfa, hfa]
      exact Set.subset_union_left
    by_cases hsfb : s = flip b
    · rw [hsfb, hfb]
      exact Set.subset_union_right
    rw [hrest s hsa hsb hsfa hsfb]

theorem Transition.mem_of_touches {move : Move P A} {before after : Side A → Set P}
    (h : move.Transition before after) {s : Side A} {p : P} (ht : move.touches s p) :
    p ∈ after s := by
  cases move with
  | one x y a =>
    rcases h with ⟨ha, hb, _⟩
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ha]; exact Or.inr rfl
    · rw [hb]; exact Or.inr rfl
  | two x y a b hab =>
    rcases h with ⟨ha, hb, _⟩
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ha]; exact Or.inr rfl
    · rw [hb]; exact Or.inr rfl

end Move

/-- A Definition 1 schedule has exactly one time slot per prescribed edge
and covers each edge with one of its two possible endpoint orders. -/
structure Schedule (H : SimpleGraph P) [Fintype H.edgeSet] (A : Type*) where
  move : Fin (Fintype.card H.edgeSet) → Move P A
  covers : ∀ e : H.edgeSet, ∃! i, (move i).edge = e.val

namespace Schedule

variable {H : SimpleGraph P} [Fintype H.edgeSet]

/-- The initial empty state, exact step equations and local cleanliness at every time. -/
structure CleanTrace (S : Schedule H A) where
  labels : Fin (Fintype.card H.edgeSet + 1) → Side A → Set P
  initial : labels 0 = fun _ => ∅
  step : ∀ i, (S.move i).Transition (labels i.castSucc) (labels i.succ)
  clean : ∀ i, (S.move i).Clean (labels i.castSucc)

/-- The cost counts each physical glove used by the schedule once. -/
noncomputable def used (S : Schedule H A) : Finset A := by
  classical
  exact Finset.univ.biUnion (fun i => (S.move i).gloves)

/-- The number of used gloves. -/
noncomputable def cost (S : Schedule H A) : ℕ := S.used.card

theorem mem_used_iff (S : Schedule H A) (g : A) :
    g ∈ S.used ↔ ∃ i s p, s.1 = g ∧ (S.move i).touches s p := by
  classical
  simp [used, Move.mem_gloves_iff]

theorem CleanTrace.monotone {S : Schedule H A} (T : S.CleanTrace) (s : Side A) :
    Monotone (fun i => T.labels i s) :=
  Fin.monotone_iff_le_succ.2 (fun i => (T.step i).subset s)

theorem CleanTrace.touch_unique {S : Schedule H A} (T : S.CleanTrace) {s : Side A}
    {i j : Fin (Fintype.card H.edgeSet)} {x y : P}
    (hx : (S.move i).touches s x) (hy : (S.move j).touches s y) : x = y := by
  have precedes (i j : Fin (Fintype.card H.edgeSet)) (hij : i < j) (x y : P)
      (hx : (S.move i).touches s x) (hy : (S.move j).touches s y) : x = y := by
    have ht : i.succ ≤ j.castSucc := by simpa [Fin.le_def] using hij
    exact T.clean j s y hy (T.monotone s ht ((T.step i).mem_of_touches hx))
  rcases lt_trichotomy i j with h | rfl | h
  · exact precedes i j h x y hx hy
  · cases hi : S.move i with
    | one x y a =>
      rw [hi, Move.touches] at hx hy
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hy with ⟨he, rfl⟩ | ⟨he, rfl⟩
      · rfl
      · exact ((flip_ne _) he.symm).elim
      · exact ((flip_ne _) he).elim
      · rfl
    | two a b t u htu =>
      rw [hi, Move.touches] at hx hy
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hy with ⟨he, rfl⟩ | ⟨he, rfl⟩
      · rfl
      · exact (htu he).elim
      · exact (htu he.symm).elim
      · rfl
  · exact (precedes j i h y x hy hx).symm

end Schedule

end D5.S3.Combinatorics.CleanHandshake
