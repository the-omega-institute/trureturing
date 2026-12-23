/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/Streams
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/Streams
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.List.Basic, mathlib/module/Mathlib.Data.List.Rotate]
   utility: none
   digest: Legal root and slot words encode increasing ordered trees. -/

import Mathlib.Data.List.Basic
import Mathlib.Data.List.Rotate

/-! Legal root and slot words encode increasing ordered trees. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

structure Op where
  slot : Nat
  degree : Nat
  deriving DecidableEq, Repr

def F : Op := ⟨1, 0⟩
def B : Op := ⟨1, 1⟩

structure Word where
  root : Nat
  ops : List Op
  deriving Repr

abbrev Internal (a : Op) : Prop := 0 < a.degree

def Fits (w : Int) (a : Op) : Prop :=
  1 ≤ a.slot ∧ (a.slot : Int) ≤ w ∧ (a.degree = 0 → a.slot = 1)

/-- The number of active slots after replacing the chosen slot by its children. -/
def next (w : Int) (a : Op) : Int := w + (a.degree : Int) - 1

def width : Int → List Op → Int
  | w, [] => w
  | w, a :: as => width (next w a) as

def Trace : Int → List Op → Prop
  | _, [] => True
  | w, a :: as => Fits w a ∧ Trace (next w a) as

def Legal (x : Word) : Prop := Trace x.root x.ops ∧ width x.root x.ops = 0

/-- Slack at every internal step, in label order. -/
def slacks : Int → List Op → List Int
  | _, [] => []
  | w, a :: as =>
    if a.degree = 0 then slacks (next w a) as
    else (w - (a.slot : Int)) :: slacks (next w a) as

def leaves (as : List Op) := as.count F
def branches (as : List Op) := (as.filter (fun a => a.degree ≥ 2)).length
def unary (as : List Op) := as.count B

def C (s : Nat) (x : Word) : Nat :=
  (if 2 ≤ x.root ∨ (x.root = 1 ∧ s = 0) then 1 else 0) +
    branches x.ops + unary (x.ops.drop (s - 1))

def D (s : Nat) (x : Word) : Nat :=
  1 + branches x.ops + unary (x.ops.drop s)

@[simp] theorem width_append (w : Int) (xs ys : List Op) :
    width w (xs ++ ys) = width (width w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih => exact ih (next w a)

@[simp] theorem trace_append (w : Int) (xs ys : List Op) :
    Trace w (xs ++ ys) ↔ Trace w xs ∧ Trace (width w xs) ys := by
  induction xs generalizing w with
  | nil => simp [Trace, width]
  | cons a xs ih => simp [Trace, width, ih, and_assoc]

theorem width_shift (w r : Int) (xs : List Op) : width (w + r) xs = width w xs + r := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih =>
    simp only [width]
    rw [show next (w + r) a = next w a + r by simp [next]; omega, ih]

theorem trace_widen {w r : Int} {xs : List Op} (hr : 0 ≤ r) (h : Trace w xs) :
    Trace (w + r) xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨h₁, h₂, h₃⟩, ht⟩ := h
    refine ⟨⟨h₁, by omega, h₃⟩, ?_⟩
    rw [show next (w + r) a = next w a + r by simp [next]; omega]
    exact ih ht

@[simp] theorem width_leaves (w : Int) (n : Nat) :
    width w (List.replicate n F) = w - (n : Int) := by
  induction n generalizing w with
  | zero => simp [width]
  | succ n ih =>
    rw [List.replicate_succ, width, ih]
    change w + (0 : Int) - 1 - (n : Int) = w - (↑(n+1) : Int)
    omega

@[simp] theorem trace_leaves (w : Int) (n : Nat) :
    Trace w (List.replicate n F) ↔ n = 0 ∨ (n : Int) ≤ w := by
  induction n generalizing w with
  | zero => simp [Trace]
  | succ n ih =>
    rw [List.replicate_succ, Trace, ih]
    change (1 ≤ (1 : Nat) ∧ (1 : Int) ≤ w ∧ (0 = (0 : Nat) → 1 = (1 : Nat))) ∧
      (n = 0 ∨ (n : Int) ≤ w + 0 - 1) ↔ _
    omega

@[simp] theorem slacks_append (w : Int) (xs ys : List Op) :
    slacks w (xs ++ ys) = slacks w xs ++ slacks (width w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, slacks, width, ih]
    split <;> rfl

@[simp] theorem slacks_leaves (w : Int) (n : Nat) : slacks w (List.replicate n F) = [] := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, slacks]
    exact ih _

theorem slacks_shift (w r : Int) (xs : List Op) :
    slacks (w + r) xs = (slacks w xs).map (· + r) := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih =>
    simp only [slacks]
    rw [show next (w + r) a = next w a + r by simp [next]; omega, ih]
    split <;> simp; omega

theorem slacks_nonneg {w : Int} {xs : List Op} (h : Trace w xs) :
    ∀ q ∈ slacks w xs, 0 ≤ q := by
  induction xs generalizing w with
  | nil => simp [slacks]
  | cons a xs ih =>
    obtain ⟨⟨_, hw, _⟩, ht⟩ := h
    by_cases ha : a.degree = 0
    · simpa [slacks, ha] using ih ht
    · intro q hq
      simp only [slacks, ha, ite_false, List.mem_cons] at hq
      rcases hq with rfl | hq
      · omega
      · exact ih ht q hq

def WellFormedOp (a : Op) : Prop := 1 ≤ a.slot ∧ (a.degree = 0 → a.slot = 1)

theorem trace_wellFormed {w : Int} {xs : List Op} (h : Trace w xs) :
    ∀ a ∈ xs, WellFormedOp a := by
  induction xs generalizing w with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨⟨h₁, _, h₃⟩, ht⟩ := h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨h₁, h₃⟩
    · exact ih ht a ha

/-- An endpoint core terminates at an internal operation. -/
def EndsInternal (xs : List Op) : Prop := ∃ init a, Internal a ∧ xs = init ++ [a]

theorem trace_of_slacks_core {w : Int} {xs : List Op} (he : EndsInternal xs)
    (hf : ∀ a ∈ xs, WellFormedOp a) (hs : ∀ q ∈ slacks w xs, 0 ≤ q) :
    Trace w xs ∧ 1 ≤ w := by
  induction xs generalizing w with
  | nil => rcases he with ⟨p, a, _, h⟩; simp at h
  | cons a xs ih =>
    obtain ⟨hpos, hleaf⟩ := hf a (by simp)
    by_cases ha : a.degree = 0
    · have htail : EndsInternal xs := by
        rcases he with ⟨p, b, hb, eq⟩
        cases p with
        | nil =>
          simp at eq
          have := eq.1 ▸ hb
          omega
        | cons c p => exact ⟨p, b, hb, (List.cons.inj eq).2⟩
      obtain ⟨ht, hw⟩ := ih htail (fun b hb => hf b (by simp [hb]))
        (by simpa [slacks, ha] using hs)
      have hi := hleaf ha
      rw [show next w a = w - 1 by simp [next, ha]] at hw
      exact ⟨⟨⟨hpos, by omega, hleaf⟩, ht⟩, by omega⟩
    · have hw : 0 ≤ w - (a.slot : Int) := hs _ (by simp [slacks, ha])
      refine ⟨⟨⟨hpos, by omega, hleaf⟩, ?_⟩, by omega⟩
      cases xs with
      | nil => trivial
      | cons b bs =>
        have htail : EndsInternal (b :: bs) := by
          rcases he with ⟨p, c, hc, eq⟩
          cases p with
          | nil => simp at eq
          | cons d p => exact ⟨p, c, hc, (List.cons.inj eq).2⟩
        exact (ih htail (fun c hc => hf c (by simp [hc]))
          (fun q hq => hs q (by rw [slacks, ite_eq_right ha]; exact List.mem_cons_of_mem _ hq))).1

theorem legal_root_pos {x : Word} (h : Legal x) (hn : x.ops ≠ []) : 0 < x.root := by
  rcases x with ⟨k, xs⟩
  cases xs with
  | nil => contradiction
  | cons a xs =>
    obtain ⟨⟨⟨h₁, h₂, _⟩, _⟩, _⟩ := h
    change 0 < k
    change (a.slot : Int) ≤ (k : Int) at h₂
    omega

end D5.S3.Combinatorics.Permutation.LinFu.Callan
