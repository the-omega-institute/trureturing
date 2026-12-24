/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/Model
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Determinant signs, polygonalizations and the finite weighted-walk formula. -/

import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log

/-! Determinant signs, polygonalizations and the finite weighted-walk formula. -/

section

namespace ReflexivityWalk

abbrev Pt66 := ℝ × ℝ

def turn66 (a b c : Pt66) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def general66 {n : ℕ} (p : Fin n → Pt66) : Prop :=
  Function.Injective p ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → turn66 (p i) (p j) (p k) ≠ 0

def next66 {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def simple66 {n : ℕ} (q : Fin n → Pt66) : Prop :=
  ∀ i j, i ≠ j → Disjoint (openSegment ℝ (q i) (q (next66 i)))
    (openSegment ℝ (q j) (q (next66 j)))

noncomputable def twiceArea66 {n : ℕ} (q : Fin n → Pt66) : ℝ :=
  ∑ i, turn66 (0,0) (q i) (q (next66 i))

noncomputable def reflex66 {n : ℕ} (q : Fin n → Pt66) : ℕ := by
  classical
  exact (Finset.univ.filter fun i =>
    turn66 (q i) (q (next66 i)) (q (next66 (next66 i))) * twiceArea66 q < 0).card

def upper66 (n k : ℕ) : Prop :=
  ∀ p : Fin n → Pt66, general66 p → ∃ σ : Equiv.Perm (Fin n),
    simple66 (p ∘ σ) ∧ reflex66 (p ∘ σ) ≤ k

def lower66 (n k : ℕ) : Prop :=
  ∃ p : Fin n → Pt66, general66 p ∧ ∃ σ : Equiv.Perm (Fin n),
    simple66 (p ∘ σ) ∧ ∀ τ : Equiv.Perm (Fin n),
      simple66 (p ∘ τ) → k ≤ reflex66 (p ∘ τ)

abbrev Signs66 (n : ℕ) := Fin n → Fin n → Fin n → Bool
abbrev Arc66 (n : ℕ) := Fin n × Fin n

abbrev Grid66 (w : ℕ) := Fin (w + 1) × Fin (w + 1)

def orient66 {w : ℕ} (a b c : Grid66 w) : ℤ :=
  ((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) -
    ((b.2.val : ℤ) - a.2.val) * ((c.1.val : ℤ) - a.1.val)

def valid66 {n w : ℕ} (p : Fin n → Grid66 w) : Bool :=
  decide ((∀ i j, i.val = 0 → j.val ≠ 0 → (p i).1 < (p j).1) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient66 (p i) (p j) (p k) ≠ 0)

def signs66 {n w : ℕ} (p : Fin n → Grid66 w) : Signs66 n :=
  fun i j k => decide (0 < orient66 (p i) (p j) (p k))

def plane66 {n : ℕ} (s : Signs66 n) (g : Finset (Arc66 n)) : Bool :=
  decide (∀ e : Arc66 n, e ∈ g → e.1 ≠ e.2 ∧ (e.2,e.1) ∈ g) &&
  decide (∀ e f : Arc66 n, e ∉ g ∨ f ∉ g ∨ e.1 = f.1 ∨ e.1 = f.2 ∨
    e.2 = f.1 ∨ e.2 = f.2 ∨ s e.1 e.2 f.1 = s e.1 e.2 f.2 ∨ s f.1 f.2 e.1 = s f.1 f.2 e.2)

def radix66 (n w : ℕ) : ℕ := (w+1)^(2*n) + 2^(n*n)*n^n + 1

def step66 {n : ℕ} (b : ℕ) (s : Signs66 n) (g : Finset (Arc66 n))
    (A : Finset (Fin n)) : Matrix (Arc66 n) (Arc66 n) ℤ :=
  Matrix.of fun e f =>
    if e ∈ g ∧ f ∈ g ∧ e.2 = f.1 ∧ e.1 ≠ f.2 ∧ e.2 ∈ A then
      if s e.1 e.2 f.2 then (b : ℤ)^2 else if e.2.val = 0 then 0 else 1
    else 0

def total66 {n : ℕ} (b : ℕ) (s : Signs66 n) (g : Finset (Arc66 n)) : ℤ :=
  ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ℤ) ^ (n - A.card) * Matrix.trace ((step66 b s g A) ^ n)

def weight66 {n : ℕ} (b : ℕ) (s : Signs66 n) : ℕ :=
  (∑ g : Finset (Arc66 n), if plane66 s g then total66 b s g else 0).natAbs

def scan66 (n w : ℕ) : ℕ :=
  let b := radix66 n w
  Nat.log (b^2) (∑ p : Fin n → Grid66 w,
    if valid66 p then b^(2*n+1) / weight66 b (signs66 p) else 0)

def value66 (n : ℕ) : ℕ :=
  let R := 2 ^ (2 ^ (80 * n))
  scan66 n (128 * R^2)

end ReflexivityWalk

end
