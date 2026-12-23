/- GID: D5/S3/Combinatorics/TernaryDoubleCover/BoxModel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TernaryDoubleCover/BoxModel
   mirror-E: none(waiver:exact-double-cover-proof)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic]
   utility: none
   digest: Proper boxes and occurrence-counted double covers of the ternary cube. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-
Source: Patrick White, New bounds for double covers of the discrete box {0,1,2}^d,
arXiv:2607.09014v1, §5 and Appendix B. Lean companion: pw/box-double-covers
at 678f3041eee646f14a2adca9fde1a634acf339eb. Adapted by trimming unrelated
results, combining modules, and limiting declaration visibility.

MIT License

Copyright (c) 2026 Patrick White

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset BigOperators

namespace BoxCover

variable {d : ℕ}

/-- A point of the box `(Fin 3)^d`. -/
abbrev Point (d : ℕ) := Fin d → Fin 3

/-- A proper sub-box: a nonempty proper side per coordinate. -/
structure Box (d : ℕ) where
  side   : Fin d → Finset (Fin 3)
  ne     : ∀ i, (side i).Nonempty
  proper : ∀ i, side i ≠ Finset.univ

/-- Each side has 1 or 2 elements. -/
lemma Box.side_card (B : Box d) (i : Fin d) : (B.side i).card = 1 ∨ (B.side i).card = 2 := by
  have h1 : 1 ≤ (B.side i).card := (B.ne i).card_pos
  have hle : (B.side i).card ≤ 3 := by
    have h := card_le_card (Finset.subset_univ (B.side i)); simpa using h
  have hne3 : (B.side i).card ≠ 3 := by
    intro h
    exact (B.proper i) (Finset.eq_univ_of_card _ (by simp [h]))
  omega

/-- Number of two-element sides. -/
def Box.k (B : Box d) : ℕ := (univ.filter (fun i => (B.side i).card = 2)).card

/-- The points covered by a box. -/
def Box.pts (B : Box d) : Finset (Point d) := Fintype.piFinset B.side

@[simp] lemma Box.mem_pts (B : Box d) (x : Point d) : x ∈ B.pts ↔ ∀ i, x i ∈ B.side i := by
  simp [Box.pts]

/-- The size of a box is the product of its side-cardinalities. -/
lemma Box.card_pts (B : Box d) : B.pts.card = ∏ i, (B.side i).card := by
  simp [Box.pts, Fintype.card_piFinset]

/-- `|B| = 2 ^ k(B)`. -/
lemma Box.card_pts_eq (B : Box d) : B.pts.card = 2 ^ B.k := by
  rw [Box.card_pts, Box.k, ← Finset.prod_const, Finset.prod_filter]
  exact Finset.prod_congr rfl (fun i _ => by rcases B.side_card i with h | h <;> simp [h])

/-- A double cover: a finite family of proper boxes covering every point exactly twice.
Generalized over an arbitrary finite index type so that subfamilies (used in slicing) are
themselves covers without `Fin`-reindexing. -/
def IsDoubleCover {ι : Type*} [Fintype ι] (B : ι → Box d) : Prop :=
  ∀ x : Point d, (univ.filter (fun j => x ∈ (B j).pts)).card = 2

/-- **Lemma 1 (volume identity).** Any double cover satisfies `∑ |B j| = 2 · 3^d`. -/
lemma volume {ι : Type*} [Fintype ι] (B : ι → Box d) (h : IsDoubleCover B) :
    ∑ j, (B j).pts.card = 2 * 3 ^ d := by
  have e1 : ∀ j, (B j).pts.card
      = ∑ x : Point d, (if x ∈ (B j).pts then (1 : ℕ) else 0) := by
    intro j
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.card_eq_sum_ones]
  have hcard : Fintype.card (Point d) = 3 ^ d := by simp [Point]
  calc ∑ j, (B j).pts.card
      = ∑ j, ∑ x : Point d, (if x ∈ (B j).pts then (1 : ℕ) else 0) := by simp_rw [e1]
    _ = ∑ x : Point d, ∑ j, (if x ∈ (B j).pts then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ x : Point d, (univ.filter (fun j => x ∈ (B j).pts)).card := by
          simp_rw [← Finset.card_filter]
    _ = ∑ _x : Point d, 2 := Finset.sum_congr rfl (fun x _ => h x)
    _ = 2 * 3 ^ d := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]; ring

lemma Box.k_le (B : Box d) : B.k ≤ d := by
  rw [Box.k]
  calc (univ.filter (fun i => (B.side i).card = 2)).card
      ≤ (univ : Finset (Fin d)).card := Finset.card_filter_le _ _
    _ = d := by rw [Finset.card_univ, Fintype.card_fin]


end BoxCover
