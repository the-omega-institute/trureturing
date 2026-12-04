/- GID: D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity
   mirror-E: none(waiver:exact-double-cover-proof)
   anchors: [mathlib/module/Mathlib]
   utility: none
   digest: The crossing inequality and plane sections of exact double covers. -/

import D5.S3.Combinatorics.TernaryDoubleCover.BoxModel
import Mathlib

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

open Finset

namespace Crossing2D

/-- A proper side of `[3]`: `(false, v) = {v}`, `(true, v) = {0,1,2} \ {v}`. -/
abbrev Side := Bool × Fin 3

/-- The singleton side `{v}`. -/
def sng (v : Fin 3) : Side := (false, v)
/-- The pair side `{0,1,2} \ {v}` (missing `v`). -/
def prm (v : Fin 3) : Side := (true, v)

/-- Membership of coordinate `x` in side `s`. -/
def memb (x : Fin 3) (s : Side) : Bool := if s.1 then x != s.2 else x == s.2

/-- `m` is an exact double cover: every cell `(x,y)` lies in exactly two boxes (with multiplicity). -/
def IsExactDC (m : Side → Side → ℕ) : Prop :=
  ∀ x y : Fin 3, ∑ X : Side, ∑ Y : Side, (if memb x X && memb y Y then m X Y else 0) = 2

/-- **Core 2 (the `±2` step).** A `2×2` ℕ-matrix with all row & column sums `1` has checkerboard `±2`. -/
private theorem core2 (a b c d : ℕ) (h1 : a + b = 1) (h2 : c + d = 1) (h3 : a + c = 1) (_h4 : b + d = 1) :
    ((a : ℤ) + d) - (b + c) = 2 ∨ ((a : ℤ) + d) - (b + c) = -2 := by omega

/-- For a pair-only row with "word" `Y` (`Yᵤ` encoded `0 = E_y`, `1`/`2` = the two pair-types through
`y`), column `x` is forced-pair-only when `{Yᵤ : u ≠ x} = {1,2}`. -/
@[reducible] private def colOK (Y : Fin 3 → Fin 3) (x : Fin 3) : Prop :=
  ∃ u₁ u₂ : Fin 3, u₁ ≠ x ∧ u₂ ≠ x ∧ u₁ ≠ u₂ ∧ Y u₁ = 1 ∧ Y u₂ = 2

/-- **Core 1 (the `≤ 2` step).** No row-word makes all three columns pair-only. -/
private theorem core1 (Y : Fin 3 → Fin 3) : ¬ (colOK Y 0 ∧ colOK Y 1 ∧ colOK Y 2) := by
  revert Y; decide

open scoped Classical

/-- Row `y` is pair-only: pair-counts all `1`, singleton-counts all `0`. -/
def rowPairOnly (m : Side → Side → ℕ) (y : Fin 3) : Prop :=
  (∀ v : Fin 3, ∑ Y : Side, (if memb y Y then m (prm v) Y else 0) = 1) ∧
  (∀ v : Fin 3, ∑ Y : Side, (if memb y Y then m (sng v) Y else 0) = 0)

/-- Column `x` is pair-only (symmetric). -/
def colPairOnly (m : Side → Side → ℕ) (x : Fin 3) : Prop :=
  (∀ v : Fin 3, ∑ X : Side, (if memb x X then m X (prm v) else 0) = 1) ∧
  (∀ v : Fin 3, ∑ X : Side, (if memb x X then m X (sng v) else 0) = 0)

/-- `R` = number of pair-only rows. -/
noncomputable def Rcount (m : Side → Side → ℕ) : ℕ := (univ.filter (rowPairOnly m)).card
/-- `S` = number of pair-only columns. -/
noncomputable def Scount (m : Side → Side → ℕ) : ℕ := (univ.filter (colPairOnly m)).card
/-- `A` = number of both-singleton boxes (with multiplicity). -/
def Acount (m : Side → Side → ℕ) : ℕ := ∑ v : Fin 3, ∑ w : Fin 3, m (sng v) (sng w)

/-- The crux of L1: a pair-only row together with all three columns pair-only is impossible.
The constraints are a linear system over `ℕ` in the box multiplicities; `omega` decides its
infeasibility after the side-sums are expanded. -/
private theorem not_all_three (m : Side → Side → ℕ) (y₀ : Fin 3)
    (hy : rowPairOnly m y₀) (h0 : colPairOnly m 0) (h1 : colPairOnly m 1) (h2 : colPairOnly m 2) :
    False := by
  obtain ⟨hyp, hys⟩ := hy
  obtain ⟨h0p, h0s⟩ := h0
  obtain ⟨h1p, h1s⟩ := h1
  obtain ⟨h2p, h2s⟩ := h2
  have hyp0 := hyp 0; have hyp1 := hyp 1; have hyp2 := hyp 2
  have hys0 := hys 0; have hys1 := hys 1; have hys2 := hys 2
  have a0 := h0p 0; have a1 := h0p 1; have a2 := h0p 2
  have b0 := h0s 0; have b1 := h0s 1; have b2 := h0s 2
  have c0 := h1p 0; have c1 := h1p 1; have c2 := h1p 2
  have d0 := h1s 0; have d1 := h1s 1; have d2 := h1s 2
  have e0 := h2p 0; have e1 := h2p 1; have e2 := h2p 2
  have f0 := h2s 0; have f1 := h2s 1; have f2 := h2s 2
  clear hyp hys h0p h0s h1p h1s h2p h2s
  fin_cases y₀ <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, memb, sng, prm] at * <;>
    omega

/-- **L1.** A pair-only row forces at most two pair-only columns. -/
private theorem cols_le_two (m : Side → Side → ℕ) (h : IsExactDC m)
    (y₀ : Fin 3) (hy : rowPairOnly m y₀) : Scount m ≤ 2 := by
  unfold Scount
  by_contra hc
  push_neg at hc
  have hle : (univ.filter (colPairOnly m)).card ≤ 3 :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have heq : (univ.filter (colPairOnly m)).card = 3 := by omega
  have huniv : univ.filter (colPairOnly m) = univ :=
    Finset.eq_univ_of_card _ (by rw [heq]; simp)
  have hall : ∀ x, colPairOnly m x := fun x =>
    (mem_filter.mp (huniv ▸ mem_univ x)).2
  exact not_all_three m y₀ hy (hall 0) (hall 1) (hall 2)

/-- Symmetric crux: a pair-only column with all three rows pair-only is impossible. -/
private theorem not_all_three_rows (m : Side → Side → ℕ) (x₀ : Fin 3)
    (hx : colPairOnly m x₀) (r0 : rowPairOnly m 0) (r1 : rowPairOnly m 1) (r2 : rowPairOnly m 2) :
    False := by
  obtain ⟨hxp, hxs⟩ := hx
  obtain ⟨a0p, a0s⟩ := r0
  obtain ⟨a1p, a1s⟩ := r1
  obtain ⟨a2p, a2s⟩ := r2
  have hxp0 := hxp 0; have hxp1 := hxp 1; have hxp2 := hxp 2
  have hxs0 := hxs 0; have hxs1 := hxs 1; have hxs2 := hxs 2
  have a0 := a0p 0; have a1 := a0p 1; have a2 := a0p 2
  have b0 := a0s 0; have b1 := a0s 1; have b2 := a0s 2
  have c0 := a1p 0; have c1 := a1p 1; have c2 := a1p 2
  have d0 := a1s 0; have d1 := a1s 1; have d2 := a1s 2
  have e0 := a2p 0; have e1 := a2p 1; have e2 := a2p 2
  have f0 := a2s 0; have f1 := a2s 1; have f2 := a2s 2
  clear hxp hxs a0p a0s a1p a1s a2p a2s
  fin_cases x₀ <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, memb, sng, prm] at * <;>
    omega

/-- **L1 (symmetric).** A pair-only column forces at most two pair-only rows. -/
private theorem rows_le_two (m : Side → Side → ℕ) (h : IsExactDC m)
    (x₀ : Fin 3) (hx : colPairOnly m x₀) : Rcount m ≤ 2 := by
  unfold Rcount
  by_contra hc
  push_neg at hc
  have hle : (univ.filter (rowPairOnly m)).card ≤ 3 :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have heq : (univ.filter (rowPairOnly m)).card = 3 := by omega
  have huniv : univ.filter (rowPairOnly m) = univ :=
    Finset.eq_univ_of_card _ (by rw [heq]; simp)
  have hall : ∀ y, rowPairOnly m y := fun y =>
    (mem_filter.mp (huniv ▸ mem_univ y)).2
  exact not_all_three_rows m x₀ hx (hall 0) (hall 1) (hall 2)

/-- **L2.** A crossing (a pair-only row and a pair-only column) forces `A ≥ 2`.

Proof (verified sound; see the accompanying paper): put checkerboard
weights `σₓ·τ_y` (`σ₁=τ₁=1`, `σ₂=τ₂=-1`, `0` elsewhere) on the cells complementary to `(x₀,y₀)`;
exactness makes the weighted total `0`; the two pair-only lines kill every mixed singleton/pair
term, leaving the point-box sum `B` plus a permutation matrix worth `±2` (Core 2), so `A ≥ |B| = 2`.

Formalized by per-case 4-cell extraction: in each of the 9 `(y₀, x₀)` cases, exactness is
instantiated at only the 4 complementary cells `{x ≠ x₀} × {y ≠ y₀}` (the brute all-9-cells
expansion blows the heartbeat budget); together with the 12 line equations this is a small linear
system over `ℕ` whose `omega`-closure contains the checkerboard identity above. -/
private theorem cross_ge_two (m : Side → Side → ℕ) (h : IsExactDC m)
    (y₀ x₀ : Fin 3) (hy : rowPairOnly m y₀) (hx : colPairOnly m x₀) : 2 ≤ Acount m := by
  obtain ⟨hyp, hys⟩ := hy
  obtain ⟨hxp, hxs⟩ := hx
  have hyp0 := hyp 0; have hyp1 := hyp 1; have hyp2 := hyp 2
  have hys0 := hys 0; have hys1 := hys 1; have hys2 := hys 2
  have hxp0 := hxp 0; have hxp1 := hxp 1; have hxp2 := hxp 2
  have hxs0 := hxs 0; have hxs1 := hxs 1; have hxs2 := hxs 2
  clear hyp hys hxp hxs
  fin_cases y₀ <;> fin_cases x₀
  · have e1 := h 1 1; have e2 := h 1 2; have e3 := h 2 1; have e4 := h 2 2
    clear h
    simp [Acount, Fintype.sum_prod_type, Fin.sum_univ_three, memb, sng, prm] at *
    omega
  · have e1 := h 0 1; have e2 := h 0 2; have e3 := h 2 1; have e4 := h 2 2
    clear h
    simp [Acount, Fintype.sum_prod_type, Fin.sum_univ_three, memb, sng, prm] at *
    omega
  · have e1 := h 0 1; have e2 := h 0 2; have e3 := h 1 1; have e4 := h 1 2
    clear h
    simp [Acount, Fintype.sum_prod_type, Fin.sum_univ_three, memb, sng, prm] at *
    omega
  · have e1 := h 1 0; have e2 := h 1 2; have e3 := h 2 0; have e4 := h 2 2
    clear h
    simp [Acount, Fintype.sum_prod_type, Fin.sum_univ_three, memb, sng, prm] at *
    omega
  · have e1 := h 0 0; have e2 := h 0 2; have e3 := h 2 0; have e4 := h 2 2
    clear h
    simp [Acount, Fintype.sum_prod_type, Fin.sum_univ_three, memb, sng, prm] at *
    omega
  · have e1 := h 0 0; have e2 := h 0 2; have e3 := h 1 0; have e4 := h 1 2
    clear h
    simp [Acount, Fintype.sum_prod_type, Fin.sum_univ_three, memb, sng, prm] at *
    omega
  · have e1 := h 1 0; have e2 := h 1 1; have e3 := h 2 0; have e4 := h 2 1
    clear h
    simp [Acount, Fintype.sum_prod_type, Fin.sum_univ_three, memb, sng, prm] at *
    omega
  · have e1 := h 0 0; have e2 := h 0 1; have e3 := h 2 0; have e4 := h 2 1
    clear h
    simp [Acount, Fintype.sum_prod_type, Fin.sum_univ_three, memb, sng, prm] at *
    omega
  · have e1 := h 0 0; have e2 := h 0 1; have e3 := h 1 0; have e4 := h 1 1
    clear h
    simp [Acount, Fintype.sum_prod_type, Fin.sum_univ_three, memb, sng, prm] at *
    omega

/-- **Lemma C: `R·S ≤ 2A`** for every exact double cover of `[3]²`. -/
theorem lemmaC (m : Side → Side → ℕ) (h : IsExactDC m) :
    Rcount m * Scount m ≤ 2 * Acount m := by
  unfold Rcount Scount
  rcases (univ.filter (rowPairOnly m)).eq_empty_or_nonempty with hRe | hRne
  · simp [hRe]
  rcases (univ.filter (colPairOnly m)).eq_empty_or_nonempty with hSe | hSne
  · simp [hSe]
  obtain ⟨y₀, hy₀m⟩ := hRne
  obtain ⟨x₀, hx₀m⟩ := hSne
  have hy₀ : rowPairOnly m y₀ := (Finset.mem_filter.mp hy₀m).2
  have hx₀ : colPairOnly m x₀ := (Finset.mem_filter.mp hx₀m).2
  have hS2 : (univ.filter (colPairOnly m)).card ≤ 2 := cols_le_two m h y₀ hy₀
  have hR2 : (univ.filter (rowPairOnly m)).card ≤ 2 := rows_le_two m h x₀ hx₀
  have hA : 2 ≤ Acount m := cross_ge_two m h y₀ x₀ hy₀ hx₀
  calc (univ.filter (rowPairOnly m)).card * (univ.filter (colPairOnly m)).card
        ≤ 2 * 2 := Nat.mul_le_mul hR2 hS2
    _ ≤ 2 * Acount m := by omega

end Crossing2D

open Finset BigOperators

namespace BoxCover

/-! ## Recoding proper sides of `[3]` into `Crossing2D.Side` -/

/-- The first element of a subset of `Fin 3`, by direct scan (`2` on the empty set —
irrelevant: it is only used on nonempty sets). -/
def pick (s : Finset (Fin 3)) : Fin 3 :=
  if 0 ∈ s then 0 else if 1 ∈ s then 1 else 2

/-- Recode a proper side of `[3]` as a `Crossing2D.Side`: a singleton `{v}` becomes
`(false, v) = sng v`; otherwise (on proper sides: a pair `[3] \ {v}`) it becomes
`(true, v) = prm v`, with `v` the missing value. -/
def sideCode (s : Finset (Fin 3)) : Crossing2D.Side :=
  if s.card = 1 then (false, pick s) else (true, pick sᶜ)

/-- On proper sides the recoding preserves membership: `memb x (sideCode s) ↔ x ∈ s`.
(A statement about the 8 subsets of `Fin 3` and 3 points; decidable.) -/
lemma memb_sideCode {s : Finset (Fin 3)} (hne : s.Nonempty) (hp : s ≠ Finset.univ)
    (x : Fin 3) : Crossing2D.memb x (sideCode s) = true ↔ x ∈ s := by
  have H : ∀ s : Finset (Fin 3), s.Nonempty → s ≠ Finset.univ →
      ∀ x : Fin 3, (Crossing2D.memb x (sideCode s) = true ↔ x ∈ s) := by decide
  exact H s hne hp x

/-! ## Plugging a 2-D cell into a transverse point -/

/-- The point of `[3]⁶` agreeing with `z` off `{i, j}`, with coordinate `i` set to `x` and
coordinate `j` set to `y`. -/
def plug (z : Fin 6 → Fin 3) (i j : Fin 6) (x y : Fin 3) : Point 6 :=
  fun c => if c = i then x else if c = j then y else z c

@[simp] lemma plug_apply_left (z : Fin 6 → Fin 3) (i j : Fin 6) (x y : Fin 3) :
    plug z i j x y i = x := by simp [plug]

lemma plug_apply_right (z : Fin 6 → Fin 3) {i j : Fin 6} (hij : i ≠ j) (x y : Fin 3) :
    plug z i j x y j = y := by simp [plug, hij.symm]

lemma plug_apply_other (z : Fin 6 → Fin 3) {i j c : Fin 6} (hci : c ≠ i) (hcj : c ≠ j)
    (x y : Fin 3) : plug z i j x y c = z c := by simp [plug, hci, hcj]

/-- The trace dictionary: the plugged point lies in a box iff `x` lies in its `i`-side,
`y` in its `j`-side, and `z` in every other side. -/
private lemma mem_pts_plug {b : Box 6} {i j : Fin 6} (hij : i ≠ j) (z : Fin 6 → Fin 3)
    (x y : Fin 3) :
    plug z i j x y ∈ b.pts ↔
      (x ∈ b.side i ∧ y ∈ b.side j ∧ ∀ c, c ≠ i → c ≠ j → z c ∈ b.side c) := by
  simp only [Box.mem_pts]
  constructor
  · intro hall
    refine ⟨?_, ?_, fun c hci hcj => ?_⟩
    · have h' := hall i; rwa [plug_apply_left] at h'
    · have h' := hall j; rwa [plug_apply_right z hij] at h'
    · have h' := hall c; rwa [plug_apply_other z hci hcj] at h'
  · rintro ⟨hx, hy, hz⟩ c
    by_cases hci : c = i
    · subst hci; rwa [plug_apply_left]
    · by_cases hcj : c = j
      · subst hcj; rwa [plug_apply_right z hij]
      · rw [plug_apply_other z hci hcj]; exact hz c hci hcj

/-! ## The trace of a cover on a coordinate 2-plane -/

/-- The trace of the family `B` on the coordinate 2-plane `{i, j}` through `z`:
`traceM B i j z X Y` counts (with multiplicity over `ι`) the boxes whose `i`-side codes to
`X`, whose `j`-side codes to `Y`, and which contain `z` in every coordinate other than `i`
and `j`. -/
def traceM {ι : Type*} [Fintype ι] (B : ι → Box 6) (i j : Fin 6) (z : Fin 6 → Fin 3)
    (X Y : Crossing2D.Side) : ℕ :=
  (univ.filter (fun t => sideCode ((B t).side i) = X ∧ sideCode ((B t).side j) = Y ∧
    ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).card

/-- **Plane-trace exactness.** The trace of a `[3]⁶` double cover on any coordinate 2-plane
through any transverse point is an exact 2-D double cover: the boxes counted at a cell
`(x, y)` with `memb x X && memb y Y` are exactly the boxes through the plugged point
`plug z i j x y`, which `IsDoubleCover` covers exactly twice. The regrouping fibers the
boxes through the plugged point by their `(i, j)` side-codes. -/
theorem traceM_isExactDC {ι : Type*} [Fintype ι] {B : ι → Box 6} (h : IsDoubleCover B)
    {i j : Fin 6} (hij : i ≠ j) (z : Fin 6 → Fin 3) :
    Crossing2D.IsExactDC (traceM B i j z) := by
  classical
  intro x y
  -- the boxes through the plugged point, fibered by their (i, j) side-codes
  have hfiber : (univ.filter (fun t => plug z i j x y ∈ (B t).pts)).card
      = ∑ p : Crossing2D.Side × Crossing2D.Side,
          ((univ.filter (fun t => plug z i j x y ∈ (B t).pts)).filter
            (fun t => (sideCode ((B t).side i), sideCode ((B t).side j)) = p)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t _ => Finset.mem_univ _)
  -- each fiber is the trace count at its codes, gated by cell membership
  have hcell : ∀ p : Crossing2D.Side × Crossing2D.Side,
      ((univ.filter (fun t => plug z i j x y ∈ (B t).pts)).filter
        (fun t => (sideCode ((B t).side i), sideCode ((B t).side j)) = p)).card
      = if Crossing2D.memb x p.1 && Crossing2D.memb y p.2
          then traceM B i j z p.1 p.2 else 0 := by
    rintro ⟨X, Y⟩
    rw [Finset.filter_filter]
    change _ = if Crossing2D.memb x X && Crossing2D.memb y Y then traceM B i j z X Y else 0
    split_ifs with hc
    · rw [Bool.and_eq_true] at hc
      obtain ⟨hmx, hmy⟩ := hc
      simp only [traceM]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hwt, hX, hY⟩
        exact ⟨hX, hY, ((mem_pts_plug hij z x y).mp hwt).2.2⟩
      · rintro ⟨hX, hY, hz⟩
        refine ⟨(mem_pts_plug hij z x y).mpr ⟨?_, ?_, hz⟩, hX, hY⟩
        · exact (memb_sideCode ((B t).ne i) ((B t).proper i) x).mp (by rw [hX]; exact hmx)
        · exact (memb_sideCode ((B t).ne j) ((B t).proper j) y).mp (by rw [hY]; exact hmy)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro t - ⟨hwt, hcodes⟩
      injection hcodes with hX hY
      obtain ⟨hx, hy, -⟩ := (mem_pts_plug hij z x y).mp hwt
      refine hc ?_
      rw [Bool.and_eq_true]
      exact ⟨by rw [← hX]; exact (memb_sideCode ((B t).ne i) ((B t).proper i) x).mpr hx,
             by rw [← hY]; exact (memb_sideCode ((B t).ne j) ((B t).proper j) y).mpr hy⟩
  calc ∑ X : Crossing2D.Side, ∑ Y : Crossing2D.Side,
        (if Crossing2D.memb x X && Crossing2D.memb y Y then traceM B i j z X Y else 0)
      = ∑ p : Crossing2D.Side × Crossing2D.Side,
          (if Crossing2D.memb x p.1 && Crossing2D.memb y p.2
            then traceM B i j z p.1 p.2 else 0) :=
        (Fintype.sum_prod_type (f := fun p : Crossing2D.Side × Crossing2D.Side =>
          if Crossing2D.memb x p.1 && Crossing2D.memb y p.2
            then traceM B i j z p.1 p.2 else 0)).symm
    _ = (univ.filter (fun t => plug z i j x y ∈ (B t).pts)).card := by
        rw [hfiber]; exact Finset.sum_congr rfl (fun p _ => (hcell p).symm)
    _ = 2 := h (plug z i j x y)

end BoxCover

open Finset BigOperators

namespace BoxCover

/-- The 15 unordered coordinate-axis pairs of `Fin 6`, as ordered pairs `(i, j)` with
`i < j`. -/
def axisPairs : Finset (Fin 6 × Fin 6) :=
  univ.filter (fun p => p.1 < p.2)

/-- The canonical section of transverse base points for the plane direction `{i, j}`:
the `z` with `z i = 0` and `z j = 0`. `traceM B i j z` only reads `z` off `{i, j}`, so
summing over this section counts every geometric 2-plane exactly once. -/
def planeSection (i j : Fin 6) : Finset (Fin 6 → Fin 3) :=
  univ.filter (fun z => z i = 0 ∧ z j = 0)

/-- `sideCode` hits a singleton code `sng v` exactly on the singleton sides, with `v`
the picked element. -/
private lemma sideCode_eq_sng_iff (s : Finset (Fin 3)) (v : Fin 3) :
    sideCode s = Crossing2D.sng v ↔ s.card = 1 ∧ pick s = v := by
  unfold sideCode Crossing2D.sng
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **The trace's both-singleton mass, box by box.** `Acount` of the plane trace counts
exactly the boxes whose `i`- and `j`-sides are both singletons and which contain `z`
off `{i, j}`. (Pure counting; no exactness needed, and `i = j` is not excluded.) -/
private lemma Acount_traceM {ι : Type*} [Fintype ι] (B : ι → Box 6) (i j : Fin 6)
    (z : Fin 6 → Fin 3) :
    Crossing2D.Acount (traceM B i j z)
      = (univ.filter (fun t => ((B t).side i).card = 1 ∧ ((B t).side j).card = 1 ∧
          ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).card := by
  -- fiber the boxes of the target set by the picked values of their (i, j) sides
  have hfiber : (univ.filter (fun t => ((B t).side i).card = 1 ∧ ((B t).side j).card = 1 ∧
        ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).card
      = ∑ p : Fin 3 × Fin 3,
          ((univ.filter (fun t => ((B t).side i).card = 1 ∧ ((B t).side j).card = 1 ∧
              ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).filter
            (fun t => (pick ((B t).side i), pick ((B t).side j)) = p)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t _ => Finset.mem_univ _)
  -- each fiber is the trace count at the corresponding pair of singleton codes
  have hcell : ∀ p : Fin 3 × Fin 3,
      traceM B i j z (Crossing2D.sng p.1) (Crossing2D.sng p.2)
        = ((univ.filter (fun t => ((B t).side i).card = 1 ∧ ((B t).side j).card = 1 ∧
              ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).filter
            (fun t => (pick ((B t).side i), pick ((B t).side j)) = p)).card := by
    rintro ⟨v, w⟩
    rw [Finset.filter_filter]
    simp only [traceM]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sideCode_eq_sng_iff,
      Prod.mk.injEq]
    tauto
  calc Crossing2D.Acount (traceM B i j z)
      = ∑ p : Fin 3 × Fin 3, traceM B i j z (Crossing2D.sng p.1) (Crossing2D.sng p.2) := by
        unfold Crossing2D.Acount
        exact (Fintype.sum_prod_type (f := fun p : Fin 3 × Fin 3 =>
          traceM B i j z (Crossing2D.sng p.1) (Crossing2D.sng p.2))).symm
    _ = ∑ p : Fin 3 × Fin 3,
          ((univ.filter (fun t => ((B t).side i).card = 1 ∧ ((B t).side j).card = 1 ∧
              ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).filter
            (fun t => (pick ((B t).side i), pick ((B t).side j)) = p)).card :=
        Finset.sum_congr rfl (fun p _ => hcell p)
    _ = (univ.filter (fun t => ((B t).side i).card = 1 ∧ ((B t).side j).card = 1 ∧
          ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).card := hfiber.symm

/-- Among the ordered pairs `i < j` of `Fin 6`, the number with both coordinates in `S`
is `C(|S|, 2)`. Concrete instance over `Fin 6` (64 subsets × 36 pairs), by `decide`. -/
lemma card_lt_pairs (S : Finset (Fin 6)) :
    ((univ : Finset (Fin 6 × Fin 6)).filter
        (fun p => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S)).card = S.card.choose 2 := by
  revert S; decide

/-- A box has exactly `C(6 − k, 2)` axis pairs `i < j` with both sides singleton:
the singleton coordinates number `6 − k`. -/
private lemma card_singleton_pairs (b : Box 6) :
    (axisPairs.filter (fun p => (b.side p.1).card = 1 ∧ (b.side p.2).card = 1)).card
      = (6 - b.k).choose 2 := by
  have hS : (univ.filter (fun i : Fin 6 => (b.side i).card = 1)).card = 6 - b.k := by
    have hpart : (univ.filter (fun i : Fin 6 => (b.side i).card = 1)).card
        + (univ.filter (fun i : Fin 6 => ¬ (b.side i).card = 1)).card
        = (univ : Finset (Fin 6)).card :=
      Finset.card_filter_add_card_filter_not (fun i : Fin 6 => (b.side i).card = 1)
    have hneg : (univ.filter (fun i : Fin 6 => ¬ (b.side i).card = 1))
        = univ.filter (fun i : Fin 6 => (b.side i).card = 2) :=
      Finset.filter_congr (fun i _ => by rcases b.side_card i with h | h <;> simp [h])
    have hk : b.k = (univ.filter (fun i : Fin 6 => (b.side i).card = 2)).card := by
      simp only [Box.k]
    rw [hneg, Finset.card_fin] at hpart
    omega
  have hfe : axisPairs.filter (fun p => (b.side p.1).card = 1 ∧ (b.side p.2).card = 1)
      = univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧
          p.1 ∈ univ.filter (fun i : Fin 6 => (b.side i).card = 1) ∧
          p.2 ∈ univ.filter (fun i : Fin 6 => (b.side i).card = 1)) := by
    unfold axisPairs
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun p _ => by simp)
  rw [hfe, card_lt_pairs (univ.filter (fun i : Fin 6 => (b.side i).card = 1)), hS]

/-- **The transverse count.** If a box has singleton sides at both `i` and `j` (`i ≠ j`),
the points of the canonical section it contains off `{i, j}` form a `piFinset` of size
`∏_{c ∉ {i,j}} |side c| = 2^k`: all `k` pair-sides live on the other four coordinates. -/
private lemma card_section_fit (b : Box 6) {i j : Fin 6} (hij : i ≠ j)
    (hi : (b.side i).card = 1) (hj : (b.side j).card = 1) :
    ((planeSection i j).filter (fun z => ∀ c, c ≠ i → c ≠ j → z c ∈ b.side c)).card
      = 2 ^ b.k := by
  have hset : (planeSection i j).filter (fun z => ∀ c, c ≠ i → c ≠ j → z c ∈ b.side c)
      = Fintype.piFinset
          (fun c => if c = i then ({0} : Finset (Fin 3)) else if c = j then {0}
            else b.side c) := by
    ext z
    simp only [planeSection, Finset.filter_filter, Finset.mem_filter, Finset.mem_univ,
      true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨hzi, hzj⟩, hfit⟩ c
      by_cases hci : c = i
      · rw [if_pos hci, hci, Finset.mem_singleton]; exact hzi
      · by_cases hcj : c = j
        · rw [if_neg hci, if_pos hcj, hcj, Finset.mem_singleton]; exact hzj
        · rw [if_neg hci, if_neg hcj]; exact hfit c hci hcj
    · intro h
      refine ⟨⟨?_, ?_⟩, fun c hci hcj => ?_⟩
      · have hzi := h i
        rw [if_pos rfl, Finset.mem_singleton] at hzi
        exact hzi
      · have hzj := h j
        rw [if_neg (Ne.symm hij), if_pos rfl, Finset.mem_singleton] at hzj
        exact hzj
      · have hzc := h c
        rwa [if_neg hci, if_neg hcj] at hzc
  have hfac : ∀ c, ((if c = i then ({0} : Finset (Fin 3)) else if c = j then {0}
      else b.side c)).card = (b.side c).card := by
    intro c
    by_cases hci : c = i
    · rw [if_pos hci, Finset.card_singleton, hci, hi]
    · by_cases hcj : c = j
      · rw [if_neg hci, if_pos hcj, Finset.card_singleton, hcj, hj]
      · rw [if_neg hci, if_neg hcj]
  rw [hset, Fintype.card_piFinset]
  calc ∏ c, ((if c = i then ({0} : Finset (Fin 3)) else if c = j then {0}
        else b.side c)).card
      = ∏ c, (b.side c).card := Finset.prod_congr rfl (fun c _ => hfac c)
    _ = b.pts.card := (Box.card_pts b).symm
    _ = 2 ^ b.k := b.card_pts_eq

/-- **Per-box contribution.** Summed over all planes, a single box is counted once per
both-singleton axis pair (`C(6 − k, 2)` of them) and per fitting transverse point
(`2^k` each): total `C(6 − k, 2) · 2^k`. -/
private lemma box_contribution (b : Box 6) :
    ∑ p ∈ axisPairs, ∑ z ∈ planeSection p.1 p.2,
        (if (b.side p.1).card = 1 ∧ (b.side p.2).card = 1 ∧
            (∀ c, c ≠ p.1 → c ≠ p.2 → z c ∈ b.side c) then (1 : ℕ) else 0)
      = (6 - b.k).choose 2 * 2 ^ b.k := by
  have hinner : ∀ p ∈ axisPairs,
      (∑ z ∈ planeSection p.1 p.2,
        (if (b.side p.1).card = 1 ∧ (b.side p.2).card = 1 ∧
            (∀ c, c ≠ p.1 → c ≠ p.2 → z c ∈ b.side c) then (1 : ℕ) else 0))
        = if (b.side p.1).card = 1 ∧ (b.side p.2).card = 1 then 2 ^ b.k else 0 := by
    intro p hp
    have hij : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    by_cases hbs : (b.side p.1).card = 1 ∧ (b.side p.2).card = 1
    · rw [if_pos hbs]
      have hrw : ∀ z ∈ planeSection p.1 p.2,
          (if (b.side p.1).card = 1 ∧ (b.side p.2).card = 1 ∧
              (∀ c, c ≠ p.1 → c ≠ p.2 → z c ∈ b.side c) then (1 : ℕ) else 0)
            = if (∀ c, c ≠ p.1 → c ≠ p.2 → z c ∈ b.side c) then 1 else 0 := by
        intro z _
        by_cases hfit : ∀ c, c ≠ p.1 → c ≠ p.2 → z c ∈ b.side c
        · rw [if_pos ⟨hbs.1, hbs.2, hfit⟩, if_pos hfit]
        · rw [if_neg (fun hc => hfit hc.2.2), if_neg hfit]
      rw [Finset.sum_congr rfl hrw, ← Finset.card_filter]
      exact card_section_fit b hij hbs.1 hbs.2
    · rw [if_neg hbs]
      exact Finset.sum_eq_zero (fun z _ => if_neg (fun hc => hbs ⟨hc.1, hc.2.1⟩))
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    card_singleton_pairs]

/-- **The `A₂` double-counting identity.** For any family of proper boxes in `[3]⁶`
(no cover hypothesis), the both-singleton trace count `Crossing2D.Acount`, summed over
all coordinate 2-planes (15 ordered axis pairs `i < j` × the canonical transverse
section), equals the box-sum `∑ⱼ C(6 − kⱼ, 2) · 2^{kⱼ}` — the `A₂` term of the
`hrigidity` hypothesis of `LineRigidity.f6_ge_60` (there over `ℤ`; cast as needed). -/
theorem plane_count {ι : Type*} [Fintype ι] (B : ι → Box 6) :
    ∑ p ∈ axisPairs, ∑ z ∈ planeSection p.1 p.2,
        Crossing2D.Acount (traceM B p.1 p.2 z)
      = ∑ j, (6 - (B j).k).choose 2 * 2 ^ (B j).k := by
  calc ∑ p ∈ axisPairs, ∑ z ∈ planeSection p.1 p.2,
        Crossing2D.Acount (traceM B p.1 p.2 z)
      = ∑ p ∈ axisPairs, ∑ z ∈ planeSection p.1 p.2, ∑ t,
          (if ((B t).side p.1).card = 1 ∧ ((B t).side p.2).card = 1 ∧
              (∀ c, c ≠ p.1 → c ≠ p.2 → z c ∈ (B t).side c) then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun z _ => ?_))
        rw [Acount_traceM B p.1 p.2 z, Finset.card_filter]
    _ = ∑ p ∈ axisPairs, ∑ t, ∑ z ∈ planeSection p.1 p.2,
          (if ((B t).side p.1).card = 1 ∧ ((B t).side p.2).card = 1 ∧
              (∀ c, c ≠ p.1 → c ≠ p.2 → z c ∈ (B t).side c) then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = ∑ t, ∑ p ∈ axisPairs, ∑ z ∈ planeSection p.1 p.2,
          (if ((B t).side p.1).card = 1 ∧ ((B t).side p.2).card = 1 ∧
              (∀ c, c ≠ p.1 → c ≠ p.2 → z c ∈ (B t).side c) then (1 : ℕ) else 0) :=
        Finset.sum_comm
    _ = ∑ j, (6 - (B j).k).choose 2 * 2 ^ (B j).k :=
        Finset.sum_congr rfl (fun t _ => box_contribution (B t))

end BoxCover
