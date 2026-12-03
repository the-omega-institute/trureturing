/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Paper/FanEstimates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Paper/FanEstimates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Paper.Fan. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fan.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Paper.Means
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cat.Window

set_option autoImplicit false

/-!
# The paper, section "Prices are nonpositively curved": the proof of Theorem thm:cn

The fan, its four estimates, the claims (i) to (iv) on the seminorm N of the fan, and the end of the proof. The two sheets
are indexed by Bool; x true and x false are the paper's x and v, and θ = 1/T.
-/

namespace Paper

open Finset Filter Topology Nc.Price Cat

variable {K : Type} [Field K] {Y : Type} {w : Y → Y → ℝ}

/-- Points at distance 0 have the same distances from all points. -/
theorem dist_congr_of_zero (hw : IsPrice K w) {a b : Y} (h : w a b = 0) (c : Y) : w a c = w b c := by
  have h1 := hw.triangle a b c
  have h2 := hw.triangle b a c
  rw [hw.symm b a] at h2
  linarith

/-- Steps of length at most c add up. -/
theorem dist_chain_le (hw : IsPrice K w) (p : ℕ → Y) {c : ℝ} {M : ℕ} (h : ∀ i < M, w (p i) (p (i + 1)) ≤ c)
    (i i' : ℕ) (hi : i ≤ M) (hi' : i' ≤ M) : w (p i) (p i') ≤ |(i : ℝ) - i'| * c := by
  have key : ∀ i l, i + l ≤ M → w (p i) (p (i + l)) ≤ l * c := by
    intro i l
    induction l with
    | zero => intro _; simp [hw.self]
    | succ l ih =>
      intro hl
      have h1 := hw.triangle (p i) (p (i + l)) (p (i + l + 1))
      have h2 := h (i + l) (by omega)
      have h3 := ih (by omega)
      rw [← add_assoc]
      push_cast
      linarith
  rcases le_total i i' with hii | hii
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hii
    have : |(i : ℝ) - (i + l : ℕ)| = l := by
      push_cast
      rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg l)]
    rw [this]
    exact key i l hi'
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hii
    have : |((i' + l : ℕ) : ℝ) - i'| = l := by
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg l)]
    rw [this, hw.symm]
    exact key i' l hi

/-- New points on segments, by Proposition prop:random: for every q the point (q, j), 0 ≤ j ≤ M, is placed at b q with
probability j/M and otherwise at a q, "with one random number for all". -/
theorem thm_cn_segments (hw : IsPrice K w) {Q : Type} (a b : Q → Y) {M : ℕ} (hM : 0 < M) :
    ∃ w' : Y ⊕ (Q × ℕ) → Y ⊕ (Q × ℕ) → ℝ, IsPrice K w' ∧
      (∀ y y', w' (Sum.inl y) (Sum.inl y') = w y y') ∧
      (∀ q q' j, j ≤ M → w' (Sum.inr (q, j)) (Sum.inr (q', j)) ≤
        (1 - j / M) * w (a q) (a q') + j / M * w (b q) (b q')) ∧
      (∀ q j j', j ≤ j' → j' ≤ M → w' (Sum.inr (q, j)) (Sum.inr (q, j')) ≤
        ((j' : ℝ) - j) / M * w (a q) (b q)) ∧
      (∀ q j, j ≤ M → w' (Sum.inl (a q)) (Sum.inr (q, j)) ≤ j / M * w (a q) (b q)) ∧
      (∀ q j, j ≤ M → w' (Sum.inl (b q)) (Sum.inr (q, j)) ≤ (1 - j / M) * w (a q) (b q)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨w', h1, h2, h3⟩ := prop_random_finite hw (Λ := Fin M) (fun _ => 1 / (M : ℝ)) (fun _ => by positivity)
    (by simp [hM'.ne']) (fun l (κ : Q × ℕ) => if (l : ℕ) < κ.2 then b κ.1 else a κ.1)
  refine ⟨w', h1, h2, ?_, ?_, ?_, ?_⟩
  · intro q q' j hj
    refine (h3 _ _).trans (le_of_eq ?_)
    simp only [Sum.elim_inr, ← Finset.mul_sum]
    have : ∀ l : Fin M, w (if (l : ℕ) < j then b q else a q) (if (l : ℕ) < j then b q' else a q') =
        if (l : ℕ) < j then w (b q) (b q') else w (a q) (a q') := by
      intro l
      split_ifs <;> rfl
    simp only [this, sum_lt hj]
    field_simp
    ring
  · intro q j j' hjj hj
    refine (h3 _ _).trans ?_
    simp only [Sum.elim_inr, ← Finset.mul_sum]
    have : ∀ l : Fin M, w (if (l : ℕ) < j then b q else a q) (if (l : ℕ) < j' then b q else a q) ≤
        (if (l : ℕ) < j' then w (a q) (b q) else 0) - if (l : ℕ) < j then w (a q) (b q) else 0 := by
      intro l
      split_ifs
      · rw [hw.self, sub_self]
      · omega
      · rw [sub_zero]
      · rw [hw.self, sub_self]
    have h4 := Finset.sum_le_sum fun l (_ : l ∈ univ) => this l
    rw [Finset.sum_sub_distrib, sum_lt hj, sum_lt (hjj.trans hj)] at h4
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  · intro q j hj
    refine (h3 _ _).trans (le_of_eq ?_)
    simp only [Sum.elim_inl, Sum.elim_inr, id, ← Finset.mul_sum]
    have : ∀ l : Fin M, w (a q) (if (l : ℕ) < j then b q else a q) =
        if (l : ℕ) < j then w (a q) (b q) else 0 := by
      intro l
      split_ifs
      · rfl
      · exact hw.self _
    simp only [this, sum_lt hj]
    field_simp
    ring
  · intro q j hj
    refine (h3 _ _).trans (le_of_eq ?_)
    simp only [Sum.elim_inl, Sum.elim_inr, id, ← Finset.mul_sum]
    have : ∀ l : Fin M, w (b q) (if (l : ℕ) < j then b q else a q) =
        if (l : ℕ) < j then 0 else w (a q) (b q) := by
      intro l
      split_ifs
      · exact hw.self _
      · exact hw.symm _ _
    simp only [this, sum_lt hj]
    field_simp
    ring

/-! ### The fan -/

/-- The points of the fan: the old points, the points γ_i on both sheets, and the points G(i,j) on both sheets. -/
abbrev FanPts (Y : Type) : Type := (Y ⊕ (Bool × ℕ)) ⊕ ((Bool × ℕ) × ℕ)

namespace FanPts

/-- An old point. -/
def old (y : Y) : FanPts Y := Sum.inl (Sum.inl y)

/-- The point γ_i on the sheet b. -/
def γ (b : Bool) (i : ℕ) : FanPts Y := Sum.inl (Sum.inr (b, i))

/-- The point G(i,j) on the sheet b. -/
def G (b : Bool) (i j : ℕ) : FanPts Y := Sum.inr ((b, i), j)

end FanPts

open FanPts

/-- The fan for a given n, with θ = 1/T, L_i = |zγ_i| and ρ = 1 − jθ/n²: a price d on the old points, the γ_i and the
G(i,j) that extends w, with the four estimates of the paper,
"|γ_iγ_{i+1}| ≤ D/n², |zG(i,j)| = ρL_i, |G(i,j)G(i,j+1)| ≤ θL_i/n², |G(i,j)G(i+1,j)| ≤ ρD/n²",
and with what the text says on the places: γ_0 is at x (at v on the second sheet), γ_{n²} at m, |G(i,j)γ_i| ≤ (1−ρ)L_i, and
G(n²,j) "has distance 0 from its copy on the other sheet". -/
structure IsFan (K : Type) [Field K] (w : Y → Y → ℝ) (x : Bool → Y) (m z : Y) (D : ℝ) (T n : ℕ)
    (d : FanPts Y → FanPts Y → ℝ) : Prop where
  price : IsPrice K d
  old : ∀ a b, d (old a) (old b) = w a b
  γ_zero : ∀ b, d (γ b 0) (FanPts.old (x b)) = 0
  γ_last : ∀ b, d (γ b (n ^ 2)) (FanPts.old m) = 0
  γ_step : ∀ b i, i < n ^ 2 → d (γ b i) (γ b (i + 1)) ≤ D / n ^ 2
  z_G : ∀ b i j, j ≤ n ^ 2 * T → d (FanPts.old z) (G b i j) = (1 - j / (n ^ 2 * T)) * d (FanPts.old z) (γ b i)
  G_step_j : ∀ b i j, j < n ^ 2 * T → d (G b i j) (G b i (j + 1)) ≤ 1 / T * d (FanPts.old z) (γ b i) / n ^ 2
  G_step_i : ∀ b i j, i < n ^ 2 → j ≤ n ^ 2 * T → d (G b i j) (G b (i + 1) j) ≤ (1 - j / (n ^ 2 * T)) * D / n ^ 2
  G_γ : ∀ b i j, j ≤ n ^ 2 * T → d (G b i j) (γ b i) ≤ j / (n ^ 2 * T) * d (FanPts.old z) (γ b i)
  G_last : ∀ j, j ≤ n ^ 2 * T → d (G true (n ^ 2) j) (G false (n ^ 2) j) = 0

/-- **The fan** of the proof of Theorem thm:cn. "For a given n add, by Proposition prop:random, points γ_i, 0 ≤ i ≤ n²,
placed at m with probability i/n² and otherwise at x on the first sheet, at v on the second, with one random number for all.
Then, by the same proposition, add points G(i,j), 0 ≤ j ≤ Tn², placed at z with probability j/(Tn²) and otherwise at γ_i,
again with one random number." Then the four estimates hold. -/
theorem thm_cn_fan (hw : IsPrice K w) (x : Bool → Y) (m z : Y) {D : ℝ} (hD : ∀ b, w (x b) m ≤ D) {T n : ℕ}
    (hT : 0 < T) (hn : 0 < n) : ∃ d : FanPts Y → FanPts Y → ℝ, IsFan K w x m z D T n d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hN : 0 < n ^ 2 := by positivity
  have hM : 0 < n ^ 2 * T := by positivity
  obtain ⟨w1, hw1, e1, -, a2, a3, a4⟩ := thm_cn_segments hw x (fun _ : Bool => m) hN
  obtain ⟨w2, hw2, e2, b1, b2, b3, b4⟩ := thm_cn_segments hw1
    (fun q : Bool × ℕ => (Sum.inr q : Y ⊕ (Bool × ℕ))) (fun _ => Sum.inl z) hM
  push_cast at a2 a3 a4 b1 b2 b3 b4
  have hx : ∀ b, w1 (Sum.inr (b, 0)) (Sum.inl (x b)) = 0 := by
    intro b
    have h := a3 b 0 (Nat.zero_le _)
    rw [Nat.cast_zero, zero_div, zero_mul] at h
    rw [hw1.symm]
    exact le_antisymm h (hw1.nonneg _ _)
  have hm : ∀ b, w1 (Sum.inr (b, n ^ 2)) (Sum.inl m) = 0 := by
    intro b
    have h := a4 b (n ^ 2) le_rfl
    push_cast at h
    rw [div_self (by positivity), sub_self, zero_mul] at h
    rw [hw1.symm]
    exact le_antisymm h (hw1.nonneg _ _)
  have hγ : ∀ b i, i < n ^ 2 → w1 (Sum.inr (b, i)) (Sum.inr (b, i + 1)) ≤ D / n ^ 2 := by
    intro b i hi
    have h := a2 b i (i + 1) (Nat.le_succ i) hi
    push_cast at h
    rw [add_sub_cancel_left, one_div_mul_eq_div] at h
    exact h.trans (div_le_div_of_nonneg_right (hD b) (by positivity))
  have hρ : ∀ j : ℕ, j ≤ n ^ 2 * T → 0 ≤ 1 - (j : ℝ) / (n ^ 2 * T) := by
    intro j hj
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast hj
  refine ⟨w2, hw2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    show w2 (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) = w a b
    rw [e2, e1]
  · intro b
    show w2 (Sum.inl (Sum.inr (b, 0))) (Sum.inl (Sum.inl (x b))) = 0
    rw [e2, hx]
  · intro b
    show w2 (Sum.inl (Sum.inr (b, n ^ 2))) (Sum.inl (Sum.inl m)) = 0
    rw [e2, hm]
  · intro b i hi
    show w2 (Sum.inl (Sum.inr (b, i))) (Sum.inl (Sum.inr (b, i + 1))) ≤ D / n ^ 2
    rw [e2]
    exact hγ b i hi
  · intro b i j hj
    show w2 (Sum.inl (Sum.inl z)) (Sum.inr ((b, i), j)) =
      (1 - (j : ℝ) / (n ^ 2 * T)) * w2 (Sum.inl (Sum.inl z)) (Sum.inl (Sum.inr (b, i)))
    rw [e2, hw1.symm (Sum.inl z)]
    apply le_antisymm (b4 (b, i) j hj)
    have h1 := b3 (b, i) j hj
    have h2 := hw2.triangle (Sum.inl (Sum.inr (b, i))) (Sum.inr ((b, i), j)) (Sum.inl (Sum.inl z))
    rw [e2, hw2.symm (Sum.inr ((b, i), j))] at h2
    linarith
  · intro b i j hj
    show w2 (Sum.inr ((b, i), j)) (Sum.inr ((b, i), j + 1)) ≤
      1 / T * w2 (Sum.inl (Sum.inl z)) (Sum.inl (Sum.inr (b, i))) / n ^ 2
    rw [e2, hw1.symm (Sum.inl z)]
    have h := b2 (b, i) j (j + 1) (Nat.le_succ j) hj
    push_cast at h
    rw [add_sub_cancel_left] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  · intro b i j hi hj
    show w2 (Sum.inr ((b, i), j)) (Sum.inr ((b, i + 1), j)) ≤ (1 - (j : ℝ) / (n ^ 2 * T)) * D / n ^ 2
    have h := b1 (b, i) (b, i + 1) j hj
    rw [hw1.self, mul_zero, add_zero] at h
    rw [mul_div_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (hγ b i hi) (hρ j hj))
  · intro b i j hj
    show w2 (Sum.inr ((b, i), j)) (Sum.inl (Sum.inr (b, i))) ≤
      (j : ℝ) / (n ^ 2 * T) * w2 (Sum.inl (Sum.inl z)) (Sum.inl (Sum.inr (b, i)))
    rw [e2, hw1.symm (Sum.inl z), hw2.symm]
    exact b3 (b, i) j hj
  · intro j hj
    show w2 (Sum.inr ((true, n ^ 2), j)) (Sum.inr ((false, n ^ 2), j)) = 0
    have h := b1 (true, n ^ 2) (false, n ^ 2) j hj
    have h7 : w1 (Sum.inr (true, n ^ 2)) (Sum.inr (false, n ^ 2)) = 0 := by
      rw [dist_congr_of_zero hw1 (hm true), hw1.symm]
      exact hm false
    rw [hw1.self, mul_zero, add_zero, h7, mul_zero] at h
    exact le_antisymm h (hw2.nonneg _ _)

/-! ### The fan in the coordinates of the windows -/

/-- "For (i,k) ∈ ℤ² on either sheet let P(i,k) = G(i′,j′), where i′ is i clamped to [0,n²] and j′ is i+k+n clamped to
[0,Tn²]". -/
def fanPt (T n : ℕ) (P : Bool × ℤ × ℤ) : FanPts Y :=
  G P.1 (cl (n ^ 2) P.2.1) (cl (n ^ 2 * T) (P.2.1 + P.2.2 + n))

/-- "… and let W_n be the pull-back of n² times the distance". -/
def fanDist (d : FanPts Y → FanPts Y → ℝ) (T n : ℕ) (P P' : Bool × ℤ × ℤ) : ℝ :=
  (n : ℝ) ^ 2 * d (fanPt T n P) (fanPt T n P')

/-- L_i = |zγ_i|, as a function on the sheets (i is clamped to [0,n²]). -/
def fanLen (d : FanPts Y → FanPts Y → ℝ) (z : Y) (n : ℕ) (b : Bool) (i : ℤ) : ℝ :=
  d (FanPts.old z) (γ b (cl (n ^ 2) i))

/-- The distance of P(i,k) from x, respectively v. -/
def fanPot (d : FanPts Y → FanPts Y → ℝ) (x : Bool → Y) (T n : ℕ) (b : Bool) (P : ℤ × ℤ) : ℝ :=
  d (FanPts.old (x b)) (fanPt T n (b, P))

theorem fanPt_mk (T n : ℕ) (b : Bool) (i k : ℤ) :
    (fanPt T n (b, (i, k)) : FanPts Y) = G b (cl (n ^ 2) i) (cl (n ^ 2 * T) (i + k + n)) := rfl

namespace IsFan

variable {x : Bool → Y} {m z : Y} {D : ℝ} {T n : ℕ} {d : FanPts Y → FanPts Y → ℝ}

theorem D_nonneg (F : IsFan K w x m z D T n d) (hn : 0 < n) : 0 ≤ D := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (F.price.nonneg _ _).trans (F.γ_step true 0 (by positivity))
  have h2 := mul_nonneg h (sq_nonneg (n : ℝ))
  rwa [div_mul_cancel₀ _ (by positivity)] at h2

theorem γ_le (F : IsFan K w x m z D T n d) (hn : 0 < n) (b : Bool) (i i' : ℕ) (hi : i ≤ n ^ 2) (hi' : i' ≤ n ^ 2) :
    (n : ℝ) ^ 2 * d (γ b i) (γ b i') ≤ |(i : ℝ) - i'| * D := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := dist_chain_le F.price (γ b) (F.γ_step b) i i' hi hi'
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem G_i_le (F : IsFan K w x m z D T n d) (hn : 0 < n) (b : Bool) (i i' j : ℕ) (hi : i ≤ n ^ 2) (hi' : i' ≤ n ^ 2)
    (hj : j ≤ n ^ 2 * T) :
    (n : ℝ) ^ 2 * d (G b i j) (G b i' j) ≤ (1 - j / (n ^ 2 * T)) * (|(i : ℝ) - i'| * D) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := dist_chain_le F.price (fun i => G b i j) (fun i hi => F.G_step_i b i j hi hj) i i' hi hi'
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem G_j_le (F : IsFan K w x m z D T n d) (hn : 0 < n) (b : Bool) (i j j' : ℕ) (hj : j ≤ n ^ 2 * T)
    (hj' : j' ≤ n ^ 2 * T) :
    (n : ℝ) ^ 2 * d (G b i j) (G b i j') ≤ |(j : ℝ) - j'| / T * d (FanPts.old z) (γ b i) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := dist_chain_le F.price (G b i) (F.G_step_j b i) j j' hj hj'
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem z_γ_last (F : IsFan K w x m z D T n d) (b : Bool) : d (FanPts.old z) (γ b (n ^ 2)) = w z m := by
  rw [F.price.symm, dist_congr_of_zero F.price (F.γ_last b), F.price.symm, F.old]

theorem z_γ_zero (F : IsFan K w x m z D T n d) (b : Bool) : d (FanPts.old z) (γ b 0) = w z (x b) := by
  rw [F.price.symm, dist_congr_of_zero F.price (F.γ_zero b), F.price.symm, F.old]

/-- "As L_i ≤ D + |zm| …" -/
theorem z_γ_le (F : IsFan K w x m z D T n d) (hn : 0 < n) (b : Bool) (i : ℕ) (hi : i ≤ n ^ 2) :
    d (FanPts.old z) (γ b i) ≤ D + w z m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := F.price.triangle (FanPts.old z) (γ b (n ^ 2)) (γ b i)
  rw [F.z_γ_last] at h1
  have h3 := F.γ_le hn b (n ^ 2) i le_rfl hi
  have h4 : |((n ^ 2 : ℕ) : ℝ) - i| ≤ (n : ℝ) ^ 2 := by
    have : (i : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hi
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (F.D_nonneg hn))
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  linarith

/-- W_n is a price on the two sheets. -/
theorem fanDist_price (F : IsFan K w x m z D T n d) : IsPrice K (fanDist d T n) :=
  (F.price.comp (fanPt T n)).smul (by positivity)

/-- "… we may take Λ = 2D + |zm|." -/
theorem lipschitz (F : IsFan K w x m z D T n d) (hT : 0 < T) (hn : 0 < n) (b : Bool) (P h : ℤ × ℤ) :
    fanDist d T n (b, P) (b, P + h) ≤ (2 * D + w z m) * (|(h.1 : ℝ)| + |(h.2 : ℝ)|) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hD0 := F.D_nonneg hn
  have h1 := F.price.triangle (fanPt T n (b, P))
    (G b (cl (n ^ 2) (P + h).1) (cl (n ^ 2 * T) (P.1 + P.2 + n))) (fanPt T n (b, P + h))
  have h2 := F.G_i_le hn b (cl (n ^ 2) P.1) (cl (n ^ 2) (P + h).1) (cl (n ^ 2 * T) (P.1 + P.2 + n))
    (cl_le _ _) (cl_le _ _) (cl_le _ _)
  have h3 := F.G_j_le hn b (cl (n ^ 2) (P + h).1) (cl (n ^ 2 * T) (P.1 + P.2 + n))
    (cl (n ^ 2 * T) ((P + h).1 + (P + h).2 + n)) (cl_le _ _) (cl_le _ _)
  have h4 := F.z_γ_le hn b (cl (n ^ 2) (P + h).1) (cl_le _ _)
  have h5 := cl_sub (n ^ 2) P.1 (P + h).1
  have h6 := cl_sub (n ^ 2 * T) (P.1 + P.2 + n) ((P + h).1 + (P + h).2 + n)
  have h7 : |(P.1 : ℝ) - (P + h).1| = |(h.1 : ℝ)| := by
    rw [Prod.fst_add]
    push_cast
    rw [sub_add_cancel_left, abs_neg]
  have h8 : |((P.1 + P.2 + n : ℤ) : ℝ) - ((P + h).1 + (P + h).2 + n : ℤ)| ≤ |(h.1 : ℝ)| + |(h.2 : ℝ)| := by
    rw [Prod.fst_add, Prod.snd_add]
    push_cast
    have : ((P.1 : ℝ) + P.2 + n) - (P.1 + h.1 + (P.2 + h.2) + n) = -((h.1 : ℝ) + h.2) := by ring
    rw [this, abs_neg]
    exact abs_add_le _ _
  rw [h7] at h5
  have h9 : (n : ℝ) ^ 2 * d (fanPt T n (b, P)) (G b (cl (n ^ 2) (P + h).1) (cl (n ^ 2 * T) (P.1 + P.2 + n))) ≤
      |(h.1 : ℝ)| * D := by
    refine h2.trans ?_
    have h10 : 0 ≤ ((cl (n ^ 2 * T) (P.1 + P.2 + n) : ℕ) : ℝ) / (n ^ 2 * T) := by positivity
    have h11 := mul_le_mul_of_nonneg_right h5 hD0
    have h12 : 0 ≤ |((cl (n ^ 2) P.1 : ℕ) : ℝ) - (cl (n ^ 2) (P + h).1 : ℕ)| * D :=
      mul_nonneg (abs_nonneg _) hD0
    nlinarith
  have h10 : (n : ℝ) ^ 2 * d (G b (cl (n ^ 2) (P + h).1) (cl (n ^ 2 * T) (P.1 + P.2 + n)))
      (fanPt T n (b, P + h)) ≤ (|(h.1 : ℝ)| + |(h.2 : ℝ)|) * (D + w z m) := by
    refine h3.trans (mul_le_mul ?_ h4 (F.price.nonneg _ _) (by positivity))
    exact (div_le_self (abs_nonneg _) hT1).trans (h6.trans h8)
  have h11 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n : ℝ) ^ 2 by positivity)
  rw [mul_add] at h11
  have h12 : 0 ≤ |(h.2 : ℝ)| * D := by positivity
  unfold fanDist
  linarith

/-- A step in the direction (1,−1) "changes i only": it has length at most ρD. -/
theorem step_ii (F : IsFan K w x m z D T n d) (hT : 0 < T) (hn : 0 < n) (b : Bool) (i k : ℤ) (h0 : 0 ≤ i + k + n)
    (h1 : i + k + n ≤ n ^ 2 * T) :
    fanDist d T n (b, (i, k)) (b, (i + 1, k - 1)) ≤ (1 - (i + k + n) / (n ^ 2 * T)) * D := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have e : i + 1 + (k - 1) + n = i + k + n := by ring
  have h6 := F.G_i_le hn b (cl (n ^ 2) i) (cl (n ^ 2) (i + 1)) (cl (n ^ 2 * T) (i + k + n)) (cl_le _ _)
    (cl_le _ _) (cl_le _ _)
  rw [cl_window h0 h1] at h6
  rw [fanDist, fanPt_mk, fanPt_mk, e]
  refine h6.trans ?_
  have h7 : ((i : ℝ) + k + n) ≤ n ^ 2 * T := by exact_mod_cast h1
  have h8 : 0 ≤ 1 - ((i : ℝ) + k + n) / (n ^ 2 * T) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact h7
  apply mul_le_mul_of_nonneg_left _ h8
  calc _ ≤ 1 * D := mul_le_mul_of_nonneg_right (cl_succ _ i) (F.D_nonneg hn)
    _ = D := one_mul D

/-- "The distance from z gives" a lower bound for W_n: n²(ρL_i − ρ′L_i′) ≤ W_n(P(i,k), P(i′,k′)). -/
theorem from_z (F : IsFan K w x m z D T n d) (b : Bool) (i k i' k' : ℤ) (h0 : 0 ≤ i + k + n)
    (h1 : i + k + n ≤ n ^ 2 * T) (h0' : 0 ≤ i' + k' + n) (h1' : i' + k' + n ≤ n ^ 2 * T) :
    (n : ℝ) ^ 2 * ((1 - (i + k + n) / (n ^ 2 * T)) * fanLen d z n b i
      - (1 - (i' + k' + n) / (n ^ 2 * T)) * fanLen d z n b i') ≤ fanDist d T n (b, (i, k)) (b, (i', k')) := by
  have h6 := F.price.triangle (FanPts.old z) (fanPt T n (b, (i', k'))) (fanPt T n (b, (i, k)))
  rw [fanPt_mk, fanPt_mk, F.z_G _ _ _ (cl_le _ _), F.z_G _ _ _ (cl_le _ _), cl_window h0 h1,
    cl_window h0' h1'] at h6
  rw [fanDist, fanLen, fanLen, fanPt_mk, fanPt_mk, F.price.symm (G b (cl (n ^ 2) i) (cl (n ^ 2 * T) (i + k + n)))
    (G b (cl (n ^ 2) i') (cl (n ^ 2 * T) (i' + k' + n)))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- A step in the direction (0,1) has length at most θL_i. -/
theorem step_iii (F : IsFan K w x m z D T n d) (hn : 0 < n) (b : Bool) (i k : ℤ) (h0 : 0 ≤ i + k + n)
    (h1 : i + k + 1 + n ≤ n ^ 2 * T) :
    fanDist d T n (b, (i, k)) (b, (i, k + 1)) ≤ fanLen d z n b i / T := by
  have e : i + (k + 1) + n = i + k + 1 + n := by ring
  have h6 := F.G_j_le hn b (cl (n ^ 2) i) (cl (n ^ 2 * T) (i + k + n)) (cl (n ^ 2 * T) (i + (k + 1) + n))
    (cl_le _ _) (cl_le _ _)
  rw [cl_window h0 (by linarith), cl_window (by rw [e]; linarith) (by rw [e]; exact h1)] at h6
  rw [fanDist, fanLen, fanPt_mk, fanPt_mk]
  refine h6.trans (le_of_eq ?_)
  push_cast
  have : (i : ℝ) + k + n - (i + (k + 1) + n) = -1 := by ring
  rw [this, abs_neg, abs_one]
  ring

theorem fanLen_zero (F : IsFan K w x m z D T n d) (b : Bool) : fanLen d z n b 0 = w z (x b) := by
  rw [fanLen, cl_zero, F.z_γ_zero]

theorem fanLen_last (F : IsFan K w x m z D T n d) (b : Bool) : fanLen d z n b (n ^ 2) = w z m := by
  rw [fanLen, cl_sq, F.z_γ_last]

theorem fanLen_nonneg (F : IsFan K w x m z D T n d) (b : Bool) (i : ℤ) : 0 ≤ fanLen d z n b i :=
  F.price.nonneg _ _

theorem fanLen_le (F : IsFan K w x m z D T n d) (hn : 0 < n) (b : Bool) (i : ℤ) : fanLen d z n b i ≤ D + w z m :=
  F.z_γ_le hn b _ (cl_le _ _)

theorem fanLen_step (F : IsFan K w x m z D T n d) (hn : 0 < n) (b : Bool) (i : ℤ) :
    |(n : ℝ) ^ 2 * (fanLen d z n b (i + 1) - fanLen d z n b i)| ≤ D := by
  have h1 := F.γ_le hn b (cl (n ^ 2) i) (cl (n ^ 2) (i + 1)) (cl_le _ _) (cl_le _ _)
  have h2 : |((cl (n ^ 2) i : ℕ) : ℝ) - (cl (n ^ 2) (i + 1) : ℕ)| * D ≤ D := by
    calc _ ≤ 1 * D := mul_le_mul_of_nonneg_right (cl_succ _ i) (F.D_nonneg hn)
      _ = D := one_mul D
  have h3 := F.price.triangle (FanPts.old z) (γ b (cl (n ^ 2) i)) (γ b (cl (n ^ 2) (i + 1)))
  have h4 := F.price.triangle (FanPts.old z) (γ b (cl (n ^ 2) (i + 1))) (γ b (cl (n ^ 2) i))
  rw [F.price.symm (γ b (cl (n ^ 2) (i + 1))) (γ b (cl (n ^ 2) i))] at h4
  have h5 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  unfold fanLen
  rw [abs_le]
  constructor <;> nlinarith

theorem fanPot_sub_le (F : IsFan K w x m z D T n d) (b : Bool) (P P' : ℤ × ℤ) :
    (n : ℝ) ^ 2 * (fanPot d x T n b P - fanPot d x T n b P') ≤ fanDist d T n (b, P) (b, P') := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := F.price.triangle (FanPts.old (x b)) (fanPt T n (b, P')) (fanPt T n (b, P))
  rw [F.price.symm (fanPt T n (b, P')) (fanPt T n (b, P))] at this
  unfold fanPot
  linarith

/-- "Steps in the direction (1,0) lead to a common end": the two ends have distance 0, so their distances from x and v add
up to at least |xv|. -/
theorem fanPot_last (F : IsFan K w x m z D T n d) (k : ℤ) :
    w (x true) (x false) ≤ fanPot d x T n true (n ^ 2, k) + fanPot d x T n false (n ^ 2, k) := by
  rw [fanPot, fanPot, fanPt_mk, fanPt_mk, cl_sq]
  have h10 := F.price.triangle (FanPts.old (x true)) (G true (n ^ 2) (cl (n ^ 2 * T) ((n : ℤ) ^ 2 + k + n)))
    (FanPts.old (x false))
  rw [F.old, dist_congr_of_zero F.price (F.G_last _ (cl_le _ _)), F.price.symm (G false _ _)] at h10
  exact h10

/-- The steps in the direction (1,0) start "from a point within O(1/n) of x, respectively v". -/
theorem fanPot_zero (F : IsFan K w x m z D T n d) (b : Bool) (k : ℤ) (h0 : 0 ≤ k + n) (h1 : k + n ≤ n ^ 2 * T) :
    fanPot d x T n b (0, k) ≤ (k + n) / (n ^ 2 * T) * w z (x b) := by
  have h6 := F.G_γ b 0 _ (cl_le (n ^ 2 * T) (0 + k + n))
  rw [cl_window (by linarith) (by linarith), F.z_γ_zero] at h6
  have h8 : d (FanPts.old (x b)) (γ b 0) = 0 := by rw [F.price.symm, F.γ_zero]
  rw [fanPot, fanPt_mk, cl_zero, dist_congr_of_zero F.price h8, F.price.symm]
  refine h6.trans (le_of_eq ?_)
  push_cast
  ring

end IsFan

/-- The display of claim (iv): "Let L′ = L_{i+S}, L = L_i; for n ≥ AS the new j is not negative. The distance from z gives
W(P, P + S(1,−1−A)) ≥ |n²ρ(L′ − L) + ASθL′|." Here P = P(i,k), j = i + k + n ≥ AS, ρ = 1 − jθ/n² and θ = 1/T. -/
theorem thm_cn_iv_step {x : Bool → Y} {m z : Y} {D : ℝ} {T n : ℕ} {d : FanPts Y → FanPts Y → ℝ}
    (F : IsFan K w x m z D T n d) (hT : 0 < T) (hn : 0 < n) (b : Bool) (i k : ℤ) (A S : ℕ)
    (h0 : ((A * S : ℕ) : ℤ) ≤ i + k + n) (h1 : i + k + n ≤ n ^ 2 * T) :
    |(n : ℝ) ^ 2 * ((1 - (i + k + n) / (n ^ 2 * T)) * (fanLen d z n b (i + S) - fanLen d z n b i))
        + A * S * (1 / T) * fanLen d z n b (i + S)| ≤
      fanDist d T n (b, (i, k)) (b, (i + S, k - S - (A * S : ℕ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have k0 : 0 ≤ i + k + n := le_trans (Int.natCast_nonneg _) h0
  have k2 : (0 : ℤ) ≤ (i + S) + (k - S - (A * S : ℕ)) + n := by linarith
  have k3 : (i + S) + (k - S - (A * S : ℕ)) + n ≤ n ^ 2 * T := by linarith [Int.natCast_nonneg (A * S)]
  have g1 := F.from_z b (i + S) (k - S - (A * S : ℕ)) i k k2 k3 k0 h1
  have g2 := F.from_z b i k (i + S) (k - S - (A * S : ℕ)) k0 h1 k2 k3
  rw [F.fanDist_price.symm] at g1
  push_cast at g1 g2
  have e1 : 1 - ((i : ℝ) + S + (k - S - A * S) + n) / (n ^ 2 * T) =
      1 - (i + k + n) / (n ^ 2 * T) + A * S / (n ^ 2 * T) := by ring
  have e2 : (n : ℝ) ^ 2 * (A * S / (n ^ 2 * T)) = A * S * (1 / T) := by field_simp
  rw [e1] at g1 g2
  rw [abs_le, ← e2]
  constructor
  · refine le_trans (neg_le_neg g2) (le_of_eq ?_)
    ring
  · refine le_trans (le_of_eq ?_) g1
    ring

end Paper
