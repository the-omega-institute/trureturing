/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Paper/Groups
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Paper/Groups
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Paper.Groups. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Groups.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Paper.GroupWindows

set_option autoImplicit false

namespace Paper

open Finset Filter Nc.Flag
open Nc.Tower (U x lo hi)

section Poincare

variable {μ : ℕ} {s : ℝ} {h : ℕ} {Z : Type} [MetricSpace Z] [Cat.CN Z] (A : IsoAct (U h) Z)

/-- F(z) = ∑_i r_i², r_i = |z Q_iz|, Q_i the projection for the window [iu, iu+2u), i < L. -/
noncomputable def windowSum (u L : ℕ) (z : Z) : ℝ := ∑ i : Fin L, dist z ((A.W (i.1 * u) (2 * u)).P z) ^ 2

theorem windowSum_nonneg (u L : ℕ) (z : Z) : 0 ≤ windowSum A u L z := sum_nonneg fun _ _ => sq_nonneg _

theorem window_le {u L : ℕ} (hh : (L + 1) * u = h) (a : Fin L) : a.1 * u + 2 * u ≤ h := by
  rw [← hh]
  calc a.1 * u + 2 * u = (a.1 + 2) * u := by ring
    _ ≤ (L + 1) * u := Nat.mul_le_mul_right u (by omega)

/-- The proof of Theorem thm:poincare: "For neighbours Lemma lem:angle allows c(r_i²+r_{i′}²) more", so
∑_{i,i′} |Q_iz Q_{i′}z|² ≤ 2(L−1+2c)F(z). -/
theorem thm_poincare_pairs (hμ : 2 ≤ μ) (hs : 1 ≤ s) (hsm : s ^ 2 < μ) (hA : ∀ z, Contr (A.len z) μ s) {u L : ℕ}
    {ζ c : ℝ} (hu : 2 ≤ u) (hh : (L + 1) * u = h) (hζ : 0 ≤ ζ)
    (hC : 4 * windowConst μ s (3 * u) ≤ ζ ^ 2 * ((u : ℝ) - 1) ^ 2) (hζ1 : ζ ≤ 1)
    (hcζ : 1 - c ^ 2 ≤ (1 - ζ) ^ 2) (hc0 : 0 < c) (z : Z) :
    ∑ a : Fin L, ∑ b : Fin L, dist ((A.W (a.1 * u) (2 * u)).P z) ((A.W (b.1 * u) (2 * u)).P z) ^ 2 ≤
      2 * ((L : ℝ) - (1 - 2 * c)) * windowSum A u L z := by
  set Q : Fin L → Z → Z := fun a z => (A.W (a.1 * u) (2 * u)).P z with hQ
  show ∑ a, ∑ b, dist (Q a z) (Q b z) ^ 2 ≤ _
  have hwin := window_le hh (L := L)
  have hpair : ∀ (z : Z) (a b : Fin L), a.1 < b.1 → dist (Q a z) (Q b z) ^ 2 ≤
      dist z (Q a z) ^ 2 + dist z (Q b z) ^ 2 +
        if b.1 = a.1 + 1 then c * (dist z (Q a z) ^ 2 + dist z (Q b z) ^ 2) else 0 := by
    intro z a b hab
    split_ifs with hb
    · have h3 : a.1 * u + 3 * u ≤ h := by
        have := hwin b
        rw [hb] at this
        nlinarith
      have h1 := lem_angle A hμ hs hsm hA hu h3 hζ hC hζ1 hcζ hc0 z
      rw [show a.1 * u + u = b.1 * u by rw [hb]; ring] at h1
      have h2 : 2 * c * (dist z (Q a z) * dist z (Q b z)) ≤
          c * (dist z (Q a z) ^ 2 + dist z (Q b z) ^ 2) := by
        nlinarith [sq_nonneg (dist z (Q a z) - dist z (Q b z))]
      exact h1.trans (by linarith)
    · have h3 : a.1 * u + 2 * u ≤ b.1 * u := by
        calc a.1 * u + 2 * u = (a.1 + 2) * u := by ring
          _ ≤ b.1 * u := Nat.mul_le_mul_right u (by omega)
      rw [add_zero]
      exact thm_poincare_far A h3 (hwin b) z
  have hpair2 : ∀ (z : Z) (a b : Fin L), dist (Q a z) (Q b z) ^ 2 ≤
      (if a = b then 0 else dist z (Q a z) ^ 2 + dist z (Q b z) ^ 2) +
        ((if b.1 = a.1 + 1 then c * (dist z (Q a z) ^ 2 + dist z (Q b z) ^ 2) else 0) +
          if a.1 = b.1 + 1 then c * (dist z (Q a z) ^ 2 + dist z (Q b z) ^ 2) else 0) := by
    intro z a b
    rcases lt_trichotomy a.1 b.1 with hab | hab | hab
    · rw [if_neg (fun h => by rw [h] at hab; exact lt_irrefl _ hab),
        if_neg (show ¬ a.1 = b.1 + 1 by omega), add_zero]
      exact hpair z a b hab
    · have : a = b := Fin.ext hab
      subst this
      simp
    · rw [if_neg (fun h => by rw [h] at hab; exact lt_irrefl _ hab),
        if_neg (show ¬ b.1 = a.1 + 1 by omega), zero_add, dist_comm]
      have := hpair z b a hab
      rw [add_comm (dist z (Q b z) ^ 2)] at this
      exact this
  have hnb : ∀ (r : Fin L → ℝ) (_ : ∀ a, 0 ≤ r a), ∑ a : Fin L, ∑ b : Fin L,
      (if b.1 = a.1 + 1 then c * (r a + r b) else 0) ≤ 2 * c * ∑ a, r a := by
    intro r hr
    have e1 : ∀ a : Fin L, ∑ b : Fin L, (if b.1 = a.1 + 1 then c * r a else 0) ≤ c * r a := by
      intro a
      by_cases ha : a.1 + 1 < L
      · rw [sum_eq_single (⟨a.1 + 1, ha⟩ : Fin L)]
        · simp
        · intro b _ hb
          rw [if_neg]
          intro h1
          exact hb (Fin.ext h1)
        · simp
      · rw [sum_eq_zero]
        · exact mul_nonneg hc0.le (hr a)
        · intro b _
          rw [if_neg]
          have := b.2
          omega
    have e2 : ∀ b : Fin L, ∑ a : Fin L, (if b.1 = a.1 + 1 then c * r b else 0) ≤ c * r b := by
      intro b
      by_cases hb : 1 ≤ b.1
      · rw [sum_eq_single (⟨b.1 - 1, by omega⟩ : Fin L)]
        · rw [if_pos (by simp only; omega)]
        · intro a _ ha
          rw [if_neg]
          intro h1
          apply ha
          apply Fin.ext
          simp only
          omega
        · simp
      · rw [sum_eq_zero]
        · exact mul_nonneg hc0.le (hr b)
        · intro a _
          rw [if_neg]
          omega
    have e3 : ∀ a b : Fin L, (if b.1 = a.1 + 1 then c * (r a + r b) else 0) =
        (if b.1 = a.1 + 1 then c * r a else 0) + if b.1 = a.1 + 1 then c * r b else 0 := by
      intro a b
      split_ifs
      · ring
      · simp
    simp only [e3, sum_add_distrib]
    rw [sum_comm (f := fun a b : Fin L => if b.1 = a.1 + 1 then c * r b else 0)]
    have e4 := sum_le_sum fun a (_ : a ∈ univ) => e1 a
    have e5 := sum_le_sum fun b (_ : b ∈ univ) => e2 b
    rw [← mul_sum] at e4 e5
    linarith
  set r : Fin L → ℝ := fun a => dist z (Q a z) ^ 2 with hr
  have hr0 : ∀ a, 0 ≤ r a := fun a => sq_nonneg _
  have h1 : ∑ a : Fin L, ∑ b : Fin L, (if a = b then (0 : ℝ) else r a + r b) =
      2 * ((L : ℝ) - 1) * ∑ a, r a := by
    have e1 : ∀ a b : Fin L, (if a = b then (0 : ℝ) else r a + r b) =
        (r a + r b) - if a = b then 2 * r a else 0 := by
      intro a b
      split_ifs with hab
      · rw [hab]; ring
      · ring
    simp only [e1, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum]
    ring
  have h2 := hnb r hr0
  have h3 : ∑ a : Fin L, ∑ b : Fin L, (if a.1 = b.1 + 1 then c * (r a + r b) else 0) ≤
      2 * c * ∑ a, r a := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h2
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [add_comm (r b)]
  calc ∑ a, ∑ b, dist (Q a z) (Q b z) ^ 2 ≤ _ :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => hpair2 z a b
    _ = ∑ a : Fin L, ∑ b : Fin L, (if a = b then (0 : ℝ) else r a + r b) +
        (∑ a : Fin L, ∑ b : Fin L, (if b.1 = a.1 + 1 then c * (r a + r b) else 0) +
          ∑ a : Fin L, ∑ b : Fin L, (if a.1 = b.1 + 1 then c * (r a + r b) else 0)) := by
        simp only [sum_add_distrib]
        rfl
    _ ≤ _ := by
        rw [h1]
        show _ ≤ 2 * ((L : ℝ) - (1 - 2 * c)) * ∑ a, r a
        linarith

/-- The proof of Theorem thm:poincare: for the barycenter b of the points Q_iz, "F(b) ≤ ∑_i|b Q_iz|² ≤ (1 − (1−2c)/L)F(z)
and L|zb|² ≤ F(z) − F(b)", by Lemma lem:toolkit(c). -/
theorem thm_poincare_step (hμ : 2 ≤ μ) (hs : 1 ≤ s) (hsm : s ^ 2 < μ) (hA : ∀ z, Contr (A.len z) μ s) {u L : ℕ}
    {ζ c : ℝ} (hu : 2 ≤ u) (hL : 1 ≤ L) (hh : (L + 1) * u = h) (hζ : 0 ≤ ζ)
    (hC : 4 * windowConst μ s (3 * u) ≤ ζ ^ 2 * ((u : ℝ) - 1) ^ 2) (hζ1 : ζ ≤ 1)
    (hcζ : 1 - c ^ 2 ≤ (1 - ζ) ^ 2) (hc0 : 0 < c) (z : Z) :
    ∃ b, windowSum A u L b ≤ (1 - (1 - 2 * c) / L) * windowSum A u L z ∧
      (L : ℝ) * dist z b ^ 2 ≤ windowSum A u L z - windowSum A u L b := by
  set Q : Fin L → Z := fun a => (A.W (a.1 * u) (2 * u)).P z with hQ
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨b, hb⟩ := (lem_toolkit (Y := Z)).2.2.1.1 L Q hL
  have h1 : 2 * ((L : ℝ) * ∑ i, dist b (Q i) ^ 2) ≤ ∑ i, ∑ j, dist (Q i) (Q j) ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => hb (Q i))
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      sum_congr rfl fun i _ => congrArg (· ^ 2) (dist_comm (Q i) b)]
    ring
  have h2 := h1.trans (thm_poincare_pairs A hμ hs hsm hA hu hh hζ hC hζ1 hcζ hc0 z)
  have h3 : ∑ i, dist b (Q i) ^ 2 ≤ (1 - (1 - 2 * c) / L) * windowSum A u L z := by
    refine le_of_mul_le_mul_left ?_ hLr
    have e : (L : ℝ) * ((1 - (1 - 2 * c) / L) * windowSum A u L z) = (L - (1 - 2 * c)) * windowSum A u L z := by
      field_simp
    rw [e]
    linarith
  have h4 : windowSum A u L b ≤ ∑ i, dist b (Q i) ^ 2 :=
    sum_le_sum fun a _ => pow_le_pow_left₀ dist_nonneg
      ((projection_nearest _ b).2.1 _ (IsoAct.P_fix _ z)) 2
  refine ⟨b, h4.trans h3, ?_⟩
  have h5 := hb z
  have e : windowSum A u L z = ∑ i, dist z (Q i) ^ 2 := rfl
  linarith

/-- The proof of Theorem thm:poincare: "Iterate: F decreases geometrically and the steps add up to at most
2√(F(z)/(1−2c)), so the points converge to one fixed by every window, hence by U_h. So |z P_{[0,h)}z|² ≤ 4F(z)/(1−2c)." -/
theorem thm_poincare_limit (hμ : 2 ≤ μ) (hs : 1 ≤ s) (hsm : s ^ 2 < μ) (hA : ∀ z, Contr (A.len z) μ s) {u L : ℕ}
    {ζ c : ℝ} (hu : 2 ≤ u) (hL : 1 ≤ L) (hh : (L + 1) * u = h) (hζ : 0 ≤ ζ)
    (hC : 4 * windowConst μ s (3 * u) ≤ ζ ^ 2 * ((u : ℝ) - 1) ^ 2) (hζ1 : ζ ≤ 1)
    (hcζ : 1 - c ^ 2 ≤ (1 - ζ) ^ 2) (hc0 : 0 < c) (hc : c < 1 / 2) (z : Z) :
    ∃ y, A.Fix y ∧ dist z y ^ 2 ≤ 4 / (1 - 2 * c) * windowSum A u L z := by
  choose b hb1 hb2 using thm_poincare_step A hμ hs hsm hA hu hL hh hζ hC hζ1 hcζ hc0
  set F := windowSum A u L with hF
  have hF0 : ∀ z, 0 ≤ F z := windowSum_nonneg A u L
  set δ := 1 - 2 * c with hδ
  have hδ0 : 0 < δ := by linarith
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hq0 : 0 ≤ 1 - δ / L := by
    have : δ / L ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  have hq1 : 1 - δ / L < 1 := by
    have : 0 < δ / L := by positivity
    linarith
  set y : ℕ → Z := fun n => b^[n] z with hy
  have hys : ∀ n, y (n + 1) = b (y n) := fun n => Function.iterate_succ_apply' b n z
  set X : ℕ → ℝ := fun n => 2 / √δ * √(F (y n)) with hX
  have hstep : ∀ n, dist (y n) (y (n + 1)) ≤ X n - X (n + 1) := by
    intro n
    rw [hys, hX]
    simp only [hys, ← mul_sub]
    exact step_num (L := (L : ℝ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hLr hδ0
      (by rw [Real.sq_sqrt (hF0 _), Real.sq_sqrt (hF0 _)]; exact hb1 _)
      (by rw [Real.sq_sqrt (hF0 _), Real.sq_sqrt (hF0 _)]; exact hb2 _)
  have htot : ∀ n m, n ≤ m → dist (y n) (y m) ≤ X n - X m := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have := dist_triangle (y n) (y m) (y (m + 1))
      linarith [hstep m]
  have hX0 : ∀ n, 0 ≤ X n := fun n => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hgeo : ∀ n, F (y n) ≤ (1 - δ / L) ^ n * F z := by
    intro n
    induction n with
    | zero => simp [hy]
    | succ n ih =>
      rw [hys, pow_succ']
      refine (hb1 _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hq0
  have hF0lim : Tendsto (fun n => F (y n)) atTop (nhds 0) := by
    refine squeeze_zero (fun n => hF0 _) hgeo ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (F z)
  have hX0lim : Tendsto X atTop (nhds 0) := by
    simpa using (hF0lim.sqrt).const_mul (2 / √δ)
  have hcauchy : CauchySeq y :=
    cauchySeq_of_le_tendsto_0' X (fun n m hnm => (htot n m hnm).trans (by linarith [hX0 m])) hX0lim
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y₀, ?_, ?_⟩
  · -- F is continuous, so the limit is fixed by every window
    have hcont : Continuous F := by
      rw [hF]
      unfold windowSum
      refine continuous_finsetSum _ fun a _ => Continuous.pow ?_ 2
      refine (LipschitzWith.of_le_add fun x w => ?_).continuous
      have h1 := (projection_nearest (A.W (a.1 * u) (2 * u)) x).2.1 _ (IsoAct.P_fix _ w)
      have h2 := dist_triangle x w ((A.W (a.1 * u) (2 * u)).P w)
      linarith
    have hlim : F y₀ = 0 := tendsto_nhds_unique ((hcont.tendsto y₀).comp hy₀) hF0lim
    have hfix : ∀ a : Fin L, (A.W (a.1 * u) (2 * u)).Fix y₀ := fun a => by
      have h1 : dist y₀ ((A.W (a.1 * u) (2 * u)).P y₀) ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hlim a (mem_univ a)
      rw [dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)]
      exact IsoAct.P_fix _ _
    let H : Subgroup (U h) :=
      { carrier := {g | A.act g y₀ = y₀}
        one_mem' := A.one' y₀
        mul_mem' := fun {g g'} hg hg' => by
          show A.act (g * g') y₀ = y₀
          rw [A.mul', show A.act g' y₀ = y₀ from hg', show A.act g y₀ = y₀ from hg]
        inv_mem' := fun {g} hg => by
          show A.act g⁻¹ y₀ = y₀
          conv_lhs => rw [← show A.act g y₀ = y₀ from hg]
          rw [← A.mul', inv_mul_cancel, A.one'] }
    refine fun g => mem_of_x H (fun j => ?_) g
    show A.act (x h j) y₀ = y₀
    have hjlt := j.2
    obtain ⟨j, hj⟩ := j
    simp only at hjlt ⊢
    have h3 : ∃ a : Fin L, a.1 * u ≤ j ∧ j + 2 ≤ a.1 * u + 2 * u := by
      by_cases hj2 : j < u
      · refine ⟨⟨0, by omega⟩, by simp, ?_⟩
        simp only [zero_mul, zero_add]
        omega
      · have hdiv := Nat.div_add_mod (j - (u - 1)) u
        have hmod := Nat.mod_lt (j - (u - 1)) (show 0 < u by omega)
        refine ⟨⟨(j - (u - 1)) / u, ?_⟩, ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega)]
          have : (L + 1) * u = L * u + u := by ring
          omega
        · simp only
          rw [mul_comm]
          omega
        · simp only
          rw [mul_comm]
          omega
    obtain ⟨a, ha1, ha2⟩ := h3
    have he := A.e_zero (hfix a) ha1 ha2 (window_le hh a)
    unfold IsoAct.e at he
    rw [dif_pos hj] at he
    exact (dist_eq_zero.1 he).symm
  · have h1 : dist z y₀ ≤ X 0 := le_of_tendsto' ((tendsto_const_nhds (x := z)).dist hy₀) fun n => by
      have := htot 0 n (Nat.zero_le n)
      simp only [hy, Function.iterate_zero, id_eq] at this
      linarith [hX0 n]
    calc dist z y₀ ^ 2 ≤ X 0 ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
      _ = 4 / δ * F z := by
        simp only [hX, hy, Function.iterate_zero, id_eq]
        rw [mul_pow, div_pow, Real.sq_sqrt hδ0.le, Real.sq_sqrt (hF0 z)]
        norm_num

/-- The proof of Theorem thm:poincare: "(eq:window) for n = 2u, each generator lying in at most two windows, bounds
F(z) by 2C(2u) ∑_j e_j(z)²." -/
theorem thm_poincare_windows (hμ : 2 ≤ μ) (hs : 1 ≤ s) (hsm : s ^ 2 < μ) (hA : ∀ z, Contr (A.len z) μ s) {u L : ℕ}
    (hu : 2 ≤ u) (hh : (L + 1) * u = h) (z : Z) :
    windowSum A u L z ≤ 2 * windowConst μ s (2 * u) * ∑ j ∈ range (h - 1), A.e j z ^ 2 := by
  set Q : Fin L → Z → Z := fun a z => (A.W (a.1 * u) (2 * u)).P z with hQ
  set F : Z → ℝ := windowSum A u L with hF
  set C₂ := windowConst μ s (2 * u) with hC₂d
  have hwin := window_le hh (L := L)
  have h1 : ∀ a : Fin L, dist z (Q a z) ^ 2 ≤ C₂ * ∑ j ∈ range (h - 1),
      if a.1 * u ≤ j ∧ j + 1 < a.1 * u + 2 * u then A.e j z ^ 2 else 0 := by
    intro a
    refine (eq_window A hμ hs hsm hA (hwin a) z).trans (le_of_eq ?_)
    rw [← sum_filter]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    have := hwin a
    ext j
    simp only [mem_Ico, mem_filter, mem_range]
    omega
  have h2 : F z ≤ C₂ * ∑ j ∈ range (h - 1), ∑ a : Fin L,
      if a.1 * u ≤ j ∧ j + 1 < a.1 * u + 2 * u then A.e j z ^ 2 else 0 := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun a _ => h1 a
  refine h2.trans ?_
  rw [mul_comm 2 C₂, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (windowConst_nonneg μ s _)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h3 : (univ.filter fun a : Fin L => a.1 * u ≤ j ∧ j + 1 < a.1 * u + 2 * u).card ≤ 2 := by
    have hsub : (univ.filter fun a : Fin L => a.1 * u ≤ j ∧ j + 1 < a.1 * u + 2 * u).image
        (fun a => a.1) ⊆ {j / u - 1, j / u} := by
      intro k hk
      simp only [mem_image, mem_filter, mem_univ, true_and] at hk
      obtain ⟨a, ⟨ha1, ha2⟩, rfl⟩ := hk
      have h4 : a.1 ≤ j / u := (Nat.le_div_iff_mul_le (by omega)).2 ha1
      have h5 : j / u < a.1 + 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        calc j < a.1 * u + 2 * u := by omega
          _ = (a.1 + 2) * u := by ring
      simp only [mem_insert, mem_singleton]
      omega
    calc _ = ((univ.filter fun a : Fin L => a.1 * u ≤ j ∧ j + 1 < a.1 * u + 2 * u).image
        (fun a => a.1)).card := (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ ({j / u - 1, j / u} : Finset ℕ).card := card_le_card hsub
      _ ≤ 2 := card_le_two
  exact_mod_cast h3

/-- The Poincaré bound for every isometric action of U_h, h = lu, on a CAT(0) space with contracting lengths, from the
proof of Theorem thm:poincare, with ζ = 1/32 and c = 1/4: "|z,gz| ≤ 2|z P_{[0,h)}z|", so E_g|z,gz|² ≤ 32C(2u)/(1−2c) ∑_j e_j(z)². -/
theorem thm_poincare_action (hμ : 2 ≤ μ) (hs : 1 ≤ s) (hsm : s ^ 2 < μ) (hA : ∀ z, Contr (A.len z) μ s) {u l : ℕ}
    (hu : 2 ≤ u) (hl : 2 ≤ l) (hh : l * u = h)
    (hC : 4 * windowConst μ s (3 * u) ≤ (1 / 32) ^ 2 * ((u : ℝ) - 1) ^ 2) (z : Z) :
    (∑ g, dist z (A.act g z) ^ 2) / Fintype.card (U h) ≤
      32 * windowConst μ s (2 * u) / (1 - 2 * (1 / 4)) * ∑ j, dist z (A.act (x h j) z) ^ 2 := by
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
  obtain ⟨y, hy, hy2⟩ := thm_poincare_limit A hμ hs hsm hA hu (by omega) hh (by norm_num) hC (by norm_num)
    (c := 1 / 4) (by norm_num) (by norm_num) (by norm_num) z
  have hw := thm_poincare_windows A hμ hs hsm hA hu hh z
  have hd : ∀ g, dist z (A.act g z) ^ 2 ≤ 4 * dist z y ^ 2 := fun g => by
    have h1 := dist_triangle z y (A.act g z)
    have h2 : dist y (A.act g z) = dist z y := by
      conv_lhs => rw [← hy g]
      rw [A.iso', dist_comm]
    rw [h2] at h1
    calc dist z (A.act g z) ^ 2 ≤ (2 * dist z y) ^ 2 := pow_le_pow_left₀ dist_nonneg (by linarith) 2
      _ = _ := by ring
  have hsum : ∑ j ∈ range (h - 1), A.e j z ^ 2 = ∑ j, dist z (A.act (x h j) z) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => A.e j z ^ 2)]
    refine sum_congr rfl fun j _ => ?_
    unfold IsoAct.e
    rw [dif_pos j.2]
  rw [hsum] at hw
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine (sum_le_card_nsmul univ _ _ fun g _ => hd g).trans ?_
  rw [card_univ, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_num at hy2 ⊢
  linarith

end Poincare

/-- The proof of Theorem thm:poincare: "Since C(n) = o(n²), some u has 4C(3u) ≤ (u−1)²/32²; fix it." -/
theorem thm_poincare_size {μ : ℕ} {s : ℝ} (hμ : 2 ≤ μ) (hs : 1 ≤ s) (hsm : s ^ 2 < μ) :
    ∃ u : ℕ, 2 ≤ u ∧ 4 * windowConst μ s (3 * u) ≤ (1 / 32) ^ 2 * ((u : ℝ) - 1) ^ 2 := by
  obtain ⟨n₀, hn⟩ := eventually_atTop.1
    ((lem_first hμ hs hsm).1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (36 * 4096) by norm_num)))
  refine ⟨n₀ + 2, by omega, ?_⟩
  have h1 := hn (3 * (n₀ + 2)) (by omega)
  have hpos : (0 : ℝ) < ((3 * (n₀ + 2) : ℕ) : ℝ) ^ 2 := by positivity
  rw [div_lt_iff₀ hpos] at h1
  rw [windowConst]
  push_cast at h1 ⊢
  nlinarith [show (0 : ℝ) ≤ n₀ from Nat.cast_nonneg _]

/-- **Paper: Theorem thm:poincare.** "There are u ≥ 2 and C₀ such that for every l ≥ 2, h = lu, and every price on U_h,
E_{g,k}|k,gk|² ≤ C₀ ∑_{j<h−1} E_k|k,x_jk|²." In the proof Z = L²(U_h,Y) has the sum for the mean; this scales all
distances by one factor. C₀ = 32C(2u)/(1−2c). -/
theorem thm_poincare {K : Type} [Field K] (hK : Contracting K) :
    ∃ u : ℕ, 2 ≤ u ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ l : ℕ, 2 ≤ l → ∀ w : U (l * u) → U (l * u) → ℝ, Nc.Price.IsPrice K w →
      (∑ g, ∑ k, w k (g * k) ^ 2) / (Fintype.card (U (l * u)) : ℝ) ^ 2 ≤
        C₀ * ∑ j, (∑ k, w k (x (l * u) j * k) ^ 2) / (Fintype.card (U (l * u)) : ℝ) := by
  obtain ⟨μ, s, hμ, hs, hsm, hcase⟩ := hK
  obtain ⟨u, hu, hC⟩ := thm_poincare_size hμ hs hsm
  refine ⟨u, hu, 32 * windowConst μ s (2 * u) / (1 - 2 * (1 / 4)),
    div_nonneg (by have := windowConst_nonneg μ s (2 * u); linarith) (by norm_num), fun l hl w hw => ?_⟩
  have hb : (0 : ℝ) < Fintype.card (U (l * u)) := by exact_mod_cast Fintype.card_pos
  obtain ⟨Y, hYm, hYc, f, hY, hf⟩ := prop_space hw
  have hCN : Cat.CN (PiLp 2 fun _ : U (l * u) => Y) := (lem_toolkit (Y := Y)).2.2.2.2.1 _
  have hA : ∀ z : PiLp 2 fun _ : U (l * u) => Y, Contr ((transAct (U (l * u)) Y).len z) μ s := by
    intro z
    obtain ⟨len, hlen, hcon⟩ := lengths_of_maps (by omega) (by linarith) hcase hY (fun k => z k)
    refine contracts_smul len _ (by omega) (c := √(Fintype.card (U (l * u)) : ℝ)) (fun g => ?_) hcon
    rw [hlen, Real.sqrt_div' _ hb.le, mul_div_cancel₀ _ (Real.sqrt_pos.2 hb).ne', IsoAct.len_val,
      ← Real.sqrt_sq (dist_nonneg (x := z) (y := (transAct (U (l * u)) Y).act g z)), transAct_dist]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [dist_comm])
  have h1 := thm_poincare_action (transAct (U (l * u)) Y) hμ hs hsm hA hu hl rfl hC (WithLp.toLp 2 f)
  have h2 : ∀ g : U (l * u), dist (WithLp.toLp 2 f : PiLp 2 fun _ : U (l * u) => Y)
      ((transAct (U (l * u)) Y).act g (WithLp.toLp 2 f)) ^ 2 = ∑ k, w k (g * k) ^ 2 := by
    intro g
    rw [transAct_dist]
    refine sum_congr rfl fun k _ => ?_
    show dist (f (g * k)) (f k) ^ 2 = _
    rw [dist_comm, hf]
  simp only [h2] at h1
  rw [pow_two, ← div_div, ← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 hb.le

/-- The inequality of Theorem thm:poincare for the numbers u and C₀: for every l ≥ 2, h = lu, and every price on U_h,
E_{g,k}|k,gk|² ≤ C₀ ∑_j E_k|k,x_jk|². -/
def PoincareBound (K : Type) [Field K] (u : ℕ) (C₀ : ℝ) : Prop :=
  ∀ l : ℕ, 2 ≤ l → ∀ w : U (l * u) → U (l * u) → ℝ, Nc.Price.IsPrice K w →
    (∑ g, ∑ k, w k (g * k) ^ 2) / (Fintype.card (U (l * u)) : ℝ) ^ 2 ≤
      C₀ * ∑ j, (∑ k, w k (x (l * u) j * k) ^ 2) / (Fintype.card (U (l * u)) : ℝ)

end Paper
