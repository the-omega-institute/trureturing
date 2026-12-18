/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/SelbergSharp
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg Sharp. -/

-- Copyright 2026 Steve Hubbard. SPDX-License-Identifier: Apache-2.0
-- Modified port of GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/Selberg/Sharp1.lean
--   PNTPort/Selberg/Sharp2.lean
--   PNTPort/Selberg/Sharp3.lean
--   PNTPort/Selberg/Sharp4.lean
--   PNTPort/Selberg/Sharp4b.lean
--   PNTPort/Selberg/Count.lean
--   PNTPort/Selberg/MeanSquare.lean
--   PNTPort/ExplicitPsi1/VonKoch2.lean
--   LZCesaroShort/Lemma7Proof.lean
--   LZCesaroShort/Lemma8Proof.lean
-- Modified by extracting the sharp bound with explicit zero-window and quotient remainder inputs.
-- License and notice: docs/reports/third-party/goldbach-lean/.
module

public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergAdditive
public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergRemainder
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted excerpts from Steve Hubbard's GoldbachLean, Apache-2.0.
-- Commit 05fe86a4649a4bb2728244a8805ec6bbc822d250. License and notice: docs/reports/third-party/goldbach-lean/.
@[expose] public section

namespace PetojevicTamura.SelbergPort

open Complex Finset MeasureTheory Filter Topology
open scoped ArithmeticFunction Chebyshev

local notation "ζ" => riemannZeta
noncomputable def Rg (M : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range (M + 1), Λ k * max 0 (u - k)

private lemma w1_eq_zero {x : ℝ} (hx : 1 ≤ x) : w1 x = 0 := by unfold w1; simp; linarith
private lemma w1_eq {x : ℝ} (hx : x ≤ 1) : w1 x = 1 - x := by unfold w1; simp; linarith

lemma tsum_w1 {M : ℝ} (hM : 0 < M) :
    ∑' n : ℕ, (Λ n : ℂ) * w1 (n / M) =
      ((∑ k ∈ range (⌊M⌋₊ + 1), Λ k * (1 - k / M) : ℝ) : ℂ) := by
  rw [tsum_eq_sum (s := range (⌊M⌋₊ + 1))]
  · push_cast
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    have hkM : (k : ℝ) ≤ M := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hk)
      (Nat.floor_le hM.le)
    rw [w1_eq (by rw [div_le_one hM]; exact hkM)]
    push_cast; ring
  · intro k hk
    rw [mem_range, not_lt] at hk
    have hkM : M ≤ k := by
      have := Nat.lt_floor_add_one M
      have h2 : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at h2; linarith
    rw [w1_eq_zero (by rw [le_div_iff₀ hM]; linarith)]
    simp

lemma Rg_eq {M : ℕ} {u : ℝ} (hu0 : 0 < u) (huM : u ≤ M) :
    ((Rg M u : ℝ) : ℂ) = (u : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * w1 (n / u) := by
  rw [tsum_w1 hu0, ← ofReal_mul, mul_sum]
  congr 1
  have hfl : ⌊u⌋₊ ≤ M := Nat.floor_le_of_le huM
  rw [Rg]
  symm
  apply sum_subset_zero_on_sdiff (range_subset_range.mpr (by omega))
  · intro k hk
    rw [Finset.mem_sdiff, mem_range, mem_range] at hk
    have : u ≤ k := by
      have h1 := Nat.lt_floor_add_one u
      have h2 : ((⌊u⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast not_lt.mp hk.2
      push_cast at h2; linarith
    rw [max_eq_left (by linarith)]; ring
  · intro k hk
    rw [mem_range] at hk
    have : (k : ℝ) ≤ u := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hk) (Nat.floor_le hu0.le)
    rw [max_eq_right (by linarith)]
    field_simp

lemma Rg_sub_ge {M : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (haM : a ≤ M) :
    (b - a) * ψ a ≤ Rg M b - Rg M a := by
  rw [Chebyshev.psi_eq_sum_Icc, mul_sum, Rg, Rg, ← sum_sub_distrib]
  have hsub : Icc 0 ⌊a⌋₊ ⊆ range (M + 1) := by
    intro k hk; rw [mem_Icc] at hk; rw [mem_range]
    have := Nat.floor_le_of_le (n := M) haM; omega
  calc ∑ k ∈ Icc 0 ⌊a⌋₊, (b - a) * Λ k
      = ∑ k ∈ Icc 0 ⌊a⌋₊, (Λ k * max 0 (b - k) - Λ k * max 0 (a - k)) := by
        apply sum_congr rfl; intro k hk
        rw [mem_Icc] at hk
        have hk' : (k : ℝ) ≤ a := le_trans (by exact_mod_cast hk.2) (Nat.floor_le ha)
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro k _ _
        rw [← mul_sub]
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (sub_nonneg.mpr (max_le_max le_rfl (by linarith)))

lemma Rg_sub_le {M : ℕ} {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ M) :
    Rg M b - Rg M a ≤ (b - a) * ψ b := by
  rw [Chebyshev.psi_eq_sum_Icc, mul_sum, Rg, Rg, ← sum_sub_distrib]
  have hsub : Icc 0 ⌊b⌋₊ ⊆ range (M + 1) := by
    intro k hk; rw [mem_Icc] at hk; rw [mem_range]
    have := Nat.floor_le_of_le (n := M) hbM; omega
  rw [← sum_subset hsub]
  · apply sum_le_sum; intro k _
    rw [← mul_sub, mul_comm (b - a)]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    have := abs_max_sub_max_le_abs (b - k) (a - k) 0
    rw [show b - k - (a - k) = b - a by ring, max_comm (b - k), max_comm (a - k)] at this
    exact (le_abs_self _).trans (this.trans (le_of_eq (abs_of_nonneg (by linarith))))
  · intro k _ hk
    rw [mem_Icc, not_and_or] at hk
    have hkb : b < k := by
      rcases hk with h | h
      · omega
      · exact (Nat.floor_lt (by linarith)).mp (not_le.mp h)
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring

lemma psi1_eq_Rg {x : ℝ} (hx : 0 < x) {M : ℕ} (h : x ≤ M) :
    psi1 x = ((Rg M x : ℝ) : ℂ) := by
  unfold psi1; rw [Rg_eq hx h]

/-- The mean of `ψ` over `[e^a, e^{a+η}]`. -/
noncomputable def Qr (a η : ℝ) : ℝ :=
  (Rg ⌈Real.exp (a + η)⌉₊ (Real.exp (a + η)) -
    Rg ⌈Real.exp (a + η)⌉₊ (Real.exp a)) / (Real.exp a * (Real.exp η - 1))

lemma exp_add_sub (a η : ℝ) : Real.exp (a + η) - Real.exp a = Real.exp a * (Real.exp η - 1) := by
  rw [Real.exp_add]; ring

lemma Qr_ge {a η : ℝ} (hη : 0 < η) : Chebyshev.psi (Real.exp a) ≤ Qr a η := by
  unfold Qr
  rw [le_div_iff₀ (den_pos hη), ← exp_add_sub, mul_comm]
  exact Rg_sub_ge (Real.exp_pos a).le
    (Real.exp_le_exp.mpr (by linarith))
    ((Real.exp_le_exp.mpr (by linarith)).trans (Nat.le_ceil _))

lemma Qr_le {a η : ℝ} (hη : 0 < η) : Qr a η ≤ Chebyshev.psi (Real.exp (a + η)) := by
  unfold Qr
  rw [div_le_iff₀ (den_pos hη), ← exp_add_sub, mul_comm]
  exact Rg_sub_le (Real.exp_pos a).le
    (Real.exp_le_exp.mpr (by linarith)) (Nat.le_ceil _)

lemma Qr_complex {a η : ℝ} (hη : 0 < η) : (Qr a η : ℂ) =
    (psi1 (Real.exp (a + η)) - psi1 (Real.exp a)) / ((Real.exp a * (Real.exp η - 1) : ℝ) : ℂ) := by
  have h1 := psi1_eq_Rg (Real.exp_pos (a + η)) (Nat.le_ceil (Real.exp (a + η)))
  have h2 := psi1_eq_Rg (Real.exp_pos a)
    ((Real.exp_le_exp.mpr (by linarith : a ≤ a + η)).trans (Nat.le_ceil (Real.exp (a + η))))
  rw [h1, h2, Qr]; push_cast; ring

lemma psi1_dec (w : ℝ) : psi1 (Real.exp w) =
    ((Real.exp (2 * w) / 2 - Real.exp w * Real.log (2 * Real.pi) : ℝ) : ℂ) - Zs w + Rem w := by
  unfold Rem Zs; ring

/-- **The decomposition of the difference quotient.** -/
lemma Qr_dec {a η : ℝ} (hη : 0 < η) : (Qr a η : ℂ) =
    ((Real.exp a * (Real.exp η + 1) / 2 - Real.log (2 * Real.pi) : ℝ) : ℂ) - Zq a η + Rq a η := by
  have hD := den_pos (a := a) hη
  have hD' : ((Real.exp a * (Real.exp η - 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hD.ne'
  rw [Qr_complex hη, psi1_dec, psi1_dec, Zq, Rq]
  have e : ((Real.exp (2 * (a + η)) / 2 - Real.exp (a + η) * Real.log (2 * Real.pi) : ℝ) : ℂ) -
      ((Real.exp (2 * a) / 2 - Real.exp a * Real.log (2 * Real.pi) : ℝ) : ℂ) =
      ((Real.exp a * (Real.exp η + 1) / 2 - Real.log (2 * Real.pi) : ℝ) : ℂ) *
        ((Real.exp a * (Real.exp η - 1) : ℝ) : ℂ) := by
    rw [show 2 * (a + η) = 2 * a + 2 * η by ring, Real.exp_add, Real.exp_add,
      show 2 * a = a + a by ring, show 2 * η = η + η by ring, Real.exp_add, Real.exp_add]
    push_cast; ring
  have e2 : (((Real.exp (2 * (a + η)) / 2 - Real.exp (a + η) * Real.log (2 * Real.pi) : ℝ) : ℂ) -
      Zs (a + η) + Rem (a + η)) -
      (((Real.exp (2 * a) / 2 - Real.exp a * Real.log (2 * Real.pi) : ℝ) : ℂ) - Zs a + Rem a) =
      ((Real.exp a * (Real.exp η + 1) / 2 - Real.log (2 * Real.pi) : ℝ) : ℂ) *
        ((Real.exp a * (Real.exp η - 1) : ℝ) : ℂ) - (Zs (a + η) - Zs a) + (Rem (a + η) - Rem a) := by
    linear_combination e
  rw [e2, add_div, sub_div, mul_div_cancel_right₀ _ hD']

noncomputable def Mp (a η : ℝ) : ℝ := Real.exp a * (Real.exp η + 1) / 2 - Real.log (2 * Real.pi)

lemma one_sub_exp_neg_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : 1 - Real.exp (-η) ≤ 2 * η := by
  have := Real.abs_exp_sub_one_le (x := -η) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
  rw [abs_neg, abs_of_nonneg h0, abs_sub_comm] at this
  exact (le_abs_self _).trans this

lemma Mp_hi {u δ η : ℝ} (hη0 : 0 < η) (hηδ : η ≤ δ) (hδ1 : δ ≤ 1) :
    |Mp (u + δ) η - Mp (u - η) η - (Real.exp (u + δ) - Real.exp u)| ≤ 4 * η * Real.exp u := by
  have e : Mp (u + δ) η - Mp (u - η) η - (Real.exp (u + δ) - Real.exp u) =
      Real.exp u * (Real.exp δ * (Real.exp η - 1) + (1 - Real.exp (-η))) / 2 := by
    unfold Mp
    rw [show u - η = u + -η by ring, Real.exp_add, Real.exp_add]
    have h : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-(Real.exp u) / 2) * h
  rw [e]
  have h1 := exp_sub_one_le hη0.le (hηδ.trans hδ1)
  have h2 := one_sub_exp_neg_le hη0.le (hηδ.trans hδ1)
  have h3 := exp_le_three hδ1
  have h4 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
  have h5 : 0 ≤ 1 - Real.exp (-η) := by
    have : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hu := Real.exp_pos u
  have hd := Real.exp_pos δ
  rw [abs_of_nonneg (by positivity)]
  have : Real.exp δ * (Real.exp η - 1) ≤ 3 * (2 * η) := mul_le_mul h3 h1 h4 (by norm_num)
  nlinarith

lemma Mp_lo {u δ η : ℝ} (hη0 : 0 < η) (hηδ : η ≤ δ) (hδ1 : δ ≤ 1) :
    |Mp (u + δ - η) η - Mp u η - (Real.exp (u + δ) - Real.exp u)| ≤ 4 * η * Real.exp u := by
  have e : Mp (u + δ - η) η - Mp u η - (Real.exp (u + δ) - Real.exp u) =
      -(Real.exp u * (Real.exp (δ - η) * (Real.exp η - 1) + (Real.exp η - 1)) / 2) := by
    have h1 : Real.exp (u + δ - η) = Real.exp u * Real.exp (δ - η) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (u + δ) = Real.exp u * Real.exp (δ - η) * Real.exp η := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    unfold Mp; rw [h1, h2]; ring
  rw [e, abs_neg]
  have h1 := exp_sub_one_le hη0.le (hηδ.trans hδ1)
  have h3 := exp_le_three (show δ - η ≤ 1 by linarith)
  have h4 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
  have hu := Real.exp_pos u
  have hd := Real.exp_pos (δ - η)
  rw [abs_of_nonneg (by positivity)]
  have : Real.exp (δ - η) * (Real.exp η - 1) ≤ 3 * (2 * η) := mul_le_mul h3 h1 h4 (by norm_num)
  nlinarith

/-- **The window splits.** `Qr a η - Qr b η = (Mp a - Mp b) - (Zq a - Zq b) + (Rq a - Rq b)`. -/
lemma Qr_sub {a b η : ℝ} (hη : 0 < η) : ((Qr a η - Qr b η : ℝ) : ℂ) =
    ((Mp a η - Mp b η : ℝ) : ℂ) - (Zq a η - Zq b η) + (Rq a η - Rq b η) := by
  push_cast
  rw [Qr_dec hη, Qr_dec hη]
  unfold Mp; push_cast; ring

/-- One window bound: `|Qr a - Qr b - m| ≤ |Mp a - Mp b - m| + ‖Zq a - Zq b‖ + ‖Rq a‖ + ‖Rq b‖`. -/
lemma window_bound {a b η m : ℝ} (hη : 0 < η) :
    |Qr a η - Qr b η - m| ≤ |Mp a η - Mp b η - m| + ‖Zq a η - Zq b η‖ + ‖Rq a η‖ + ‖Rq b η‖ := by
  have e : ((Qr a η - Qr b η - m : ℝ) : ℂ) =
      ((Mp a η - Mp b η - m : ℝ) : ℂ) - (Zq a η - Zq b η) + (Rq a η - Rq b η) := by
    have := Qr_sub (a := a) (b := b) hη
    push_cast at this ⊢
    linear_combination this
  have hn := congrArg norm e
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  rw [hn]
  calc ‖((Mp a η - Mp b η - m : ℝ) : ℂ) - (Zq a η - Zq b η) + (Rq a η - Rq b η)‖
      ≤ ‖((Mp a η - Mp b η - m : ℝ) : ℂ)‖ + ‖Zq a η - Zq b η‖ + (‖Rq a η‖ + ‖Rq b η‖) := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · exact norm_sub_le _ _
        · exact norm_sub_le _ _
    _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]; ring

lemma measurable_Nw (δ : ℝ) : Measurable (Nw δ) := by
  have hψ : Measurable (fun x : ℝ => Chebyshev.psi x) := Chebyshev.psi_mono.measurable
  unfold Nw
  have h1 : Measurable (fun u : ℝ => Chebyshev.psi (Real.exp (u + δ))) :=
    hψ.comp (Real.measurable_exp.comp (measurable_id.add_const δ))
  have h2 : Measurable (fun u : ℝ => Chebyshev.psi (Real.exp u)) := hψ.comp Real.measurable_exp
  exact (Continuous.measurable (by fun_prop)).mul ((h1.sub h2).sub (Continuous.measurable (by fun_prop)))

def NZ (ρ : ℂ) : Prop := ζ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

lemma NZ_ne_zero {ρ : ℂ} (h : NZ ρ) : ρ ≠ 0 := by
  intro h0; have := h.2.1; rw [h0, zero_re] at this; exact lt_irrefl _ this

lemma NZ_add_one_ne_zero {ρ : ℂ} (h : NZ ρ) : ρ + 1 ≠ 0 := by
  intro h0
  have : (ρ + 1).re = 0 := by rw [h0, zero_re]
  rw [add_re, one_re] at this; linarith [h.2.1]

lemma re_half (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : NZ ρ) : ρ.re = 1 / 2 := by
  apply hRH ρ hρ.1
  · rintro ⟨n, hn⟩
    have h := hρ.2.1
    rw [hn] at h
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at h
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro h; have := hρ.2.2; rw [h, one_re] at this; exact lt_irrefl _ this

lemma ztE_shift (v w : ℝ) (ρ : ℂ) : ztE (v + w) ρ = ztE v ρ * cexp (w * (ρ + 1)) := by
  unfold ztE
  rw [show ((v + w : ℝ) : ℂ) * (ρ + 1) = v * (ρ + 1) + w * (ρ + 1) by push_cast; ring,
    Complex.exp_add]
  ring

lemma norm_cexp_im (γ u : ℝ) : ‖cexp (γ * u * I)‖ = 1 := by
  rw [show (γ : ℂ) * u * I = ((γ * u : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

noncomputable def bq (η : ℝ) (ρ : ℂ) : ℂ :=
  (analyticOrderNatAt ζ ρ : ℂ) * ((cexp (η * (ρ + 1)) - 1) / (((Real.exp η - 1 : ℝ) : ℂ) * (ρ * (ρ + 1))))

lemma ztE_RH0 (hRH : RiemannHypothesis) (u : ℝ) {ρ : ℂ} (hρ : NZ ρ) :
    ztE u ρ = (Real.exp (3 / 2 * u) : ℂ) * ((analyticOrderNatAt ζ ρ : ℂ) / (ρ * (ρ + 1)) *
      cexp (ρ.im * u * I)) := by
  unfold ztE
  have hr := re_half hRH hρ
  have key : (u : ℂ) * (ρ + 1) = ((3 / 2 * u : ℝ) : ℂ) + ρ.im * u * I := by
    apply Complex.ext <;> simp [hr] <;> ring
  rw [key, Complex.exp_add, ← Complex.ofReal_exp]
  ring

lemma summable_shift (summable_ztE : ∀ v : ℝ, Summable (fun ρ : NZs => ztE v ρ.1)) (v w : ℝ) : Summable (fun ρ : NZs => ztE v ρ.1 * cexp (w * (ρ.1 + 1))) := by
  have := summable_ztE (v + w); simp_rw [ztE_shift] at this; exact this

/-- **The zero part under RH.** -/
lemma Zq_RH (summable_ztE : ∀ v : ℝ, Summable (fun ρ : NZs => ztE v ρ.1)) (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (a : ℝ) :
    Zq a η = (Real.exp (a / 2) : ℂ) * ∑' ρ : NZs, bq η ρ.1 * cexp (ρ.1.im * a * I) := by
  unfold Zq Zs
  have h1 : (∑' ρ : NZs, ztE (a + η) ρ.1) = ∑' ρ : NZs, ztE a ρ.1 * cexp (η * (ρ.1 + 1)) := by
    congr 1; ext ρ; exact ztE_shift a η ρ.1
  rw [h1, ← (summable_shift summable_ztE a η).tsum_sub (summable_ztE a)]
  have hD := den_pos (a := a) hη
  have hη1 : (Real.exp η - 1) ≠ 0 := by
    have : 1 < Real.exp η := Real.one_lt_exp_iff.mpr hη; linarith
  rw [div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_left]
  congr 1; ext ρ
  rw [ztE_RH0 hRH a ρ.2]
  unfold bq
  have hρ0 : ρ.1 ≠ 0 := NZ_ne_zero ρ.2
  have hρ1 : ρ.1 + 1 ≠ 0 := NZ_add_one_ne_zero ρ.2
  have hea : (Real.exp a : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos a).ne'
  have e32 : (Real.exp (3 / 2 * a) : ℂ) = (Real.exp (a / 2) : ℂ) * (Real.exp a : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  rw [e32]
  push_cast
  field_simp

noncomputable def hw (ρ : ℂ) : ℝ := (analyticOrderNatAt ζ ρ : ℝ) / ‖ρ * (ρ + 1)‖

lemma norm_bq_le_hw (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {ρ : ℂ}
    (hρ : NZ ρ) : ‖bq η ρ‖ ≤ 6 / η * hw ρ := by
  have hr := re_half hRH hρ
  have hz : |((η : ℂ) * (ρ + 1)).re| ≤ 3 / 2 := by
    have : ((η : ℂ) * (ρ + 1)).re = η * (3 / 2) := by
      simp only [mul_re, ofReal_re, ofReal_im, add_re, one_re, add_im, one_im, zero_mul,
        sub_zero, hr]
      ring
    rw [this, abs_of_nonneg (by positivity)]; nlinarith
  have hE : ‖cexp (η * (ρ + 1)) - 1‖ ≤ 6 := (norm_exp_sub_one_le_six hz).trans (by
    have := min_le_right ‖(η : ℂ) * (ρ + 1)‖ 1; linarith)
  have hη' : η ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
  have hηpos : 0 < Real.exp η - 1 := by linarith
  have hq : 0 < ‖ρ * (ρ + 1)‖ := by
    rw [norm_pos_iff]; exact mul_ne_zero (NZ_ne_zero hρ) (NZ_add_one_ne_zero hρ)
  unfold bq hw
  rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hηpos]
  have hm : (0 : ℝ) ≤ analyticOrderNatAt ζ ρ := by positivity
  calc (analyticOrderNatAt ζ ρ : ℝ) * (‖cexp (η * (ρ + 1)) - 1‖ /
        ((Real.exp η - 1) * ‖ρ * (ρ + 1)‖))
      ≤ (analyticOrderNatAt ζ ρ : ℝ) * (6 / (η * ‖ρ * (ρ + 1)‖)) := by
        gcongr
    _ = 6 / η * ((analyticOrderNatAt ζ ρ : ℝ) / ‖ρ * (ρ + 1)‖) := by field_simp

/-! ## The remainder part -/

lemma min_le_rpow {a : ℝ} (ha : 0 ≤ a) : min a 1 ≤ a ^ (3 / 8 : ℝ) := by
  rcases le_or_gt a 1 with h | h
  · rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0]; simp
    · refine (min_le_left _ _).trans ?_
      calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
        _ ≤ a ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h (by norm_num)
  · exact (min_le_right _ _).trans (Real.one_le_rpow h.le (by norm_num))

noncomputable def fS (d : ℂ → ℂ) (u : ℝ) : ℂ := ∑' ρ : NZs, d ρ.1 * cexp (ρ.1.im * u * I)

private lemma phase (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : NZ ρ) (u w : ℝ) :
    (Real.exp ((u + w) / 2) : ℂ) * cexp (ρ.im * (u + w : ℝ) * I) =
      (Real.exp (u / 2) : ℂ) * (cexp (w * ρ) * cexp (ρ.im * u * I)) := by
  have hr := re_half hRH hρ
  have key : (w : ℂ) * ρ = ((w / 2 : ℝ) : ℂ) + ρ.im * w * I := by
    apply Complex.ext <;> simp [hr] <;> ring
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, key]
  congr 1
  push_cast
  ring

lemma norm_cexp_mul_le (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : NZ ρ) {w : ℝ} (hw : |w| ≤ 1) :
    ‖cexp (w * ρ)‖ ≤ 2 := by
  have hr := re_half hRH hρ
  rw [Complex.norm_exp]
  have : ((w : ℂ) * ρ).re = w / 2 := by simp [hr]; ring
  rw [this]
  have : Real.exp (w / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [le_abs_self w])
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

noncomputable def dW (η w₁ w₂ : ℝ) (ρ : ℂ) : ℂ := bq η ρ * (cexp (w₁ * ρ) - cexp (w₂ * ρ))

lemma Zq_window
    (summable_ztE : ∀ v : ℝ, Summable (fun ρ : NZs => ztE v ρ.1))
    (summable_bq : ∀ {η : ℝ}, 0 < η → η ≤ 1 → Summable (fun ρ : NZs => ‖bq η ρ.1‖))
    (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (u : ℝ) {w₁ w₂ : ℝ}
    (h1 : |w₁| ≤ 1) (h2 : |w₂| ≤ 1) :
    Zq (u + w₁) η - Zq (u + w₂) η = (Real.exp (u / 2) : ℂ) * fS (dW η w₁ w₂) u := by
  rw [Zq_RH summable_ztE hRH hη, Zq_RH summable_ztE hRH hη]
  have hs : ∀ w : ℝ, |w| ≤ 1 →
      Summable (fun ρ : NZs => bq η ρ.1 * (cexp (w * ρ.1) * cexp (ρ.1.im * u * I))) := by
    intro w hw
    refine Summable.of_norm_bounded ((summable_bq hη hη1).mul_left 2) (fun ρ => ?_)
    rw [norm_mul, norm_mul, norm_cexp_im, mul_one]
    nlinarith [norm_cexp_mul_le hRH ρ.2 hw, norm_nonneg (bq η ρ.1)]
  have he : ∀ w : ℝ, |w| ≤ 1 → (Real.exp ((u + w) / 2) : ℂ) *
      ∑' ρ : NZs, bq η ρ.1 * cexp (ρ.1.im * (u + w : ℝ) * I) =
      (Real.exp (u / 2) : ℂ) * ∑' ρ : NZs, bq η ρ.1 * (cexp (w * ρ.1) * cexp (ρ.1.im * u * I)) := by
    intro w hw
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext ρ
    rw [mul_left_comm, phase hRH ρ.2 u w]; ring
  rw [he w₁ h1, he w₂ h2, ← mul_sub, ← (hs w₁ h1).tsum_sub (hs w₂ h2)]
  unfold fS dW
  congr 1; congr 1; ext ρ; ring

def ZeroWindowMeanBound : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ δ η : ℝ, 0 < η → η ≤ 1 →
    0 < δ → δ ≤ 1 → ∀ w₁ w₂ : ℝ, |w₁| ≤ δ → |w₂| ≤ δ → ∀ U : ℝ,
    Integrable (fun u => ‖fS (dW η w₁ w₂) u‖ ^ 2 * gw U u) ∧
      ∫ u, ‖fS (dW η w₁ w₂) u‖ ^ 2 * gw U u ≤ C * δ * (Real.log (1 / δ) + 3) ^ 2

set_option maxHeartbeats 2000000 in
theorem sharpMultiplicative_of_zeroWindow_and_remainder
    (hRH : RiemannHypothesis)
    (summable_ztE : ∀ v : ℝ, Summable (fun ρ : NZs => ztE v ρ.1))
    (summable_bq : ∀ {η : ℝ}, 0 < η → η ≤ 1 → Summable (fun ρ : NZs => ‖bq η ρ.1‖))
    (window_mean : ZeroWindowMeanBound)
    (norm_Rq_le_half : RemainderQuotientBound) : SharpMultiplicativeBound := by
  obtain ⟨Cw, hCw0, hwin⟩ := window_mean
  obtain ⟨K, hK0, hRq0⟩ := norm_Rq_le_half
  have hRq : ∀ a η : ℝ, 0 < η → η ≤ 1 →
      ‖Rq a η‖ ≤ K * (η ^ (-(1 / 2) : ℝ) * (|Real.log η| + 2)) * Real.exp (-(a / 2)) := by
    intro a η h1 h2
    have := hRq0 a η h1 h2
    have e : Real.log (1 / η) = |Real.log η| := by
      rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos h1.le h2)]
    rw [e] at this
    calc ‖Rq a η‖ ≤ K * η ^ (-(1 / 2) : ℝ) * (|Real.log η| + 2) * Real.exp (-(a / 2)) := this
      _ = _ := by ring
  set c0 := ∫ u, gw 0 u with hc0def
  have hc0 : 0 ≤ c0 := integral_nonneg (gw_nonneg 0)
  refine ⟨8 * Cw + 256 * Real.exp (1 / 2) * c0 + 256 * K ^ 2 * Real.exp 2 * c0,
    by positivity, fun δ η hη0 hηδ hδ1 U => ?_⟩
  have hδ0 : 0 < δ := lt_of_lt_of_le hη0 hηδ
  have hη1 : η ≤ 1 := hηδ.trans hδ1
  have habs : ∀ w : ℝ, 0 ≤ w → w ≤ δ → |w| ≤ δ := fun w h0 h1 => by rw [abs_of_nonneg h0]; exact h1
  -- the two windows
  set dhi := dW η δ (-η)
  set dlo := dW η (δ - η) 0
  obtain ⟨Ihi, Bhi⟩ := hwin δ η hη0 hη1 hδ0 hδ1 δ (-η) (habs δ hδ0.le le_rfl)
    (by rw [abs_neg, abs_of_pos hη0]; exact hηδ) U
  obtain ⟨Ilo, Blo⟩ := hwin δ η hη0 hη1 hδ0 hδ1 (δ - η) 0 (habs _ (by linarith) (by linarith))
    (by rw [abs_zero]; exact hδ0.le) U
  set κ := 8 * K * (η ^ (-(1 / 2) : ℝ) * (|Real.log η| + 2)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  -- the pointwise bound
  have hpt : ∀ u : ℝ, |Nw δ u| ≤ ‖fS dhi u‖ + ‖fS dlo u‖ + 8 * η * Real.exp (u / 2) +
      κ * Real.exp (-(1 * u)) := by
    intro u
    set A := Chebyshev.psi (Real.exp (u + δ)) - Chebyshev.psi (Real.exp u)
    set m := Real.exp (u + δ) - Real.exp u
    set hi := Qr (u + δ) η - Qr (u - η) η
    set lo := Qr (u + δ - η) η - Qr u η
    have hhi : A ≤ hi := by
      have h1 := Qr_ge (a := u + δ) hη0
      have h2 := Qr_le (a := u - η) hη0
      rw [show u - η + η = u by ring] at h2
      simp only [A, hi]; linarith
    have hlo : lo ≤ A := by
      have h1 := Qr_le (a := u + δ - η) hη0
      have h2 := Qr_ge (a := u) hη0
      rw [show u + δ - η + η = u + δ by ring] at h1
      simp only [A, lo]; linarith
    have hAm : |A - m| ≤ |hi - m| + |lo - m| := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le (lo - m), abs_nonneg (hi - m)]
      · linarith [le_abs_self (hi - m), abs_nonneg (lo - m)]
    -- the zero parts
    have zhi : Zq (u + δ) η - Zq (u - η) η = (Real.exp (u / 2) : ℂ) * fS dhi u := by
      rw [show u - η = u + -η by ring]
      exact Zq_window summable_ztE summable_bq hRH hη0 hη1 u (by rw [abs_of_pos hδ0]; exact hδ1)
        (by rw [abs_neg, abs_of_pos hη0]; exact hη1)
    have zlo : Zq (u + δ - η) η - Zq u η = (Real.exp (u / 2) : ℂ) * fS dlo u := by
      have := Zq_window summable_ztE summable_bq hRH hη0 hη1 u (w₁ := δ - η) (w₂ := 0)
        (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [abs_zero]; norm_num)
      rw [show u + (δ - η) = u + δ - η by ring, add_zero] at this
      exact this
    have hnz : ∀ f : ℂ, ‖(Real.exp (u / 2) : ℂ) * f‖ = Real.exp (u / 2) * ‖f‖ := fun f => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    -- the remainders
    have hK' : ∀ a : ℝ, u - 1 ≤ a → ‖Rq a η‖ ≤ 2 * K * (η ^ (-(1 / 2) : ℝ) * (|Real.log η| + 2)) * Real.exp (-(u / 2)) := by
      intro a ha
      refine (hRq a η hη0 hη1).trans ?_
      have : Real.exp (-(a / 2)) ≤ 2 * Real.exp (-(u / 2)) := by
        calc Real.exp (-(a / 2)) ≤ Real.exp (1 / 2 + -(u / 2)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (1 / 2) * Real.exp (-(u / 2)) := Real.exp_add _ _
          _ ≤ 2 * Real.exp (-(u / 2)) := by
            gcongr
            have h := Real.exp_one_lt_d9
            have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2)]
      have : 0 ≤ K * (η ^ (-(1 / 2) : ℝ) * (|Real.log η| + 2)) := by positivity
      nlinarith
    have hwhi := window_bound (a := u + δ) (b := u - η) (m := m) hη0
    have hwlo := window_bound (a := u + δ - η) (b := u) (m := m) hη0
    rw [zhi, hnz] at hwhi
    rw [zlo, hnz] at hwlo
    have r1 := hK' (u + δ) (by linarith)
    have r2 := hK' (u - η) (by linarith)
    have r3 := hK' (u + δ - η) (by linarith)
    have r4 := hK' u (by linarith)
    have m1 := Mp_hi (u := u) hη0 hηδ hδ1
    have m2 := Mp_lo (u := u) hη0 hηδ hδ1
    have hsum : |A - m| ≤ Real.exp (u / 2) * (‖fS dhi u‖ + ‖fS dlo u‖) + 8 * η * Real.exp u +
        8 * K * (η ^ (-(1 / 2) : ℝ) * (|Real.log η| + 2)) * Real.exp (-(u / 2)) := by
      simp only [hi, lo, m] at hAm hwhi hwlo
      linarith
    have he1 : Real.exp (-(u / 2)) * Real.exp u = Real.exp (u / 2) := by
      rw [← Real.exp_add]; ring_nf
    have he2 : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have he3 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-(1 * u)) := by
      rw [← Real.exp_add]; ring_nf
    unfold Nw
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpos := Real.exp_pos (-(u / 2))
    calc Real.exp (-(u / 2)) * |A - m|
        ≤ Real.exp (-(u / 2)) * (Real.exp (u / 2) * (‖fS dhi u‖ + ‖fS dlo u‖) + 8 * η * Real.exp u +
          8 * K * (η ^ (-(1 / 2) : ℝ) * (|Real.log η| + 2)) * Real.exp (-(u / 2))) := by gcongr
      _ = (Real.exp (-(u / 2)) * Real.exp (u / 2)) * (‖fS dhi u‖ + ‖fS dlo u‖) +
          8 * η * (Real.exp (-(u / 2)) * Real.exp u) +
          8 * K * (η ^ (-(1 / 2) : ℝ) * (|Real.log η| + 2)) * (Real.exp (-(u / 2)) * Real.exp (-(u / 2))) := by ring
      _ = ‖fS dhi u‖ + ‖fS dlo u‖ + 8 * η * Real.exp (u / 2) +
          8 * K * (η ^ (-(1 / 2) : ℝ) * (|Real.log η| + 2)) * Real.exp (-(1 * u)) := by rw [he1, he2, he3]; ring
      _ = _ := by rw [hκ]
  set A2 := δ * (Real.log (1 / δ) + 3) ^ 2 with hA2
  have hG : ∀ u : ℝ, Nw δ u ^ 2 * gw U u ≤
      4 * (‖fS dhi u‖ ^ 2 * gw U u) + 4 * (‖fS dlo u‖ ^ 2 * gw U u) +
        (256 * η ^ 2) * (Real.exp (-(-1 * u)) * gw U u) +
        (4 * κ ^ 2) * (Real.exp (-(2 * u)) * gw U u) := by
    intro u
    have h := hpt u
    have hg := gw_nonneg U u
    set p := ‖fS dhi u‖
    set q := ‖fS dlo u‖
    set r := 8 * η * Real.exp (u / 2)
    set t := κ * Real.exp (-(1 * u))
    have hp : 0 ≤ p := norm_nonneg _
    have hq : 0 ≤ q := norm_nonneg _
    have hr : 0 ≤ r := by positivity
    have ht : 0 ≤ t := by positivity
    have hsq : Nw δ u ^ 2 ≤ 4 * p ^ 2 + 4 * q ^ 2 + 4 * r ^ 2 + 4 * t ^ 2 := by
      have h0 : Nw δ u ^ 2 ≤ (p + q + r + t) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - t), sq_nonneg (q - r),
        sq_nonneg (q - t), sq_nonneg (r - t)]
    have er : 4 * r ^ 2 = 256 * η ^ 2 * Real.exp (-(-1 * u)) := by
      have : Real.exp (u / 2) ^ 2 = Real.exp (-(-1 * u)) := by
        rw [← Real.exp_nat_mul]; ring_nf
      simp only [r]; rw [mul_pow, this]; ring
    have et : 4 * t ^ 2 = 4 * κ ^ 2 * Real.exp (-(2 * u)) := by
      have : Real.exp (-(1 * u)) ^ 2 = Real.exp (-(2 * u)) := by
        rw [← Real.exp_nat_mul]; ring_nf
      simp only [t]; rw [mul_pow, this]; ring
    calc Nw δ u ^ 2 * gw U u ≤ (4 * p ^ 2 + 4 * q ^ 2 + 4 * r ^ 2 + 4 * t ^ 2) * gw U u :=
          mul_le_mul_of_nonneg_right hsq hg
      _ = _ := by rw [er, et]; ring
  have I1 : Integrable (fun u : ℝ => 4 * (‖fS dhi u‖ ^ 2 * gw U u)) := Ihi.const_mul 4
  have I2 : Integrable (fun u : ℝ => 4 * (‖fS dlo u‖ ^ 2 * gw U u)) := Ilo.const_mul 4
  have I3 : Integrable (fun u : ℝ => (256 * η ^ 2) * (Real.exp (-(-1 * u)) * gw U u)) :=
    (integrable_exp_gw (-1) U).const_mul _
  have I4 : Integrable (fun u : ℝ => (4 * κ ^ 2) * (Real.exp (-(2 * u)) * gw U u)) :=
    (integrable_exp_gw 2 U).const_mul _
  have I12 : Integrable (fun u : ℝ => 4 * (‖fS dhi u‖ ^ 2 * gw U u) +
      4 * (‖fS dlo u‖ ^ 2 * gw U u)) := I1.add I2
  have I123 : Integrable (fun u : ℝ => 4 * (‖fS dhi u‖ ^ 2 * gw U u) +
      4 * (‖fS dlo u‖ ^ 2 * gw U u) + (256 * η ^ 2) * (Real.exp (-(-1 * u)) * gw U u)) :=
    I12.add I3
  have IG := I123.add I4
  have hLint : Integrable (fun u => Nw δ u ^ 2 * gw U u) := by
    refine IG.mono' (((measurable_Nw δ).pow_const 2).mul
      (gw_continuous U).measurable).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_nonneg U u))]
    exact hG u
  refine ⟨hLint, ?_⟩
  calc ∫ u, Nw δ u ^ 2 * gw U u
      ≤ ∫ u : ℝ, (4 * (‖fS dhi u‖ ^ 2 * gw U u) + 4 * (‖fS dlo u‖ ^ 2 * gw U u) +
          (256 * η ^ 2) * (Real.exp (-(-1 * u)) * gw U u) +
          (4 * κ ^ 2) * (Real.exp (-(2 * u)) * gw U u)) := integral_mono hLint IG hG
    _ = 4 * (∫ u, ‖fS dhi u‖ ^ 2 * gw U u) + 4 * (∫ u, ‖fS dlo u‖ ^ 2 * gw U u) +
          (256 * η ^ 2) * (Real.exp (-(-1 * U) + (-1) ^ 2 / 2) * c0) +
          (4 * κ ^ 2) * (Real.exp (-(2 * U) + 2 ^ 2 / 2) * c0) := by
        rw [integral_add I123 I4, integral_add I12 I3, integral_add I1 I2,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_exp_gw, integral_exp_gw]
    _ ≤ 4 * (Cw * A2) + 4 * (Cw * A2) +
          (256 * η ^ 2) * (Real.exp U * Real.exp (1 / 2) * c0) +
          (4 * κ ^ 2) * (Real.exp (-(2 * U)) * Real.exp 2 * c0) := by
        rw [show -(-1 * U) + (-1) ^ 2 / 2 = U + 1 / 2 by ring,
          show -(2 * U) + 2 ^ 2 / 2 = -(2 * U) + 2 by ring, Real.exp_add, Real.exp_add]
        have b1 : ∫ u, ‖fS dhi u‖ ^ 2 * gw U u ≤ Cw * A2 := by rw [hA2]; linarith
        have b2 : ∫ u, ‖fS dlo u‖ ^ 2 * gw U u ≤ Cw * A2 := by rw [hA2]; linarith
        linarith
    _ ≤ _ := by
        have hk : κ ^ 2 = 64 * K ^ 2 * (η ^ (-1 : ℝ) * (|Real.log η| + 2) ^ 2) := by
          have hh : (η ^ (-(1 / 2) : ℝ)) ^ 2 = η ^ (-1 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; norm_num
          rw [hκ, mul_pow, mul_pow, mul_pow, hh]; ring
        rw [hk]
        set X := A2
        set Y := η ^ 2 * Real.exp U
        set Z := (η ^ (-1 : ℝ) * (|Real.log η| + 2) ^ 2) * Real.exp (-(2 * U))
        have hX : 0 ≤ X := by
          have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
          simp only [X, hA2]; positivity
        have hY : 0 ≤ Y := by positivity
        have hZ : 0 ≤ Z := by positivity
        set a := 256 * Real.exp (1 / 2) * c0
        set b := 256 * K ^ 2 * Real.exp 2 * c0
        have ha : 0 ≤ a := by positivity
        have hb : 0 ≤ b := by positivity
        have e1 : 4 * (Cw * X) + 4 * (Cw * X) + 256 * η ^ 2 * (Real.exp U * Real.exp (1 / 2) * c0) +
            4 * (64 * K ^ 2 * (η ^ (-1 : ℝ) * (|Real.log η| + 2) ^ 2)) * (Real.exp (-(2 * U)) * Real.exp 2 * c0)
            = 8 * Cw * X + a * Y + b * Z := by simp only [a, b, Y, Z]; ring
        have e2 : (8 * Cw + a + b) * (X + Y + Z) = 8 * Cw * X + a * Y + b * Z +
            (8 * Cw * (Y + Z) + a * (X + Z) + b * (X + Y)) := by ring
        have : 0 ≤ 8 * Cw * (Y + Z) + a * (X + Z) + b * (X + Y) := by positivity
        rw [e1]
        linarith

end PetojevicTamura.SelbergPort
