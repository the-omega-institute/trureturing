/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/SelbergBlocks
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg Blocks. -/

-- Copyright 2026 Steve Hubbard. SPDX-License-Identifier: Apache-2.0
-- Modified port of GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/Selberg/AdditiveDiscrete.lean
--   PNTPort/Selberg/AdditiveBlocks.lean
--   PNTPort/Selberg/AdditiveBlocksB.lean
-- Modified by extracting the discrete and wide block estimates with the additive mean bound as input.
-- License and notice: docs/reports/third-party/goldbach-lean/.
module

public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergAdditive
public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergSum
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

open MeasureTheory Set
lemma window_const {m L : ℕ} {x : ℝ} (hx : x ∈ Ico (m : ℝ) (m + 1)) :
    Chebyshev.psi (x + L) - Chebyshev.psi x - L =
      Chebyshev.psi ((m : ℝ) + L) - Chebyshev.psi m - L := by
  obtain ⟨h1, h2⟩ := hx
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg m) h1
  have f1 : ⌊x⌋₊ = m := (Nat.floor_eq_iff hx0).mpr ⟨h1, h2⟩
  have f2 : ⌊x + L⌋₊ = m + L := by
    rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
  rw [Chebyshev.psi_eq_psi_coe_floor x, Chebyshev.psi_eq_psi_coe_floor (x + L), f1, f2]
  push_cast; ring

lemma sum_unit_intervals (f : ℝ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ m, a ≤ m → m < b → IntervalIntegrable f volume (m : ℝ) (m + 1)) :
    ∑ m ∈ Finset.Ico a b, ∫ x in (m : ℝ)..(m + 1), f x = ∫ x in (a : ℝ)..b, f x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih (fun m h1 h2 => hf m h1 (by omega))]
    have h1 : IntervalIntegrable f volume (a : ℝ) n := by
      have := fun m (h1 : a ≤ m) (h2 : m < n) => hf m h1 (by omega)
      clear ih
      induction n, hn using Nat.le_induction with
      | base => exact IntervalIntegrable.refl
      | succ k hk ih2 =>
        have e := (ih2 (fun m h1 h2 => hf m h1 (by omega)) (fun m h1 h2 => this m h1 (by omega))).trans
          (this k hk (by omega))
        push_cast; exact e
    push_cast
    exact intervalIntegral.integral_add_adjacent_intervals h1 (hf n hn (by omega))

lemma omg_lower_w {U x w : ℝ} (_hw : 0 ≤ w) (h1 : Real.exp (U - w) ≤ x)
    (h2 : x ≤ Real.exp (U + w)) :
    Real.exp (-(w ^ 2 / 2)) * Real.exp (-(2 * (U + w))) ≤ omg U x := by
  have hx : 0 < x := lt_of_lt_of_le (Real.exp_pos _) h1
  have l1 : U - w ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx]; exact h1
  have l2 : Real.log x ≤ U + w := by rw [Real.log_le_iff_le_exp hx]; exact h2
  have hg : Real.exp (-(w ^ 2 / 2)) ≤ gw U (Real.log x) := by
    unfold gw; apply Real.exp_le_exp.mpr
    have : (Real.log x - U) ^ 2 ≤ w ^ 2 := by nlinarith
    linarith
  have hsq : Real.exp (-(2 * (U + w))) ≤ 1 / x ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : x ^ 2 ≤ Real.exp (U + w) ^ 2 := pow_le_pow_left₀ hx.le h2 2
    have e : Real.exp (-(2 * (U + w))) * Real.exp (U + w) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
    nlinarith [Real.exp_pos (-(2 * (U + w)))]
  unfold omg
  rw [div_eq_mul_one_div (gw U (Real.log x))]
  exact mul_le_mul hg hsq (by positivity) (gw_nonneg _ _)

private theorem discrete_mean_w_b (mean : AdditiveMeanBound) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : ℝ, 0 ≤ w → ∀ (η : ℝ) (K : ℕ), 0 < η → 3 ≤ K → 2 * K * η ≤ 1 →
    ∀ (U : ℝ) (L a b : ℕ), Real.exp (U - w) ≤ a → (b : ℝ) ≤ Real.exp (U + w) →
    (L : ℝ) ≤ Real.exp (U - w) → (L : ℝ) ≤ Real.exp (U - w) * ((K : ℝ) - 2) * η →
    ∑ m ∈ Finset.Ico a b, (Chebyshev.psi ((m : ℝ) + L) - Chebyshev.psi m - L) ^ 2 ≤
      C * Real.exp (w ^ 2 / 2 + 2 * w) * Real.exp (2 * U) *
        (2 * K * η * (Real.log (1 / (2 * K * η)) + 3) ^ 2 +
          η ^ 2 * Real.exp U + (η ^ (-1 : ℝ) * (|Real.log η| + 2) ^ 2) * Real.exp (-(2 * U))) := by
  obtain ⟨C1, hC1, hadd⟩ := mean
  refine ⟨C1, hC1, fun w hw η K hη hK3 hK U L a b ha hb hL1 hL2 => ?_⟩
  set B := 2 * K * η * (Real.log (1 / (2 * K * η)) + 3) ^ 2 +
    η ^ 2 * Real.exp U + (η ^ (-1 : ℝ) * (|Real.log η| + 2) ^ 2) * Real.exp (-(2 * U)) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ (Real.log (1 / (2 * K * η)) + 3) ^ 2 := sq_nonneg _
    rw [hB]; positivity
  set x₀ := Real.exp (U - w) with hx₀
  have hx₀0 : 0 < x₀ := Real.exp_pos _
  have hLU : (L : ℝ) ≤ Real.exp U := hL1.trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨hI, hV⟩ := hadd η K hη hK3 hK U x₀ L hx₀0 (Nat.cast_nonneg L) hL1 hLU hL2
  set f := fun x : ℝ => (Chebyshev.psi (x + L) - Chebyshev.psi x - L) ^ 2 * omg U x with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (sq_nonneg _) (omg_nonneg _ _)
  set c := Real.exp (-(w ^ 2 / 2)) * Real.exp (-(2 * (U + w))) with hc
  have hc0 : 0 < c := by positivity
  have hkey : Real.exp (w ^ 2 / 2 + 2 * w) * Real.exp (2 * U) * c = 1 := by
    rw [hc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf; exact Real.exp_zero
  have hRHS : C1 * Real.exp (w ^ 2 / 2 + 2 * w) * Real.exp (2 * U) * B = C1 * B / c := by
    rw [eq_div_iff hc0.ne']
    calc C1 * Real.exp (w ^ 2 / 2 + 2 * w) * Real.exp (2 * U) * B * c
        = C1 * B * (Real.exp (w ^ 2 / 2 + 2 * w) * Real.exp (2 * U) * c) := by ring
      _ = C1 * B := by rw [hkey, mul_one]
  rw [hRHS, le_div_iff₀ hc0]
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba.le, Finset.sum_empty, zero_mul]; positivity
  have hsub : ∀ m, a ≤ m → Icc (m : ℝ) (m + 1) ⊆ Ici x₀ := by
    intro m hm y hy
    exact le_trans (ha.trans (by exact_mod_cast hm)) hy.1
  have hii : ∀ m, a ≤ m → m < b → IntervalIntegrable f volume (m : ℝ) (m + 1) := by
    intro m hm _
    refine IntegrableOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact hI.mono_set (hsub m hm)
  have hpiece : ∀ m ∈ Finset.Ico a b,
      (Chebyshev.psi ((m : ℝ) + L) - Chebyshev.psi m - L) ^ 2 * c ≤
        ∫ x in (m : ℝ)..(m + 1), f x := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm1 : (m : ℝ) + 1 ≤ b := by exact_mod_cast hm.2
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    have hlow : ∀ x ∈ Ioo (m : ℝ) (m + 1),
        (Chebyshev.psi ((m : ℝ) + L) - Chebyshev.psi m - L) ^ 2 * c ≤ f x := by
      intro x hx
      rw [hf]; simp only
      rw [window_const (m := m) (L := L) ⟨hx.1.le, hx.2⟩]
      refine mul_le_mul_of_nonneg_left (omg_lower_w hw ?_ ?_) (sq_nonneg _)
      · exact le_trans (ha.trans (by exact_mod_cast hm.1)) hx.1.le
      · exact le_trans (by linarith [hx.2]) hb
    have hIoo : IntegrableOn f (Ioo (m : ℝ) (m + 1)) :=
      hI.mono_set (Ioo_subset_Icc_self.trans (hsub m hm.1))
    calc (Chebyshev.psi ((m : ℝ) + L) - Chebyshev.psi m - L) ^ 2 * c
        = ∫ x in Ioo (m : ℝ) (m + 1),
            (Chebyshev.psi ((m : ℝ) + L) - Chebyshev.psi m - L) ^ 2 * c := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      _ ≤ ∫ x in Ioo (m : ℝ) (m + 1), f x :=
          setIntegral_mono_on (integrableOn_const (by simp)) hIoo measurableSet_Ioo hlow
  calc (∑ m ∈ Finset.Ico a b, (Chebyshev.psi ((m : ℝ) + L) - Chebyshev.psi m - L) ^ 2) * c
      = ∑ m ∈ Finset.Ico a b, (Chebyshev.psi ((m : ℝ) + L) - Chebyshev.psi m - L) ^ 2 * c :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ m ∈ Finset.Ico a b, ∫ x in (m : ℝ)..(m + 1), f x := Finset.sum_le_sum hpiece
    _ = ∫ x in (a : ℝ)..b, f x := sum_unit_intervals f hab hii
    _ = ∫ x in Ioc (a : ℝ) b, f x := intervalIntegral.integral_of_le (by exact_mod_cast hab)
    _ ≤ ∫ x in Ici x₀, f x := by
        refine setIntegral_mono_set hI (ae_of_all _ hf0) (Filter.Eventually.of_forall ?_)
        intro y hy; exact ha.trans hy.1.le
    _ ≤ C1 * B := hV

set_option maxHeartbeats 1000000 in
theorem wideBlocks_of_additiveMean (mean : AdditiveMeanBound) : WideBlockBound := by
  obtain ⟨C0, hC0, hdm⟩ := discrete_mean_w_b mean
  set E := Real.exp (2 ^ 2 / 2 + 2 * 2) with hE
  refine ⟨24 * C0 * E, by positivity, fun U L a b hL hLX ha hb => ?_⟩
  set X := Real.exp U with hX
  have hX0 : 0 < X := Real.exp_pos U
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set r := Real.sqrt L with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hL0
  have hrr : r * r = L := Real.mul_self_sqrt hL0.le
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr hL1
  have hrL : r ≤ L := by nlinarith
  set η := r / X with hη
  have hη0 : 0 < η := div_pos hr0 hX0
  set e2 := Real.exp 2 with he2def
  have he2 : e2 = Real.exp 1 * Real.exp 1 := by rw [he2def, ← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have he2hi : e2 < 7.39 := by rw [he2]; nlinarith
  have he2lo : 7 < e2 := by rw [he2]; nlinarith
  set K := ⌈e2 * r⌉₊ + 3 with hK
  have hKlo : e2 * r + 1 ≤ (K : ℝ) - 2 := by
    rw [hK]; push_cast; linarith [Nat.le_ceil (e2 * r)]
  have hKhi : (K : ℝ) ≤ e2 * r + 4 := by
    rw [hK]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ e2 * r)]
  have hK3 : 3 ≤ K := by rw [hK]; omega
  have hΔ : 2 * K * η ≤ 23 * L / X := by
    rw [hη, le_div_iff₀ hX0]
    have : 2 * K * (r / X) * X = 2 * K * r := by field_simp
    rw [this]
    nlinarith
  have hΔ1 : 23 * L / X ≤ 1 := by rw [div_le_one hX0]; exact hLX
  have hΔ0 : 0 < 2 * K * η := by
    have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    positivity
  have hU2 : Real.exp (U - 2) = X / e2 := by rw [hX, Real.exp_sub]
  have hLe : (L : ℝ) ≤ Real.exp (U - 2) := by
    rw [hU2, le_div_iff₀ (by linarith)]; nlinarith
  have hLK : (L : ℝ) ≤ Real.exp (U - 2) * ((K : ℝ) - 2) * η := by
    rw [hU2, hη]
    have : X / e2 * (e2 * r) * (r / X) = L := by
      have : e2 ≠ 0 := by linarith
      field_simp; rw [← hrr]; ring
    calc (L : ℝ) = X / e2 * (e2 * r) * (r / X) := this.symm
      _ ≤ X / e2 * ((K : ℝ) - 2) * (r / X) := by
          have : 0 < e2 := by linarith
          gcongr; linarith
  have hmain := hdm 2 (by norm_num) η K hη0 hK3 (hΔ.trans hΔ1) U L a b ha hb hLe hLK
  refine hmain.trans ?_
  set ℓ := Real.log (X / L) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hL0]; linarith)
  have hb1 : 2 * K * η * (Real.log (1 / (2 * K * η)) + 3) ^ 2 ≤
      23 * L / X * (ℓ + 3) ^ 2 := by
    refine (bmain_mono hΔ0 hΔ hΔ1).trans ?_
    have hlog : Real.log (1 / (23 * L / X)) ≤ ℓ := by
      rw [hℓ]; apply Real.log_le_log (by positivity)
      rw [one_div_div, div_le_div_iff₀ (by positivity) hL0]; nlinarith
    have hlog0 : 0 ≤ Real.log (1 / (23 * L / X)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hb2 : η ^ 2 * Real.exp U = L / X := by
    rw [hη, ← hX, div_pow, ← hrr]; field_simp
  have hb3 : (η ^ (-1 : ℝ) * (|Real.log η| + 2) ^ 2) * Real.exp (-(2 * U)) * Real.exp (2 * U) ≤
      X / r * (U + 2) ^ 2 := by
    rw [mul_assoc, ← Real.exp_add, show -(2 * U) + 2 * U = 0 by ring, Real.exp_zero, mul_one,
      Real.rpow_neg_one, hη, inv_div]
    have hrX : r ≤ X := by nlinarith
    have hη1 : r / X ≤ 1 := by rw [div_le_one hX0]; exact hrX
    have hlog : |Real.log (r / X)| ≤ U := by
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) hη1), Real.log_div hr0.ne' hX0.ne', hX,
        Real.log_exp]
      have : 0 ≤ Real.log r := Real.log_nonneg hr1
      linarith
    have hU0 : 0 ≤ U := by
      have : (1 : ℝ) ≤ X := by linarith
      rw [hX] at this; linarith [Real.add_one_le_exp U, Real.one_le_exp_iff.mp this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hE2 : Real.exp (2 * U) = X * X := by rw [hX, ← Real.exp_add]; ring_nf
  have hsq : 1 ≤ (ℓ + 3) ^ 2 := by nlinarith
  have hXL : 0 ≤ X * L := by positivity
  set P := (η ^ (-1 : ℝ) * (|Real.log η| + 2) ^ 2) * Real.exp (-(2 * U)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hE0 : 0 ≤ C0 * E := by positivity
  calc C0 * E * Real.exp (2 * U) * (2 * K * η * (Real.log (1 / (2 * K * η)) + 3) ^ 2 +
        η ^ 2 * Real.exp U + P)
      ≤ C0 * E * Real.exp (2 * U) * (23 * L / X * (ℓ + 3) ^ 2 + L / X + P) := by
        rw [hb2]; gcongr
    _ = C0 * E * (23 * (X * L * (ℓ + 3) ^ 2) + X * L + P * Real.exp (2 * U)) := by
        rw [hE2]; field_simp
    _ ≤ C0 * E * (24 * (X * L * (ℓ + 3) ^ 2) + X / r * (U + 2) ^ 2) := by
        rw [hP]
        apply mul_le_mul_of_nonneg_left _ hE0
        nlinarith [mul_le_mul_of_nonneg_left hsq hXL, hb3]
    _ ≤ 24 * C0 * E * (X * L * (ℓ + 3) ^ 2 + X / r * (U + 2) ^ 2) := by
        have : 0 ≤ X / r * (U + 2) ^ 2 := by positivity
        nlinarith

theorem selbergSumBound_of_sharpMultiplicative (sharp : SharpMultiplicativeBound) : SelbergSumBound :=
  selbergSumBound_of_wideBlocks (wideBlocks_of_additiveMean (additiveMean_of_sharpMultiplicative sharp))

end PetojevicTamura.SelbergPort
