/- GID: D5/S3/Analytic/PetojevicTamura/Dynamics/CollatzWindowMeanSquare
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Collatz Window Mean Square. -/

-- Copyright 2026 Steve Hubbard. SPDX-License-Identifier: Apache-2.0
-- Modified port of GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/Selberg/AdditiveBlocksB.lean
-- The definition SelbergSumBound adapts selberg_sum_b as a proposition with local types and without the explicit RH argument.
-- License and notice: docs/reports/third-party/goldbach-lean/.
module

public import D5.S3.Analytic.PetojevicTamura.Dynamics.CollatzSmoothing
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Short prime windows in Petojević–Tamura, Theorem 12.53

The finite transfer uses the discrete Selberg input stated by
`LeanLab.PNTPort.Selberg.selberg_sum_b` in goldbach-lean, commit
05fe86a4649a4bb2728244a8805ec6bbc822d250. The analytic input is a hypothesis.
-/

namespace PetojevicTamura

open Finset Chebyshev
open scoped ArithmeticFunction

/-- The discrete Selberg mean-square specification. Statement adapted from Steve Hubbard's
GoldbachLean (Copyright 2026 Steve Hubbard, Apache-2.0), commit
05fe86a4649a4bb2728244a8805ec6bbc822d250,
`entries/languascozaccagnini2012/LeanLab/PNTPort/Selberg/AdditiveBlocksB.lean`,
`selberg_sum_b`. This definition keeps its estimate as a proposition, with the explicit RH
argument omitted and binders written at the local Mathlib types.
License and notice: `docs/reports/third-party/goldbach-lean/`. -/
@[expose] public def SelbergSumBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ M L N : ℕ, 1 ≤ L → L ≤ N → M ≤ N →
      ∑ k ∈ range M, (psi ((k : ℝ) + L) - psi k - L) ^ 2 ≤
        C * (N * L * (Real.log (N / L) + 3) ^ 2 +
          N * ((Real.log N + 2) ^ 2 / Real.sqrt L) + (L : ℝ) ^ 3)

private theorem restrictedTheta_univ_nat (n : ℕ) :
    restrictedTheta Set.univ n = theta n := by
  classical
  rw [restrictedTheta, theta_eq_sum_primesLE_log, Nat.floor_natCast]
  congr 1
  apply filter_true_of_mem
  intro p hp
  have hp' : p.Prime := (Nat.mem_primesLE.mp hp).2
  exact ⟨⟨p, hp'.pos⟩, trivial, rfl⟩

private noncomputable def powerWeight (n : ℕ) : ℝ :=
  if n.Prime then 0 else Λ n

private theorem powerWeight_nonneg (n : ℕ) : 0 ≤ powerWeight n := by
  unfold powerWeight
  split
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

private theorem sum_powerWeight (n : ℕ) :
    ∑ p ∈ Ioc 0 n, powerWeight p = psi n - theta n := by
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : p.Prime <;> simp [powerWeight, h]

private theorem power_window {X H m : ℕ} (hm : m ∈ Ioc 0 X) :
    clippedWindow powerWeight X H m =
      (psi (m - 1 : ℕ) - theta (m - 1 : ℕ)) -
      (psi (m - H - 1 : ℕ) - theta (m - H - 1 : ℕ)) := by
  have htop : m - 1 ≤ X := (Nat.sub_le _ _).trans (mem_Ioc.mp hm).2
  have hlow : m - H - 1 ≤ m - 1 := by omega
  have hsum := sum_Ioc_consecutive powerWeight (Nat.zero_le _) hlow
  rw [sum_powerWeight, sum_powerWeight] at hsum
  unfold clippedWindow
  rw [min_eq_right htop]
  linarith only [hsum]

private theorem sum_power_windows_le (X H : ℕ) :
    ∑ m ∈ Ioc H X, clippedWindow powerWeight X H m ≤
      (psi X - theta X) * H := by
  have hnonneg (m : ℕ) : 0 ≤ clippedWindow powerWeight X H m :=
    sum_nonneg fun p _ => powerWeight_nonneg p
  have hsub : Ioc H X ⊆ Ioc 0 X := by
    intro m hm
    simp only [mem_Ioc] at hm ⊢
    omega
  have hrev := reverse_weighted_windows powerWeight (fun _ => 1) X H
  simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one, one_mul,
    ← sum_mul, sum_powerWeight] at hrev
  exact (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hnonneg m).trans
    (by linarith only [hrev, sum_nonneg fun m (_ : m ∈ Ioc X (X+H)) => hnonneg m])

private noncomputable def psiError (H k : ℕ) : ℝ :=
  psi ((k : ℝ) + H) - psi k - H

private noncomputable def thetaError (H m : ℕ) : ℝ :=
  |theta (m - 1 : ℕ) - theta (m - H - 1 : ℕ) - H|

private theorem sum_left_boundary_le (H : ℕ) :
    ∑ m ∈ Ioc 0 H, thetaError H m ≤ (Real.log 4 + 1) * H * H := by
  calc
    _ ≤ ∑ _m ∈ Ioc 0 H, (Real.log 4 + 1) * (H : ℝ) := by
      apply sum_le_sum
      intro m hm
      have hleft : m - H - 1 = 0 := by have := (mem_Ioc.mp hm).2; omega
      have htop : m - 1 ≤ H := (Nat.sub_le _ _).trans (mem_Ioc.mp hm).2
      unfold thetaError
      rw [hleft, Nat.cast_zero, theta_zero, sub_zero]
      have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hbound := (theta_le_log4_mul_x (Nat.cast_nonneg (m - 1))).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htop) hlog)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (theta_nonneg _), abs_of_nonneg (Nat.cast_nonneg H)]
      linarith only [hbound]
    _ = _ := by simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; ring

private theorem sum_full_windows_le (X H : ℕ) :
    ∑ m ∈ Ioc H X, thetaError H m ≤
      (∑ k ∈ range (X - H), |psiError H k|) + (psi X - theta X) * H := by
  have hshift :
      (∑ m ∈ Ioc H X, |psiError H (m - H - 1)|) =
        ∑ k ∈ range (X - H), |psiError H k| := by
    refine sum_bij (fun m _ => m - H - 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m hm
      simp only [mem_Ioc] at hm
      exact mem_range.mpr (by omega)
    · intro m hm n hn heq
      simp only [mem_Ioc] at hm hn
      omega
    · intro k hk
      rw [mem_range] at hk
      exact ⟨k + H + 1, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  calc
    _ ≤ ∑ m ∈ Ioc H X, (|psiError H (m - H - 1)| + clippedWindow powerWeight X H m) := by
      apply sum_le_sum
      intro m hm
      have hm' := mem_Ioc.mp hm
      have hfull : m - H - 1 + H = m - 1 := by omega
      have hmw : m ∈ Ioc 0 X := mem_Ioc.mpr ⟨by omega, hm'.2⟩
      have hw : 0 ≤ clippedWindow powerWeight X H m :=
        sum_nonneg fun p _ => powerWeight_nonneg p
      have heq : theta (m - 1 : ℕ) - theta (m - H - 1 : ℕ) - H =
          psiError H (m - H - 1) - clippedWindow powerWeight X H m := by
        rw [psiError, ← Nat.cast_add, hfull, power_window hmw]
        ring
      rw [thetaError, heq]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hw])
    _ ≤ _ := by rw [sum_add_distrib, hshift]; gcongr; exact sum_power_windows_le X H

/-- Finite Cauchy–Schwarz transfers any full-window mean-square bound (B) to the
smoothing module's exact discrepancy. The first term includes every truncated
window (1 le m le H). The last term bounds the total proper-prime-power mass. -/
public theorem shortIntervalError_le_of_mean_square {X H : ℕ} {B : ℝ} (hH : 0 < H) (hHX : H ≤ X)
    (hB : ∑ k ∈ range (X - H), (psi ((k : ℝ) + H) - psi k - H) ^ 2 ≤ B) :
    shortIntervalError X H ≤ (Real.log 4 + 1) * H +
      Real.sqrt ((X : ℝ) * B) / H + (psi X - theta X) := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hB0 : 0 ≤ B := (sum_nonneg fun _ _ => sq_nonneg _).trans hB
  have hcs := sum_mul_sq_le_sq_mul_sq (range (X - H))
      (fun _ => (1 : ℝ)) (fun k => |psiError H k|)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have habs : ∑ k ∈ range (X - H), |psiError H k| ≤ Real.sqrt ((X : ℝ) * B) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg X) hB0)]
    refine hcs.trans ((mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (X - H))).trans ?_)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hB0
  unfold shortIntervalError
  simp only [restrictedTheta_univ_nat]
  change (∑ m ∈ Ioc 0 X, thetaError H m) / H ≤ _
  rw [← sum_Ioc_consecutive _ (Nat.zero_le H) hHX, div_le_iff₀ hHr]
  have hsum := add_le_add (sum_left_boundary_le H) (sum_full_windows_le X H)
  calc
    _ ≤ (Real.log 4 + 1) * H * H + (Real.sqrt ((X : ℝ) * B) + (psi X - theta X) * H) :=
      hsum.trans (by gcongr)
    _ = _ := by simp only [add_mul, div_mul_cancel₀ _ hHr.ne']; ring

private theorem selberg_remainders_le {X H : ℕ} (hH : 1 ≤ H) (hHX : H ≤ X)
    (hHH : H ^ 2 ≤ X) :
    (X : ℝ) * H * (Real.log (X / H) + 3) ^ 2 +
      X * ((Real.log X + 2) ^ 2 / Real.sqrt H) + (H : ℝ) ^ 3 ≤
        3 * (X * H * (Real.log X + 3) ^ 2) := by
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hH.trans hHX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hXr
  have hdiv1 : 1 ≤ (X : ℝ) / H := (le_div_iff₀ (by positivity)).2
    (by simpa using (Nat.cast_le.mpr hHX : (H : ℝ) ≤ X))
  have hdivX : (X : ℝ) / H ≤ X := div_le_self (by positivity) hHr
  have hmain : (X : ℝ) * H * (Real.log (X / H) + 3) ^ 2 ≤
      X * H * (Real.log X + 3) ^ 2 := by
    have := Real.log_nonneg hdiv1
    gcongr
  have hsqrt : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hHr
  have hmiddle : (X : ℝ) * ((Real.log X + 2) ^ 2 / Real.sqrt H) ≤
      X * H * (Real.log X + 3) ^ 2 := by
    calc
      _ ≤ (X : ℝ) * (Real.log X + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) hsqrt) (by positivity)
      _ ≤ (X : ℝ) * (Real.log X + 3) ^ 2 := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hHr) (sq_nonneg _)
  have hcube : (H : ℝ) ^ 3 ≤ X * H * (Real.log X + 3) ^ 2 := by
    have hsquare : (H : ℝ) ^ 2 ≤ X := by exact_mod_cast hHH
    calc
      _ = (H : ℝ) ^ 2 * H := by ring
      _ ≤ X * H := mul_le_mul_of_nonneg_right hsquare (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (Real.log X)])
  linarith only [hmain, hmiddle, hcube]

/-- The finite estimate supplied by the exact Selberg input, uniformly for
1 ≤ H and H² ≤ X. -/
public theorem selberg_shortIntervalError_bound (hSelberg : SelbergSumBound) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ X H : ℕ, 1 ≤ H → H ^ 2 ≤ X →
      shortIntervalError X H ≤ (Real.log 4 + 1) * H +
        Real.sqrt (3 * A) * X * ((Real.log X + 3) / Real.sqrt H) + (psi X - theta X) := by
  obtain ⟨A, hA, hselberg⟩ := hSelberg
  refine ⟨A, hA, fun X H hH hHH => ?_⟩
  have hHX : H ≤ X := by
    have h : H * 1 ≤ H * H := Nat.mul_le_mul_left H hH
    exact (by simpa [pow_two] using h : H ≤ H ^ 2).trans hHH
  have hsum := (hselberg (X - H) H X hH hHX (Nat.sub_le _ _)).trans
    (mul_le_mul_of_nonneg_left (selberg_remainders_le hH hHX hHH) hA)
  have hfinite := shortIntervalError_le_of_mean_square (B := A * (3 * (X * H * (Real.log X + 3)^2)))
    (by omega) hHX hsum
  have hlog : 0 ≤ Real.log (X : ℝ) + 3 := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr (hH.trans hHX) : 1 ≤ (X : ℝ))
    linarith
  have hsqrt :
      Real.sqrt ((X : ℝ) * (A * (3 * (X * H * (Real.log X + 3) ^ 2)))) =
        Real.sqrt (3 * A) * X * (Real.log X + 3) * Real.sqrt H := by
    have hreorder :
        (X : ℝ) * (A * (3 * (X * H * (Real.log X + 3) ^ 2))) =
          3 * A * ((X : ℝ) ^ 2 * ((Real.log X + 3) ^ 2 * H)) := by ring
    rw [hreorder, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg X), Real.sqrt_sq hlog]
    ring
  rw [hsqrt, mul_div_assoc, Real.sqrt_div_self'] at hfinite
  simpa only [div_eq_mul_inv, mul_assoc, one_mul] using hfinite

open Filter
open scoped Topology

/-- The smoothing discrepancy is o(x) at the real cutoff X = ⌊x⌋₊
and window length H = ⌊x^η⌋₊, for every fixed 0 < η < 1/2. -/
public theorem selberg_shortIntervalError_tendsto_real (hSelberg : SelbergSumBound)
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    Tendsto (fun x : ℝ => shortIntervalError ⌊x⌋₊ ⌊x ^ η⌋₊ / x) atTop (𝓝 0) := by
  obtain ⟨A, hA, hbound⟩ := selberg_shortIntervalError_bound hSelberg
  obtain ⟨D, hD⟩ := psi_sub_theta_le_mul_sqrt
  let D₀ := max D 0
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hhalf : 0 < η / 2 := by positivity
  have hlogLimit : Tendsto (fun x : ℝ => (Real.log x + 3) / x ^ (η / 2)) atTop (𝓝 0) := by
    have hlog := (isLittleO_log_rpow_atTop hhalf).tendsto_div_nhds_zero
    have hconst : Tendsto (fun x : ℝ => 3 / x ^ (η / 2)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop hhalf).const_div_atTop (3 : ℝ)
    simpa only [← add_div, add_zero] using hlog.add hconst
  have hleftLimit : Tendsto (fun x : ℝ => x ^ (η - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (y := 1 - η) (by linarith)
  have hpowerLimit : Tendsto (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hupper : Tendsto (fun x : ℝ => (Real.log 4 + 1) * x ^ (η - 1) +
      (2 * Real.sqrt (3 * A)) * ((Real.log x + 3) / x ^ (η / 2)) +
      D₀ * x ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hleftLimit.const_mul (Real.log 4 + 1)).add
        (hlogLimit.const_mul (2 * Real.sqrt (3 * A)))).add
          (hpowerLimit.const_mul D₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    unfold shortIntervalError
    exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
      (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hη).eventually_ge_atTop 2]
      with x hx hxpow
    have hxpos : 0 < x := by linarith
    let X := ⌊x⌋₊
    let H := ⌊x ^ η⌋₊
    have hX₁ : 1 ≤ X := (Nat.one_le_floor_iff x).mpr hx
    have hXx : (X : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hH₁ : 1 ≤ H := (Nat.one_le_floor_iff (x ^ η)).mpr (by linarith)
    have hHupper : (H : ℝ) ≤ x ^ η := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
    have hHlower : x ^ η / 2 ≤ (H : ℝ) := by
      have h := Nat.lt_floor_add_one (x ^ η)
      change x ^ η < (H : ℝ) + 1 at h
      linarith
    have hHH : H ^ 2 ≤ X := by
      apply Nat.le_floor
      push_cast
      calc
        (H : ℝ) ^ 2 ≤ (x ^ η) ^ (2 : ℕ) := by gcongr
        _ = x ^ (η * 2) := by simpa using (Real.rpow_mul_natCast hxpos.le η 2).symm
        _ ≤ x := (Real.rpow_le_rpow_of_exponent_le hx (by linarith : η * 2 ≤ 1)).trans_eq
          (Real.rpow_one x)
    have hleft : (Real.log 4 + 1) * (H : ℝ) / x ≤
        (Real.log 4 + 1) * x ^ (η - 1) := by
      rw [Real.rpow_sub_one hxpos.ne', ← mul_div_assoc]
      gcongr
    have hsqrtLower : x ^ (η / 2) / 2 ≤ Real.sqrt H := by
      have hsq : (x ^ (η / 2)) ^ (2 : ℕ) = x ^ η := by
        rw [← Real.rpow_mul_natCast hxpos.le]
        norm_num
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [div_pow, hsq, Real.sq_sqrt (Nat.cast_nonneg H)]
      linarith
    have hratio : (Real.log (X : ℝ) + 3) / Real.sqrt H ≤
        2 * ((Real.log x + 3) / x ^ (η / 2)) := by
      have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_log hXpos hXx
      have hlogx := Real.log_nonneg hx
      calc
        _ ≤ (Real.log x + 3) / (x ^ (η / 2) / 2) := by gcongr
        _ = _ := by ring
    have hmain : (Real.sqrt (3 * A) * X * ((Real.log X + 3) / Real.sqrt H)) / x ≤
        (2 * Real.sqrt (3 * A)) * ((Real.log x + 3) / x ^ (η / 2)) := by
      have hXratio : (X : ℝ) / x ≤ 1 := (div_le_one hxpos).mpr hXx
      have hquot_nonneg : 0 ≤ (Real.log (X : ℝ) + 3) / Real.sqrt H :=
        div_nonneg (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hX₁ : (1 : ℝ) ≤ X)])
          (Real.sqrt_nonneg _)
      calc
        _ = Real.sqrt (3 * A) * (((X : ℝ) / x) * ((Real.log X + 3) / Real.sqrt H)) := by ring
        _ ≤ Real.sqrt (3 * A) * (1 * (2 * ((Real.log x + 3) / x ^ (η / 2)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hXratio hratio hquot_nonneg zero_le_one) (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hpower : (psi X - theta X) / x ≤ D₀ * x ^ (-(1 / 2) : ℝ) := by
      calc
        _ ≤ D₀ * Real.sqrt x / x := by
          apply div_le_div_of_nonneg_right _ hxpos.le
          calc
            _ ≤ D * Real.sqrt X := hD X
            _ ≤ D₀ * Real.sqrt X := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXx) hD₀
        _ = _ := by
          rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub_one hxpos.ne']
          congr 2
          ring
    change shortIntervalError X H / x ≤ _
    refine (div_le_div_of_nonneg_right (hbound X H hH₁ hHH) hxpos.le).trans ?_
    rw [add_div, add_div]
    exact add_le_add (add_le_add hleft hmain) hpower

end PetojevicTamura
