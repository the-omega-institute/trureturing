/- GID: D5/S3/LatticeGauge/KleinGrid/KleinGap
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/KleinGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed formula for the spectral gap of flux-pi hopping operators on Klein grids. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import D5.S3.LatticeGauge.KleinGrid.GaugeForm
import D5.S3.LatticeGauge.KleinGrid.WeightClasses
import D5.S3.LatticeGauge.KleinGrid.TwistedModes
import D5.S3.LatticeGauge.KleinGrid.KleinSpectrum
import D5.S3.LatticeGauge.KleinGrid.KleinZeroModes

/-!
# The spectral gap on the Klein-bottle grid

The absolute values of the eigenvalues of `D` are the numbers `2 √(cos² θ + cos² φ_k)` with
`θ ∈ Θ(k)`. For `n ≥ 3` the two summands can be minimised independently. The minimum of `|cos θ|` is
the number `a = gapA n h`, and the minimum of `|cos φ_k|` is `sin(δ/m)`, where `δ` is the distance
from `α - πm/2` to `πℤ`. For `n = 1`, and for `n = 2` with `h = 1`, only even `k` occur and
`cos² θ = 1`. For even `m` one then has `φ_{2j} = (α/2 + πj)/(m/2)`, so the same minimisation
applies to `m/2` and `α/2`.

For real weights with even `n` and `m` the phase `α` is `0` or `π` and `δ = 0`. The gap of a
nonsingular real weight is `2 sin(π/n)` for `n ≥ 4`, and it does not depend on `m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate
open scoped Real

namespace D5.S3.LatticeGauge.KleinGrid.KleinGap

open HoppingOperator GaugeForm WeightClasses TwistedModes KleinSpectrum KleinZeroModes
open private klein_rowHol_sign prod_mem_phaseGroup from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open private finrank_eigenspace_of_basis hasEigenvalue_iff_of_basis mem_theta_nat phi_add
  from D5.S3.LatticeGauge.KleinGrid.TwistedModes
open private theta_reflect mem_theta_Icc cos_pos_of_theta eigEven eigOdd klein_exists_eigenbasis
  from D5.S3.LatticeGauge.KleinGrid.KleinSpectrum
open private pow_sign from D5.S3.LatticeGauge.KleinGrid.KleinZeroModes

section Gap

variable {n m : ℕ}

private lemma sin_sq_add_int (x : ℝ) (q : ℤ) : Real.sin (x + q * π) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_add_int_mul_pi, mul_pow]
  have : ((-1 : ℝ) ^ q) ^ 2 = 1 := by
    rcases Int.even_or_odd q with h | h <;> rw [h.neg_one_zpow] <;> norm_num
  rw [this, one_mul]

private lemma cos_sq_eq_sin_sq (x : ℝ) : Real.cos x ^ 2 = Real.sin (π / 2 - x) ^ 2 := by
  rw [Real.sin_pi_div_two_sub]

private lemma sin_sq_int_ge {N : ℕ} (i : ℤ) (h : ¬ (N : ℤ) ∣ i) :
    Real.sin (π / N) ^ 2 ≤ Real.sin (π * i / N) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have hp := Real.pi_pos
  have h1 : 0 ≤ i % N := Int.emod_nonneg _ hNz.ne'
  have h2 : i % N < N := Int.emod_lt_of_pos _ hNz
  have h3 : i % N ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  have h4 := Int.emod_add_mul_ediv i N
  set r := i % N
  set q := i / N
  have e : π * i / N = π * r / N + q * π := by
    rw [← h4]; push_cast; field_simp
  rw [e, sin_sq_add_int]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : (1 : ℤ) ≤ r)
  have hr2 : (r : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : r + 1 ≤ N)
  have key : ∀ x : ℝ, 1 ≤ x → π * x / N ≤ π / 2 →
      Real.sin (π / N) ^ 2 ≤ Real.sin (π * x / N) ^ 2 := by
    intro x hx hx2
    have hle : π / N ≤ π * x / N := by
      apply div_le_div_of_nonneg_right _ hN'.le
      nlinarith
    have h0 : 0 ≤ Real.sin (π / N) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    exact pow_le_pow_left₀ h0 (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by have : 0 ≤ π / N := by positivity
          linarith) hx2 hle) 2
  by_cases hhalf : π * r / N ≤ π / 2
  · exact key r hr1 hhalf
  · have e2 : Real.sin (π * r / N) = Real.sin (π * (N - r) / N) := by
      rw [← Real.sin_pi_sub]; congr 1; field_simp
    rw [e2]
    refine key _ (by linarith) ?_
    have : π * (N - r) / N = π - π * r / N := by field_simp
    rw [this]; push Not at hhalf; linarith

/-- The least `|cos θ|` over `Θ(k)`: `0` for even `n` and `h = (-1)^{n/2}`, `sin(π/n)` for even `n`
and the other sign, `sin(π/2n)` for odd `n`. -/
noncomputable def gapA (n : ℕ) (h : ℂ) : ℝ := by
  classical
  exact if Odd n then Real.sin (π / (2 * n)) else if h = (-1) ^ (n / 2) then 0 else Real.sin (π / n)

private lemma pow_sub_sign (N : ℕ) (h1 : 1 ≤ N) : (-1 : ℂ) ^ (N - 1) = -(-1) ^ N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; ring

private lemma cos_theta_nat [NeZero n] (j : ℕ) :
    Real.cos (π * j / n) ^ 2 = Real.sin (π * ((n : ℤ) - 2 * j : ℤ) / ((2 * n : ℕ) : ℝ)) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [cos_sq_eq_sin_sq]
  congr 2
  push_cast; field_simp

private lemma gapA_le [NeZero n] {h : ℂ} (hh : h = 1 ∨ h = -1) {k : ℕ} {θ : ℝ}
    (hθ : θ ∈ theta n h k) : gapA n h ^ 2 ≤ Real.cos θ ^ 2 := by
  obtain ⟨j, h1, -, h3, rfl⟩ := (mem_theta_nat hh).mp hθ
  unfold gapA
  split_ifs with hn hs
  · rw [cos_theta_nat]
    have := sin_sq_int_ge (N := 2 * n) ((n : ℤ) - 2 * j) (by
      rintro ⟨c, hc⟩
      obtain ⟨N, rfl⟩ := hn
      push_cast at hc
      have : (2 * (N : ℤ) + 1) = 2 * (j + (2 * N + 1) * c) := by linear_combination hc
      omega)
    push_cast at this ⊢
    exact this
  · rw [zero_pow two_ne_zero]; positivity
  · obtain ⟨N, rfl⟩ := Nat.not_odd_iff_even.mp hn
    have hN := NeZero.pos (N + N)
    have hjN : j ≠ N := by
      rintro rfl
      apply hs
      rw [← h3, show (j + j) / 2 = j by omega]
    rw [cos_theta_nat]
    have := sin_sq_int_ge (N := N + N) ((N : ℤ) - j) (by
      rintro ⟨c, hc⟩
      push_cast at hc
      rcases lt_trichotomy c 0 with h0 | h0 | h0
      · have : ((N : ℤ) + N) * c ≤ ((N : ℤ) + N) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · rw [h0] at hc; omega
      · have : ((N : ℤ) + N) * 1 ≤ ((N : ℤ) + N) * c :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega)
    have hN0 : (N : ℝ) ≠ 0 := by
      have : N ≠ 0 := by omega
      exact_mod_cast this
    have e : π * ((((N + N : ℕ) : ℤ) - 2 * j : ℤ) : ℝ) / ((2 * (N + N) : ℕ) : ℝ) =
        π * (((N : ℤ) - j : ℤ) : ℝ) / ((N + N : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e]; exact this

private lemma gapA_attained [NeZero n] (hn3 : 3 ≤ n) {h : ℂ} (hh : h = 1 ∨ h = -1) (k : ℕ) :
    ∃ θ ∈ theta n h k, Real.cos θ ^ 2 = gapA n h ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold gapA
  split_ifs with hn hs
  · obtain ⟨N, rfl⟩ := hn
    have : ∃ j, (j = N ∨ j = N + 1) ∧ (-1 : ℂ) ^ j = h := by
      by_cases h1 : (-1 : ℂ) ^ N = h
      · exact ⟨N, Or.inl rfl, h1⟩
      · refine ⟨N + 1, Or.inr rfl, ?_⟩
        rw [pow_succ]
        rcases pow_sign N with e | e <;> rcases hh with rfl | rfl <;> simp_all
    obtain ⟨j, hj, hjh⟩ := this
    refine ⟨π * j / (2 * N + 1 : ℕ), (mem_theta_nat hh).mpr ⟨j, by omega, fun _ => by omega, hjh,
      rfl⟩,
      ?_⟩
    rw [cos_theta_nat]
    rcases hj with rfl | rfl
    · congr 2; push_cast; congr 1; ring
    · have : π * ((((2 * N + 1 : ℕ) : ℤ) - 2 * ((N + 1 : ℕ) : ℤ) : ℤ) : ℝ) /
          ((2 * (2 * N + 1) : ℕ) : ℝ) = -(π / (2 * ((2 * N + 1 : ℕ) : ℝ))) := by
        push_cast; ring
      rw [this, Real.sin_neg, neg_sq]
  · obtain ⟨N, rfl⟩ := Nat.not_odd_iff_even.mp hn
    rw [show (N + N) / 2 = N by omega] at hs
    refine ⟨π * N / (N + N : ℕ), (mem_theta_nat hh).mpr ⟨N, by omega, fun _ => by omega, hs.symm,
      rfl⟩,
      ?_⟩
    rw [cos_theta_nat]; push_cast
    rw [show π * ((N : ℝ) + N - 2 * N) / (2 * (N + N)) = 0 by ring]; simp
  · obtain ⟨N, rfl⟩ := Nat.not_odd_iff_even.mp hn
    rw [show (N + N) / 2 = N by omega] at hs
    refine ⟨π * (N - 1 : ℕ) / (N + N : ℕ), (mem_theta_nat hh).mpr
      ⟨N - 1, by omega, fun _ => by omega, ?_, rfl⟩, ?_⟩
    · rw [pow_sub_sign N (by omega)]
      rcases pow_sign N with e | e <;> rcases hh with rfl | rfl <;> simp_all
    · rw [cos_theta_nat]
      congr 2
      have hN0 : (N : ℝ) ≠ 0 := by
        have : N ≠ 0 := by omega
        exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast; field_simp; ring

/-- `δ(m,α)`, the distance from `α - πm/2` to `πℤ`. It lies in `[0, π/2]`. -/
noncomputable def phaseDist (m : ℕ) (α : ℝ) : ℝ :=
  Metric.infDist (α - π * m / 2) (Set.range fun z : ℤ => π * (z : ℝ))

private lemma phaseDist_spec (m : ℕ) (α : ℝ) :
    (∀ z : ℤ, phaseDist m α ≤ |α - π * m / 2 - π * z|) ∧
    ∃ z : ℤ, phaseDist m α = |α - π * m / 2 - π * z| := by
  set x := α - π * m / 2 with hx
  have hp := Real.pi_pos
  have h1 : ∀ z : ℤ, |x - π * round (x / π)| ≤ |x - π * z| := by
    intro z
    have h2 := round_le (x / π) z
    have e : ∀ w : ℤ, |x - π * w| = π * |x / π - w| := by
      intro w
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp
    rw [e, e]
    exact mul_le_mul_of_nonneg_left h2 hp.le
  have h2 : phaseDist m α = |x - π * round (x / π)| := by
    apply le_antisymm
    · have := Metric.infDist_le_dist_of_mem (x := x)
        (Set.mem_range_self (f := fun z : ℤ => π * (z : ℝ)) (round (x / π)))
      rwa [Real.dist_eq] at this
    · refine (Metric.le_infDist (Set.range_nonempty _)).mpr ?_
      rintro _ ⟨z, rfl⟩
      rw [Real.dist_eq]; exact h1 z
  exact ⟨fun z => h2 ▸ h1 z, _, h2⟩

/-- `δ ∈ [0, π/2]`. -/
private lemma phaseDist_mem (m : ℕ) (α : ℝ) : phaseDist m α ∈ Set.Icc 0 (π / 2) := by
  refine ⟨Metric.infDist_nonneg, ?_⟩
  have hp := Real.pi_pos
  have h1 := (phaseDist_spec m α).1 (round ((α - π * m / 2) / π))
  refine h1.trans ?_
  have h2 := abs_sub_round ((α - π * m / 2) / π)
  have e : |α - π * m / 2 - π * round ((α - π * m / 2) / π)| =
      π * |(α - π * m / 2) / π - round ((α - π * m / 2) / π)| := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp
  rw [e]
  nlinarith

private lemma cos_phi_sq [NeZero m] (α : ℝ) (k : ℕ) :
    Real.cos (phi m α k) ^ 2 = Real.sin ((α - π * m / 2 + π * k) / m) ^ 2 := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [cos_sq_eq_sin_sq, ← neg_sq, ← Real.sin_neg]
  congr 2
  unfold phi; field_simp; ring

private lemma gapB_le [NeZero m] (α : ℝ) (k : ℕ) :
    Real.sin (phaseDist m α / m) ^ 2 ≤ Real.cos (phi m α k) ^ 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hp := Real.pi_pos
  rw [cos_phi_sq]
  set y := (α - π * m / 2 + π * k) / m with hy
  set z := round (y / π)
  have h1 : Real.sin y ^ 2 = Real.sin |y - π * z| ^ 2 := by
    have e : y = (y - π * z) + z * π := by ring
    conv_lhs => rw [e, sin_sq_add_int]
    rcases abs_choice (y - π * z) with h | h <;> rw [h]
    rw [Real.sin_neg, neg_sq]
  rw [h1]
  have h2 : |y - π * z| ≤ π / 2 := by
    have h2 := abs_sub_round (y / π)
    have e : |y - π * z| = π * |y / π - z| := by
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp
    rw [e]
    calc π * |y / π - z| ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left h2 hp.le
      _ = π / 2 := by ring
  have h3 : phaseDist m α / m ≤ |y - π * z| := by
    have h4 := (phaseDist_spec m α).1 (m * z - k)
    rw [div_le_iff₀ hm]
    refine h4.trans (le_of_eq ?_)
    rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
    congr 1
    rw [hy]; push_cast; field_simp; ring
  have h5 := phaseDist_mem m α
  have h6 : 0 ≤ phaseDist m α / m := div_nonneg h5.1 hm.le
  exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi h6 (by linarith))
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 h3) 2

private lemma gapB_attained [NeZero m] (α : ℝ) :
    ∃ k < 2 * m, Real.cos (phi m α k) ^ 2 = Real.sin (phaseDist m α / m) ^ 2 := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hmz : (0 : ℤ) < 2 * m := by have := NeZero.pos m; omega
  obtain ⟨z, hz⟩ := (phaseDist_spec m α).2
  have h1 := Int.emod_nonneg (-z) hmz.ne'
  have h2 := Int.emod_lt_of_pos (-z) hmz
  have h3 := Int.emod_add_mul_ediv (-z) (2 * m)
  set q := (-z) / (2 * (m : ℤ))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = (-z) % (2 * m) := ⟨_, Int.toNat_of_nonneg h1⟩
  refine ⟨k, by omega, ?_⟩
  rw [← hk] at h3
  have h4 : (z : ℝ) = -(k + 2 * m * q) := by
    have : z = -(k + 2 * m * q) := by omega
    exact_mod_cast this
  rw [cos_phi_sq, hz]
  have h5 : Real.sin (|α - π * m / 2 - π * z| / m) ^ 2 =
      Real.sin ((α - π * m / 2 - π * z) / m) ^ 2 := by
    rcases abs_choice (α - π * m / 2 - π * z) with h | h <;> rw [h]
    rw [neg_div, Real.sin_neg, neg_sq]
  have e : (α - π * m / 2 - π * z) / m = (α - π * m / 2 + π * k) / m + ((2 * q : ℤ) : ℝ) * π := by
    rw [h4]; push_cast; field_simp; ring
  rw [h5, e, sin_sq_add_int]

/-- The absolute values of the eigenvalues. -/
private lemma klein_abs_eigenvalues [NeZero n] [NeZero m] (s : KleinFluxWeight n m)
    (hnm : Even (n * m)) {α : ℝ} (hα : colHol m s.ver = Complex.exp (α * Complex.I)) (r : ℝ) :
    (∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖) ↔
      ∃ k < 2 * m, ∃ θ ∈ theta n (rowHol n s.hor 0) k,
        r = 2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2) := by
  obtain ⟨b, hb⟩ := klein_exists_eigenbasis s hnm hα
  have habs : ∀ k θ, |if Even n then eigEven m α k θ else eigOdd m α k θ| =
      2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2) := by
    intro k θ
    have h0 : 0 ≤ 2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2) := by positivity
    unfold eigEven eigOdd
    split_ifs with h1 h2 h3 h4
    · exact abs_of_nonneg h0
    · rw [h3, Real.cos_pi_div_two, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]; simp
    · rw [abs_neg]; exact abs_of_nonneg h0
    · exact abs_of_nonneg h0
    · rw [abs_neg]; exact abs_of_nonneg h0
  constructor
  · rintro ⟨ν, h1, rfl⟩
    obtain ⟨⟨k, θ⟩, rfl⟩ := (hasEigenvalue_iff_of_basis b _ _ hb ν).mp h1
    exact ⟨k, k.2, θ, θ.2, by rw [Complex.norm_real, Real.norm_eq_abs, habs]⟩
  · rintro ⟨k, hk, θ, hθ, rfl⟩
    exact ⟨_, (hasEigenvalue_iff_of_basis b _ _ hb _).mpr ⟨⟨⟨k, hk⟩, ⟨θ, hθ⟩⟩, rfl⟩, by
      rw [Complex.norm_real, Real.norm_eq_abs, habs]⟩
/-! #### Small `n` -/

/-- For `n = 1`, and for `n = 2` with `h = 1`, `Θ(k)` is empty for odd `k` and `cos² θ = 1` on it
for even `k`. -/
private lemma theta_small [NeZero n] {h : ℂ} (hh : h = 1 ∨ h = -1)
    (hs : n = 1 ∨ n = 2 ∧ h = 1) {k : ℕ} {θ : ℝ} (hθ : θ ∈ theta n h k) :
    Even k ∧ Real.cos θ ^ 2 = 1 := by
  obtain ⟨j, h1, h2, h3, rfl⟩ := (mem_theta_nat hh).mp hθ
  rcases hs with rfl | ⟨rfl, rfl⟩
  · constructor
    · by_contra hk; have := h2 hk; omega
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  · have hj : j ≠ 1 := by rintro rfl; norm_num at h3
    constructor
    · by_contra hk; have := h2 hk; omega
    · rcases (by omega : j = 0 ∨ j = 2) with rfl | rfl
      · simp
      · rw [show π * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = π by push_cast; ring]; simp

private lemma theta_nonempty [NeZero n] {h : ℂ} (hh : h = 1 ∨ h = -1) {k : ℕ} (hk : Even k) :
    ∃ θ, θ ∈ theta n h k := by
  have hn := NeZero.pos n
  rcases hh with rfl | rfl
  · exact ⟨_, (mem_theta_nat (Or.inl rfl)).mpr ⟨0, by omega, fun h => absurd hk h, by simp, rfl⟩⟩
  · exact ⟨_, (mem_theta_nat (Or.inr rfl)).mpr ⟨1, by omega, fun h => absurd hk h, by simp, rfl⟩⟩

private lemma phi_double (M : ℕ) (α : ℝ) (j : ℕ) : phi (M + M) α (j + j) = phi M (α / 2) j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [phi]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold phi; push_cast; field_simp; ring

/-- Outside the small cases the two minima are attained at the same index `k`. -/
private lemma gap_attained [NeZero n] [NeZero m] (hnm : Even (n * m)) {h : ℂ} (hh : h = 1 ∨ h = -1)
    (α : ℝ) (hs : ¬ ((n = 1 ∨ n = 2 ∧ h = 1) ∧ Even m)) :
    ∃ k < 2 * m, ∃ θ ∈ theta n h k, Real.cos θ ^ 2 = gapA n h ^ 2 ∧
      Real.cos (phi m α k) ^ 2 = Real.sin (phaseDist m α / m) ^ 2 := by
  have hn0 := NeZero.pos n
  have hm0 := NeZero.pos m
  obtain ⟨k, hk, h1⟩ := gapB_attained (m := m) α
  by_cases hn3 : 3 ≤ n
  · obtain ⟨θ, hθ, h2⟩ := gapA_attained hn3 hh k
    exact ⟨k, hk, θ, hθ, h2, h1⟩
  have hn2 : n = 2 := by
    by_contra hne
    have : n = 1 := by omega
    subst this
    exact hs ⟨Or.inl rfl, by simpa using hnm⟩
  subst hn2
  rcases hh with rfl | rfl
  · have hm : Odd m := by
      rw [← Nat.not_even_iff_odd]; exact fun hm => hs ⟨Or.inr ⟨rfl, rfl⟩, hm⟩
    have hA : gapA 2 1 = 1 := by
      unfold gapA
      rw [ite_eq_right (by decide), ite_eq_right (by norm_num)]
      push_cast; exact Real.sin_pi_div_two
    have main : ∀ k < 2 * m, Even k → Real.cos (phi m α k) ^ 2 = Real.sin (phaseDist m α / m) ^ 2 →
        ∃ k < 2 * m, ∃ θ ∈ theta 2 1 k, Real.cos θ ^ 2 = gapA 2 1 ^ 2 ∧
          Real.cos (phi m α k) ^ 2 = Real.sin (phaseDist m α / m) ^ 2 := by
      intro k hk hke h1
      obtain ⟨θ, hθ⟩ := theta_nonempty (n := 2) (Or.inl rfl) hke
      have h2 := (theta_small (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) hθ).2
      exact ⟨k, hk, θ, hθ, by rw [hA, h2]; norm_num, h1⟩
    rcases Nat.even_or_odd k with hke | hko
    · exact main k hk hke h1
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · refine main (k + m) (by omega) (hko.add_odd hm) ?_
        rw [phi_add, Real.cos_add_pi, neg_sq, h1]
      · refine main (k - m) (by omega) (Nat.Odd.sub_odd hko hm) ?_
        have := phi_add m α (k - m)
        rw [Nat.sub_add_cancel hkm] at this
        rw [this, Real.cos_add_pi, neg_sq] at h1
        exact h1
  · refine ⟨k, hk, _, (mem_theta_nat (Or.inr rfl)).mpr
      ⟨1, by omega, fun _ => by omega, by norm_num, rfl⟩, ?_, h1⟩
    have hA : gapA 2 (-1) = 0 := by
      unfold gapA
      rw [ite_eq_right (by decide), ite_eq_left (by norm_num)]
    rw [hA]; push_cast; rw [mul_one, Real.cos_pi_div_two]

/-- **Gap formula.** Let `n m` be even, `h` the row holonomy and `κ = e^{iα}` the column holonomy.
The smallest absolute value of an eigenvalue of `D` is `2 √(a² + sin²(δ/m))`. Here `δ` is the
distance from `α - πm/2` to `πℤ`, and `a` is `sin(π/2n)` for odd `n`, `0` for even `n` with
`h = (-1)^{n/2}` and `sin(π/n)` for the other even `n`. The only exceptions are `n = 1`, and `n = 2`
with `h = 1`, both for even `m`. There the value is `2 √(1 + sin²(2δ'/m))`, where `δ'` is the
distance from `α/2 - πm/4` to `πℤ`. -/
theorem klein_gap [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hnm : Even (n * m)) {α : ℝ}
    (hα : colHol m s.ver = Complex.exp (α * Complex.I)) :
    IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
      (if (n = 1 ∨ n = 2 ∧ rowHol n s.hor 0 = 1) ∧ Even m
        then 2 * √(1 + Real.sin (phaseDist (m / 2) (α / 2) / (m / 2 : ℕ)) ^ 2)
        else 2 * √(gapA n (rowHol n s.hor 0) ^ 2 + Real.sin (phaseDist m α / m) ^ 2)) := by
  have hh := klein_rowHol_sign s hnm
  split_ifs with hs
  · obtain ⟨hs, M, rfl⟩ := hs
    rw [show (M + M) / 2 = M by omega]
    have : NeZero M := ⟨by have := NeZero.pos (M + M); omega⟩
    constructor
    · rw [Set.mem_ofPred_eq, klein_abs_eigenvalues s hnm hα]
      obtain ⟨j, hj, h1⟩ := gapB_attained (m := M) (α / 2)
      obtain ⟨θ, hθ⟩ := theta_nonempty (n := n) hh (k := j + j) ⟨j, rfl⟩
      exact ⟨j + j, by omega, θ, hθ, by rw [phi_double, h1, (theta_small hh hs hθ).2]⟩
    · intro r hr
      rw [Set.mem_ofPred_eq, klein_abs_eigenvalues s hnm hα] at hr
      obtain ⟨k, -, θ, hθ, rfl⟩ := hr
      obtain ⟨⟨j, rfl⟩, h1⟩ := theta_small hh hs hθ
      have h2 := gapB_le (m := M) (α / 2) j
      rw [phi_double, h1]
      gcongr
  · constructor
    · rw [Set.mem_ofPred_eq, klein_abs_eigenvalues s hnm hα]
      obtain ⟨k, hk, θ, hθ, h1, h2⟩ := gap_attained hnm hh α hs
      exact ⟨k, hk, θ, hθ, by rw [h1, h2]⟩
    · intro r hr
      rw [Set.mem_ofPred_eq, klein_abs_eigenvalues s hnm hα] at hr
      obtain ⟨k, -, θ, hθ, rfl⟩ := hr
      have h1 := gapA_le hh hθ
      have h2 := gapB_le (m := m) α k
      gcongr

end Gap

section RealGap

variable {n m : ℕ}

private lemma exists_real_phase {κ : ℂ} (hκ : κ = 1 ∨ κ = -1) :
    ∃ c : ℕ, c ≤ 1 ∧ κ = (-1) ^ c ∧ κ = Complex.exp ((π * c : ℝ) * Complex.I) := by
  rcases hκ with rfl | rfl
  · exact ⟨0, by omega, by simp, by simp⟩
  · exact ⟨1, le_refl _, by simp, by simp [Complex.exp_pi_mul_I]⟩

private lemma phaseDist_real (hm : Even m) (c : ℕ) : phaseDist m (π * c) = 0 := by
  obtain ⟨M, rfl⟩ := hm
  apply le_antisymm _ (phaseDist_mem _ _).1
  refine ((phaseDist_spec (M + M) (π * c)).1 (c - M)).trans (le_of_eq ?_)
  rw [abs_eq_zero]; push_cast; ring

private lemma cos_phi_real_eq_zero {M : ℕ} (hM : 0 < M) {c : ℕ} (hc : c ≤ 1) {k : ℕ}
    (hk : k < 2 * (M + M)) :
    Real.cos (phi (M + M) (π * c) k) = 0 ↔ k = M - c ∨ k = 3 * M - c := by
  have hp := Real.pi_pos.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : phi (M + M) (π * c) k = π * (c + k) / (2 * M) := by unfold phi; push_cast; ring
  rw [e, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    have h1 : ((c : ℝ) + k) = (2 * z + 1) * M := by field_simp at hz; linarith
    have h2 : ((c : ℤ) + k) = (2 * z + 1) * M := by exact_mod_cast h1
    have hz0 : 0 ≤ z := by
      by_contra hneg
      have : (2 * z + 1) * (M : ℤ) ≤ (-1) * M := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hz1 : z ≤ 1 := by
      by_contra hneg
      have : 5 * (M : ℤ) ≤ (2 * z + 1) * M := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> omega
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    · refine ⟨1, ?_⟩
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring

private lemma sqrt_add_eq {x y a : ℝ} (hx : a ^ 2 ≤ x ^ 2) (h : √(x ^ 2 + y ^ 2) = a) :
    y = 0 ∧ x ^ 2 = a ^ 2 := by
  have h1 : x ^ 2 + y ^ 2 = a ^ 2 := by rw [← h, Real.sq_sqrt (by positivity)]
  have h2 : y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg y)
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp h2, by linarith⟩

private lemma klein_real_gap_multiplicity [NeZero m] (s : KleinFluxWeight n m) (hs : IsRealSign
    s.hor s.ver)
    (hn : Even n) (hn3 : 3 ≤ n) (hm : Even m) (hns : LinearMap.ker s.D = ⊥) :
    IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖} (2 * Real.sin (π / n)) ∧
    Module.finrank ℂ (s.D.eigenspace ((2 * Real.sin (π / n) : ℝ) : ℂ)) = 2 ∧
    Module.finrank ℂ (s.D.eigenspace ((-(2 * Real.sin (π / n)) : ℝ) : ℂ)) = 2 := by
  have : NeZero n := ⟨by omega⟩
  have hnm : Even (n * m) := hn.mul_right m
  have hh := klein_rowHol_sign s hnm
  have hsing : rowHol n s.hor 0 ≠ (-1) ^ (n / 2) := fun h =>
    by
      have h1 := (klein_nullity s hnm).2 hs
      rw [ite_eq_left ⟨hn, hm, h⟩, hns, finrank_bot] at h1
      exact two_ne_zero h1.symm
  obtain ⟨c, hc, -, hα⟩ := exists_real_phase
    (prod_mem_phaseGroup (S := signs) inferInstance (fun i => (hs 0 i).2) m)
  change colHol m s.ver = _ at hα
  have hA : gapA n (rowHol n s.hor 0) = Real.sin (π / n) := by
    unfold gapA; rw [ite_eq_right (Nat.not_odd_iff_even.mpr hn), ite_eq_right hsing]
  have hpi := Real.pi_pos
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn1 : 0 < π / n := by positivity
  have hn2 : π / n ≤ π / 3 := by gcongr
  have ha : 0 < Real.sin (π / n) := Real.sin_pos_of_pos_of_lt_pi hn1 (by linarith)
  refine ⟨?_, ?_⟩
  · have := klein_gap s hnm hα
    rwa [ite_eq_right (by omega), hA, phaseDist_real hm, zero_div, Real.sin_zero,
      zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq ha.le] at this
  obtain ⟨h, hdef⟩ : ∃ h, rowHol n s.hor 0 = h := ⟨_, rfl⟩
  have hbas := klein_exists_eigenbasis s hnm hα
  rw [hdef] at hbas hh hA
  obtain ⟨b, hb⟩ := hbas
  simp only [hn, ite_true] at hb
  obtain ⟨M, rfl⟩ := hm
  have hM : 0 < M := by have := NeZero.pos (M + M); omega
  have hcos0 : Real.cos (π / 2 - π / n) = Real.sin (π / n) := Real.cos_pi_div_two_sub _
  have hθ0 : ∀ k, π / 2 - π / n ∈ theta n h k := by
    intro k
    obtain ⟨θ, h1, h2⟩ := gapA_attained hn3 hh k
    rw [hA, ← hcos0] at h2
    have hI := mem_theta_Icc h1
    have hJ : π / 2 - π / n ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
    · rwa [Real.injOn_cos hI hJ h3] at h1
    · rw [← Real.cos_pi_sub] at h3
      have := Real.injOn_cos hI ⟨by linarith, by linarith⟩ h3
      have h4 := theta_reflect hn hh h1
      rwa [this, sub_sub_cancel] at h4
  have hmid : ∀ k, π / 2 ∉ theta n h k := by
    intro k hk
    have h1 := gapA_le hh hk
    rw [hA, Real.cos_pi_div_two] at h1
    nlinarith
  have hval : ∀ {k : ℕ} {θ : ℝ}, k < 2 * (M + M) → θ ∈ theta n h k →
      √(Real.cos θ ^ 2 + Real.cos (phi (M + M) (π * c) k) ^ 2) = Real.sin (π / n) →
      (k = M - c ∨ k = 3 * M - c) ∧ Real.cos θ ^ 2 = Real.cos (π / 2 - π / n) ^ 2 := by
    intro k θ hk hθ he
    have h1 := gapA_le hh hθ
    rw [hA] at h1
    obtain ⟨h2, h3⟩ := sqrt_add_eq h1 he
    exact ⟨(cos_phi_real_eq_zero hM hc hk).mp h2, by rw [h3, hcos0]⟩
  have hk1 : M - c < 2 * (M + M) := by omega
  have hk2 : 3 * M - c < 2 * (M + M) := by omega
  have hφ1 := (cos_phi_real_eq_zero hM hc hk1).mpr (Or.inl rfl)
  have hφ2 := (cos_phi_real_eq_zero hM hc hk2).mpr (Or.inr rfl)
  have hlt : π / 2 - π / n < π / 2 := by linarith
  have hgt : ¬ π - (π / 2 - π / n) < π / 2 := by linarith
  have hne : ¬ π - (π / 2 - π / n) = π / 2 := by intro h; linarith
  constructor
  · rw [finrank_eigenspace_of_basis b _ _ hb, Nat.card_eq_two_iff]
    refine ⟨⟨⟨⟨M - c, hk1⟩, _, hθ0 _⟩, ?_⟩, ⟨⟨⟨3 * M - c, hk2⟩, _, hθ0 _⟩, ?_⟩, ?_, ?_⟩
    · simp only [eigEven, hlt, ite_true, hφ1, hcos0]
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha.le]
    · simp only [eigEven, hlt, ite_true, hφ2, hcos0]
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha.le]
    · intro heq
      have : M - c = 3 * M - c := congrArg (fun q => (q.1.1 : ℕ)) heq
      omega
    · rw [Set.eq_univ_iff_forall]
      rintro ⟨⟨⟨k, hk⟩, θ, hθ⟩, hp⟩
      have hp' : eigEven (M + M) (π * c) k θ = 2 * Real.sin (π / n) := Complex.ofReal_injective hp
      have hs0 := Real.sqrt_nonneg (Real.cos θ ^ 2 + Real.cos (phi (M + M) (π * c) k) ^ 2)
      unfold eigEven at hp'
      split_ifs at hp' with h1 h2
      · obtain ⟨h3, h4⟩ := hval hk hθ (by linarith)
        have hθe : θ = π / 2 - π / n := by
          have h5 := cos_pos_of_theta hθ h1
          have h6 : 0 < Real.cos (π / 2 - π / n) := hcos0 ▸ ha
          exact Real.injOn_cos (mem_theta_Icc hθ) ⟨by linarith, by linarith⟩
            ((sq_eq_sq₀ h5.le h6.le).mp h4)
        subst hθe
        rcases h3 with rfl | rfl <;> simp
      · exact absurd (h2 ▸ hθ) (hmid k)
      · linarith
  · rw [finrank_eigenspace_of_basis b _ _ hb, Nat.card_eq_two_iff]
    refine ⟨⟨⟨⟨M - c, hk1⟩, _, theta_reflect hn hh (hθ0 _)⟩, ?_⟩,
      ⟨⟨⟨3 * M - c, hk2⟩, _, theta_reflect hn hh (hθ0 _)⟩, ?_⟩, ?_, ?_⟩
    · simp only [eigEven, hgt, hne, ite_false, hφ1, Real.cos_pi_sub, hcos0]
      rw [zero_pow two_ne_zero, add_zero, neg_sq, Real.sqrt_sq ha.le]
    · simp only [eigEven, hgt, hne, ite_false, hφ2, Real.cos_pi_sub, hcos0]
      rw [zero_pow two_ne_zero, add_zero, neg_sq, Real.sqrt_sq ha.le]
    · intro heq
      have : M - c = 3 * M - c := congrArg (fun q => (q.1.1 : ℕ)) heq
      omega
    · rw [Set.eq_univ_iff_forall]
      rintro ⟨⟨⟨k, hk⟩, θ, hθ⟩, hp⟩
      have hp' : eigEven (M + M) (π * c) k θ = -(2 * Real.sin (π / n)) :=
        Complex.ofReal_injective hp
      have hs0 := Real.sqrt_nonneg (Real.cos θ ^ 2 + Real.cos (phi (M + M) (π * c) k) ^ 2)
      unfold eigEven at hp'
      split_ifs at hp' with h1 h2
      · linarith
      · exact absurd (h2 ▸ hθ) (hmid k)
      · obtain ⟨h3, h4⟩ := hval hk hθ (by linarith)
        have h7 : π - θ < π / 2 := by
          have : π / 2 < θ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          linarith
        have hθ' := theta_reflect hn hh hθ
        have hθe : θ = π - (π / 2 - π / n) := by
          have h5 := cos_pos_of_theta hθ' h7
          have h6 : 0 < Real.cos (π / 2 - π / n) := hcos0 ▸ ha
          have h8 : Real.cos (π - θ) ^ 2 = Real.cos (π / 2 - π / n) ^ 2 := by
            rw [Real.cos_pi_sub, neg_sq]; exact h4
          have := Real.injOn_cos (mem_theta_Icc hθ') ⟨by linarith, by linarith⟩
            ((sq_eq_sq₀ h5.le h6.le).mp h8)
          linarith
        subst hθe
        rcases h3 with rfl | rfl <;> simp
private lemma half_phase_gap {N : ℕ} [NeZero N] {h : ℂ} (hh : h = 1 ∨ h = -1) :
    ∃ α : ℝ, h = Complex.exp (2 * α * Complex.I) ∧
      Real.sin (phaseDist N α / N) ^ 2 =
        (if h = (-1) ^ N then 0 else Real.sin (π / (2 * N : ℕ))) ^ 2 := by
  obtain ⟨c, hc, h1, h2⟩ := exists_real_phase hh
  have hp := Real.pi_pos
  have hpar : h = (-1) ^ N ↔ Even (c + N) := by
    rw [h1]
    constructor
    · intro h3
      by_contra hodd
      have h4 := (Nat.not_even_iff_odd.mp hodd).neg_one_pow (α := ℂ)
      rw [pow_add, h3, ← mul_pow] at h4
      norm_num at h4
    · intro h3
      have h4 := h3.neg_one_pow (α := ℂ)
      rw [pow_add] at h4
      rcases pow_sign c with e | e <;> rcases pow_sign N with e' | e' <;> rw [e, e'] at h4 ⊢ <;>
        norm_num at h4
  refine ⟨π * c / 2, by rw [h2]; congr 1; push_cast; ring, ?_⟩
  split_ifs with h3
  · have : phaseDist N (π * c / 2) = 0 := by
      apply le_antisymm _ (phaseDist_mem _ _).1
      obtain ⟨j, hj⟩ := hpar.mp h3
      refine ((phaseDist_spec N (π * c / 2)).1 (j - N)).trans (le_of_eq ?_)
      have hj' : (c : ℝ) + N = j + j := by exact_mod_cast hj
      rw [abs_eq_zero]; push_cast; linear_combination (π / 2) * hj'
    rw [this]; simp
  · have h4 : phaseDist N (π * c / 2) = π / 2 := by
      apply le_antisymm (phaseDist_mem _ _).2
      obtain ⟨z, hz⟩ := (phaseDist_spec N (π * c / 2)).2
      rw [hz]
      have e : π * c / 2 - π * N / 2 - π * z = π / 2 * ((c - N - 2 * z : ℤ) : ℝ) :=
        by push_cast; ring
      rw [e, abs_mul, abs_of_pos (by positivity)]
      have hne : (c - N - 2 * z : ℤ) ≠ 0 := by
        intro h0
        apply h3
        rw [hpar]
        have : Even ((c : ℤ) + N) := ⟨N + z, by omega⟩
        exact_mod_cast this
      have : (1 : ℝ) ≤ |((c - N - 2 * z : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith
    rw [h4]; congr 2; push_cast; ring
private lemma klein_real_gap_two [NeZero n] [NeZero m] (s : KleinFluxWeight n m)
    (hs : IsRealSign s.hor s.ver) (hn : n = 2) (hm : Even m) (hh : rowHol n s.hor 0 = 1) :
    IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
      (if colHol m s.ver = (-1) ^ (m / 2) then 2 else 2 * √(1 + Real.sin (π / m) ^ 2)) := by
  have hnm : Even (n * m) := hm.mul_left n
  obtain ⟨M, rfl⟩ := hm
  have : NeZero M := ⟨by have := NeZero.pos (M + M); omega⟩
  obtain ⟨α, hα, hA⟩ := half_phase_gap (N := M) (h := colHol (M + M) s.ver)
    (prod_mem_phaseGroup (S := signs) inferInstance (fun i => (hs 0 i).2) (M + M))
  have hgap := klein_gap s hnm (α := 2 * α) (by rw [hα]; push_cast; rfl)
  rw [ite_eq_left ⟨Or.inr ⟨hn, hh⟩, M, rfl⟩, show (M + M) / 2 = M by omega,
    show 2 * α / 2 = α by ring, hA] at hgap
  rw [show (M + M) / 2 = M by omega]
  split_ifs at hgap ⊢ with hsg
  · simpa using hgap
  · rwa [two_mul M] at hgap

/-- **Gap of the real weights.** Let `n` and `m` be even and let `D` be the operator of a real
flux-`π` weight with trivial kernel. If `n ≥ 4`, the smallest absolute value of an eigenvalue is
`2 sin(π/n)`, whatever `m`, and the eigenvalues `2 sin(π/n)` and `-2 sin(π/n)` have multiplicity `2`
each. If `n = 2`, it is `2` for `κ = (-1)^{m/2}` and `2 √(1 + sin²(π/m))` for `κ = -(-1)^{m/2}`. -/
theorem klein_real_gap [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hs : IsRealSign s.hor s.ver)
    (hn : Even n) (hm : Even m) (hns : LinearMap.ker s.D = ⊥) :
    (4 ≤ n → IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖} (2 * Real.sin (π / n)) ∧
      Module.finrank ℂ (s.D.eigenspace ((2 * Real.sin (π / n) : ℝ) : ℂ)) = 2 ∧
      Module.finrank ℂ (s.D.eigenspace ((-(2 * Real.sin (π / n)) : ℝ) : ℂ)) = 2) ∧
    (n = 2 → IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
      (if colHol m s.ver = (-1) ^ (m / 2) then 2 else 2 * √(1 + Real.sin (π / m) ^ 2))) := by
  refine ⟨fun hn4 => klein_real_gap_multiplicity s hs hn (by omega) hm hns, fun hn2 => ?_⟩
  refine klein_real_gap_two s hs hn2 hm ?_
  refine (klein_rowHol_sign s (hn.mul_right m)).resolve_right fun h => ?_
  have h1 := (klein_nullity s (hn.mul_right m)).2 hs
  rw [ite_eq_left ⟨hn, hm, by rw [h, hn2]; norm_num⟩, hns, finrank_bot] at h1
  exact two_ne_zero h1.symm

end RealGap

end D5.S3.LatticeGauge.KleinGrid.KleinGap
