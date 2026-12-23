/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/DiscreteSpectralHeat
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/DiscreteSpectralHeat
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Infinite discrete spectral heat certificates for the two cap energy blocks. -/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete spectral heat certificates

The coefficients are nonnegative summable spectral masses, with all multiplicities
and companion factors already aggregated at each energy. No finite support is assumed.
The total integer energy is `E = 3 H_tot`, with target 4 and remainder `7 + k`.
In the physical sector, energies are 2, 3 and `4 + k`. Adjacent moments cancel
energy 2 exactly. These scalar results do not construct the original marked cap,
its sector projections, or its discrete spectral resolution.
-/

noncomputable section
open Filter Topology

namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat

/-- Bounded diagonal spectral moment. -/
def moment (c q : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k, c k * q k ^ n

/-- Arbitrary finite energy cutoff of the same diagonal moment. -/
def cutoff (c q : ℕ → ℝ) (n N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, c k * q k ^ n

private lemma moment_summable {c q : ℕ → ℝ} (hc : Summable c)
    (h0 : ∀ k, 0 ≤ c k) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (n : ℕ) :
    Summable (fun k => c k * q k ^ n) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (h0 k) (pow_nonneg (hq k).1 n))
    (fun k => ?_) hc
  exact mul_le_of_le_one_right (h0 k) (pow_le_one₀ (hq k).1 (hq k).2)

private lemma moment_nonneg {c q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ c k)
    (hq : ∀ k, 0 ≤ q k) (n : ℕ) : 0 ≤ moment c q n :=
  tsum_nonneg (fun k => mul_nonneg (h0 k) (pow_nonneg (hq k) n))

private lemma moment_contract {c q : ℕ → ℝ} {r : ℝ} (hc : Summable c)
    (h0 : ∀ k, 0 ≤ c k) (hr1 : r ≤ 1)
    (hq : ∀ k, 0 ≤ q k ∧ q k ≤ r) (n : ℕ) :
    moment c q (n + 1) ≤ r * moment c q n := by
  have hq1 : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k => ⟨(hq k).1, (hq k).2.trans hr1⟩
  rw [moment, moment, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (moment_summable hc h0 hq1 (n + 1))
    ((moment_summable hc h0 hq1 n).mul_left r)
  intro k
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left (hq k).2
    (mul_nonneg (h0 k) (pow_nonneg (hq k).1 n))]

private lemma moment_bound {c q : ℕ → ℝ} {r : ℝ} (hc : Summable c)
    (h0 : ∀ k, 0 ≤ c k) (hr1 : r ≤ 1)
    (hq : ∀ k, 0 ≤ q k ∧ q k ≤ r) (n : ℕ) :
    moment c q n ≤ r ^ n * ∑' k, c k := by
  have hq1 : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k => ⟨(hq k).1, (hq k).2.trans hr1⟩
  rw [moment, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (moment_summable hc h0 hq1 n) (hc.mul_left _)
  intro k
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hq k).1 (hq k).2 n) (h0 k)

private lemma moment_tendsto {c q : ℕ → ℝ} {r : ℝ} (hc : Summable c)
    (h0 : ∀ k, 0 ≤ c k) (hr : 0 ≤ r) (hr1 : r < 1)
    (hq : ∀ k, 0 ≤ q k ∧ q k ≤ r) :
    Tendsto (moment c q) atTop (𝓝 0) := by
  apply squeeze_zero (moment_nonneg h0 (fun k => (hq k).1))
    (moment_bound hc h0 hr1.le hq)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const (∑' k, c k)

private lemma cutoff_tendsto {c q : ℕ → ℝ} (hc : Summable c)
    (h0 : ∀ k, 0 ≤ c k) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (n : ℕ) :
    Tendsto (cutoff c q n) atTop (𝓝 (moment c q n)) :=
  (moment_summable hc h0 hq n).hasSum.tendsto_sum_nat

private lemma interval_certificate {c q : ℕ → ℝ} {r b : ℝ}
    (hc : Summable c) (h0 : ∀ k, 0 ≤ c k) (hb : 0 ≤ b)
    (hr : 0 < r) (hr1 : r < 1) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ r) :
    (∀ n, let M := fun j => b + moment c q j
      max 0 ((M (n + 1) - r * M n) / (1 - r)) ≤ b ∧
      b ≤ M (n + 1) ∧
      M (n + 1) - max 0 ((M (n + 1) - r * M n) / (1 - r)) ≤
        r / (1 - r) * (M n - M (n + 1)) ∧
      M (n + 1) - b ≤ r ^ (n + 1) * ∑' k, c k) ∧
    Tendsto (fun n => b + moment c q n) atTop (𝓝 b) ∧
    Tendsto (fun n => max 0 (((b + moment c q (n + 1)) -
      r * (b + moment c q n)) / (1 - r))) atTop (𝓝 b) := by
  have hd : 0 < 1 - r := sub_pos.mpr hr1
  have ht := moment_tendsto hc h0 hr.le hr1 hq
  have hM : Tendsto (fun n => b + moment c q n) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add ht
  refine ⟨?_, hM, ?_⟩
  · intro n
    dsimp only
    have hnn := moment_nonneg h0 (fun k => (hq k).1) (n + 1)
    have hcon := moment_contract hc h0 hr1.le hq n
    have hl : ((b + moment c q (n + 1)) - r * (b + moment c q n)) /
        (1 - r) ≤ b := (div_le_iff₀ hd).mpr (by nlinarith)
    refine ⟨max_le hb hl, by linarith, ?_, ?_⟩
    · have hh := le_max_right (0 : ℝ)
        (((b + moment c q (n + 1)) - r * (b + moment c q n)) / (1 - r))
      have he : (b + moment c q (n + 1)) -
          (((b + moment c q (n + 1)) - r * (b + moment c q n)) / (1 - r)) =
          r / (1 - r) * ((b + moment c q n) - (b + moment c q (n + 1))) := by
        field_simp
        ring
      linarith
    · simpa only [add_sub_cancel_left] using moment_bound hc h0 hr1.le hq (n + 1)
  · have hs := hM.comp (tendsto_add_atTop_nat 1)
    have hl := (hs.sub (hM.const_mul r)).div_const (1 - r)
    have he : (b - r * b) / (1 - r) = b :=
      (div_eq_iff (ne_of_gt hd)).mpr (by ring)
    simpa only [he, max_eq_right hb, Function.comp_apply] using
      (tendsto_const_nhds (x := (0 : ℝ))).max hl

/-- The exact dyadic multiplier at integer energy `e`. -/
def dyadic (e : ℕ) : ℝ := (1 / 2 : ℝ) ^ e

private lemma dyadic_bounds (a k : ℕ) :
    0 ≤ dyadic (a + k) ∧ dyadic (a + k) ≤ dyadic a := by
  constructor
  · unfold dyadic
    positivity
  · unfold dyadic
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

/-- Unnormalized heat on total energy 4 and the complete tail at energies `7 + k`. -/
def totalHeat (b : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  b * dyadic 4 ^ n + moment c (fun k => dyadic (7 + k)) n

/-- Normalization is the literal factor `2^(4n)`. -/
def totalMoment (b : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (4 * n) * totalHeat b c n

private lemma total_scaling (b : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    totalMoment b c n = b + moment c (fun k => dyadic (3 + k)) n := by
  have ht : (2 : ℝ) ^ (4 * n) * dyadic 4 ^ n = 1 := by
    rw [pow_mul, ← mul_pow]
    norm_num [dyadic]
  have hk (k : ℕ) : (2 : ℝ) ^ (4 * n) * dyadic (7 + k) ^ n =
      dyadic (3 + k) ^ n := by
    rw [pow_mul, ← mul_pow]
    congr 1
    unfold dyadic
    have he : 7 + k = 4 + (3 + k) := by omega
    rw [he, pow_add]
    norm_num
    ring
  unfold totalMoment totalHeat moment
  rw [mul_add, ← tsum_mul_left]
  simp_rw [show ∀ k, (2 : ℝ) ^ (4 * n) * (c k * dyadic (7 + k) ^ n) =
    c k * dyadic (3 + k) ^ n by intro k; calc
      _ = c k * ((2 : ℝ) ^ (4 * n) * dyadic (7 + k) ^ n) := by ring
      _ = _ := by rw [hk]]
  calc
    _ = b * ((2 : ℝ) ^ (4 * n) * dyadic 4 ^ n) +
      ∑' k, c k * dyadic (3 + k) ^ n := by ring
    _ = _ := by rw [ht]; ring

/-- Two-moment enclosure, measured width, geometric error and both endpoint
limits, for summable total-energy spectral masses. Finite cutoffs converge to the
same raw heat, so the certificate is not a finite-dimensional substitute. -/
theorem total_energy_certificate (b : ℝ) (c : ℕ → ℝ) (hb : 0 ≤ b)
    (h0 : ∀ k, 0 ≤ c k) (hc : Summable c) :
    (∀ n, totalMoment b c n = b + moment c (fun k => dyadic (3 + k)) n) ∧
    (∀ n, max 0 ((8 * totalMoment b c (n + 1) - totalMoment b c n) / 7) ≤ b ∧
      b ≤ totalMoment b c (n + 1) ∧
      totalMoment b c (n + 1) -
        max 0 ((8 * totalMoment b c (n + 1) - totalMoment b c n) / 7) ≤
          (totalMoment b c n - totalMoment b c (n + 1)) / 7 ∧
      totalMoment b c (n + 1) - b ≤ (1 / 8 : ℝ) ^ (n + 1) * ∑' k, c k) ∧
    Tendsto (totalMoment b c) atTop (𝓝 b) ∧
    Tendsto (fun n => max 0 ((8 * totalMoment b c (n + 1) - totalMoment b c n) / 7))
      atTop (𝓝 b) ∧
    (∀ n, Tendsto (fun N => b * dyadic 4 ^ n +
      cutoff c (fun k => dyadic (7 + k)) n N) atTop (𝓝 (totalHeat b c n))) := by
  have hq : ∀ k, 0 ≤ dyadic (3 + k) ∧ dyadic (3 + k) ≤ (1 / 8 : ℝ) := by
    intro k
    have h := dyadic_bounds 3 k
    norm_num [dyadic] at h ⊢
    exact h
  have H := interval_certificate hc h0 hb (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) hq
  have hid (x y : ℝ) : (y - (1 / 8 : ℝ) * x) / (1 - 1 / 8) = (8 * y - x) / 7 := by ring
  have hw (x : ℝ) : (1 / 8 : ℝ) / (1 - 1 / 8) * x = x / 7 := by ring
  simp_rw [hid] at H
  simp_rw [hw] at H
  refine ⟨total_scaling b c, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa only [total_scaling] using H.1 n
  · change Tendsto (fun n => totalMoment b c n) atTop (𝓝 b)
    simpa only [total_scaling] using H.2.1
  · simpa only [total_scaling] using H.2.2
  · intro n
    apply tendsto_const_nhds.add (cutoff_tendsto hc h0 ?_ n)
    intro k
    exact ⟨(dyadic_bounds 7 k).1, (dyadic_bounds 7 k).2.trans (by norm_num [dyadic])⟩

/-- Sector-restricted moments of `S = 4 Pi 2^(-H_p)`: the mass at energy 2
has multiplier one, energy 3 has multiplier one half, and energy `4+k`
has multiplier `2^(-(2+k))`. -/
def physicalMoment (d b : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  d + b * dyadic 1 ^ n + moment c (fun k => dyadic (2 + k)) n

/-- Unnormalized physical heat: the energy labels are exactly 2, 3 and `4+k`. -/
def physicalHeat (d b : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  d * dyadic 2 ^ n + b * dyadic 3 ^ n + moment c (fun k => dyadic (4 + k)) n

private lemma physical_scaling (d b : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    physicalMoment d b c n = (4 : ℝ) ^ n * physicalHeat d b c n := by
  have h2 : (4 : ℝ) ^ n * dyadic 2 ^ n = 1 := by
    rw [← mul_pow]; norm_num [dyadic]
  have h3 : (4 : ℝ) ^ n * dyadic 3 ^ n = dyadic 1 ^ n := by
    rw [← mul_pow]; norm_num [dyadic]
  have hk (k : ℕ) : (4 : ℝ) ^ n * dyadic (4 + k) ^ n = dyadic (2 + k) ^ n := by
    rw [← mul_pow]
    congr 1
    unfold dyadic
    have he : 4 + k = 2 + (2 + k) := by omega
    rw [he, pow_add]
    norm_num
    ring
  unfold physicalMoment physicalHeat moment
  rw [mul_add, mul_add, ← tsum_mul_left]
  simp_rw [show ∀ k, (4 : ℝ) ^ n * (c k * dyadic (4 + k) ^ n) =
    c k * dyadic (2 + k) ^ n by intro k; calc
      _ = c k * ((4 : ℝ) ^ n * dyadic (4 + k) ^ n) := by ring
      _ = _ := by rw [hk]]
  calc
    _ = d * ((4 : ℝ) ^ n * dyadic 2 ^ n) + b * ((4 : ℝ) ^ n * dyadic 3 ^ n) +
      ∑' k, c k * dyadic (2 + k) ^ n := by rw [h2, h3]; ring
    _ = _ := by ring

/-- Adjacent bounded moments with their exact normalization. -/
def shellMoment (d b : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n + 1) * (physicalMoment d b c n - physicalMoment d b c (n + 1))

/-- Positive weights left after killing energy 2 and fixing energy 3. -/
def shellMass (c : ℕ → ℝ) (k : ℕ) : ℝ := 2 * (1 - dyadic (2 + k)) * c k

private lemma shell_mass_bounds {c : ℕ → ℝ} (h0 : ∀ k, 0 ≤ c k) (k : ℕ) :
    0 ≤ shellMass c k ∧ shellMass c k ≤ 2 * c k := by
  have h := dyadic_bounds 2 k
  have h1 : dyadic (2 + k) ≤ 1 := h.2.trans (by norm_num [dyadic])
  unfold shellMass
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1)) (h0 k)
  · nlinarith [mul_nonneg h.1 (h0 k)]

private lemma shell_mass_summable {c : ℕ → ℝ} (hc : Summable c)
    (h0 : ∀ k, 0 ≤ c k) : Summable (shellMass c) :=
  Summable.of_nonneg_of_le (fun k => (shell_mass_bounds h0 k).1)
    (fun k => (shell_mass_bounds h0 k).2) (hc.mul_left 2)

private lemma shell_scaling (d b : ℝ) {c : ℕ → ℝ} (hc : Summable c)
    (h0 : ∀ k, 0 ≤ c k) (n : ℕ) :
    shellMoment d b c n = b + moment (shellMass c) (fun k => dyadic (1 + k)) n := by
  have hq : ∀ k, 0 ≤ dyadic (2 + k) ∧ dyadic (2 + k) ≤ 1 := fun k =>
    ⟨(dyadic_bounds 2 k).1, (dyadic_bounds 2 k).2.trans (by norm_num [dyadic])⟩
  have ht : (2 : ℝ) ^ (n + 1) * (dyadic 1 ^ n - dyadic 1 ^ (n + 1)) = 1 := by
    simp only [dyadic, pow_succ]
    have he : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith [he]
  have hk (k : ℕ) : (2 : ℝ) ^ (n + 1) *
      (c k * dyadic (2 + k) ^ n - c k * dyadic (2 + k) ^ (n + 1)) =
      shellMass c k * dyadic (1 + k) ^ n := by
    have he : (2 : ℝ) ^ n * dyadic (2 + k) ^ n = dyadic (1 + k) ^ n := by
      rw [← mul_pow]
      congr 1
      unfold dyadic
      have hidx : 2 + k = 1 + (1 + k) := by omega
      rw [hidx, pow_add]
      norm_num
      ring
    calc
      _ = 2 * (1 - dyadic (2 + k)) * c k *
          ((2 : ℝ) ^ n * dyadic (2 + k) ^ n) := by rw [pow_succ, pow_succ]; ring
      _ = _ := by rw [he]; rfl
  unfold shellMoment physicalMoment
  have hd : (d + b * dyadic 1 ^ n + moment c (fun k => dyadic (2 + k)) n) -
      (d + b * dyadic 1 ^ (n + 1) + moment c (fun k => dyadic (2 + k)) (n + 1)) =
      b * (dyadic 1 ^ n - dyadic 1 ^ (n + 1)) +
        (moment c (fun k => dyadic (2 + k)) n -
          moment c (fun k => dyadic (2 + k)) (n + 1)) := by ring
  rw [hd, mul_add]
  have hfirst : (2 : ℝ) ^ (n + 1) * (b * (dyadic 1 ^ n - dyadic 1 ^ (n + 1))) = b := by
    calc
      _ = b * ((2 : ℝ) ^ (n + 1) * (dyadic 1 ^ n - dyadic 1 ^ (n + 1))) := by ring
      _ = b := by rw [ht]; ring
  rw [hfirst]
  congr 1
  unfold moment
  rw [← (moment_summable hc h0 hq n).tsum_sub (moment_summable hc h0 hq (n + 1)),
    ← tsum_mul_left]
  exact tsum_congr hk

/-- Exact adjacent-moment cancellation, two-sided full-shell enclosure, measured
width, geometric error and convergence for infinite summable physical energy masses.
The energy-2 mass is arbitrary: it cancels without any estimate or sign assumption. -/
theorem physical_shell_certificate (d b : ℝ) (c : ℕ → ℝ) (hb : 0 ≤ b)
    (h0 : ∀ k, 0 ≤ c k) (hc : Summable c) :
    (∀ n, shellMoment d b c n = b + moment (shellMass c) (fun k => dyadic (1 + k)) n) ∧
    (∀ n, physicalMoment d b c n = (4 : ℝ) ^ n * physicalHeat d b c n) ∧
    (2 * shellMoment d b c 2 - shellMoment d b c 1 =
      16 * (-physicalHeat d b c 1 + 20 * physicalHeat d b c 2 - 64 * physicalHeat d b c 3)) ∧
    (∀ n, max 0 (2 * shellMoment d b c (n + 1) - shellMoment d b c n) ≤ b ∧
      b ≤ shellMoment d b c (n + 1) ∧
      shellMoment d b c (n + 1) -
        max 0 (2 * shellMoment d b c (n + 1) - shellMoment d b c n) ≤
          shellMoment d b c n - shellMoment d b c (n + 1) ∧
      shellMoment d b c (n + 1) - b ≤
        2 * (1 / 2 : ℝ) ^ (n + 1) * ∑' k, c k) ∧
    Tendsto (shellMoment d b c) atTop (𝓝 b) ∧
    Tendsto (fun n => max 0 (2 * shellMoment d b c (n + 1) - shellMoment d b c n))
      atTop (𝓝 b) ∧
    (∀ n, Tendsto (fun N => d + b * dyadic 1 ^ n +
      cutoff c (fun k => dyadic (2 + k)) n N) atTop (𝓝 (physicalMoment d b c n))) := by
  have hq : ∀ k, 0 ≤ dyadic (1 + k) ∧ dyadic (1 + k) ≤ (1 / 2 : ℝ) := by
    intro k
    have h := dyadic_bounds 1 k
    norm_num [dyadic] at h ⊢
    exact h
  have hs := shell_mass_summable hc h0
  have H := interval_certificate hs (fun k => (shell_mass_bounds h0 k).1) hb
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hq
  have hid (x y : ℝ) : (y - (1 / 2 : ℝ) * x) / (1 - 1 / 2) = 2 * y - x := by ring
  have hw (x : ℝ) : (1 / 2 : ℝ) / (1 - 1 / 2) * x = x := by ring
  simp_rw [hid, hw] at H
  have hm : (∑' k, shellMass c k) ≤ 2 * ∑' k, c k := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun k => (shell_mass_bounds h0 k).2) hs (hc.mul_left 2)
  refine ⟨shell_scaling d b hc h0, physical_scaling d b c, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [shellMoment]
    rw [physical_scaling d b c 1, physical_scaling d b c 2,
      physical_scaling d b c 3]
    norm_num
    ring
  · intro n
    simp_rw [shell_scaling d b hc h0]
    refine ⟨(H.1 n).1, (H.1 n).2.1, (H.1 n).2.2.1, ?_⟩
    calc
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ∑' k, shellMass c k := (H.1 n).2.2.2
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * (2 * ∑' k, c k) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  · change Tendsto (fun n => shellMoment d b c n) atTop (𝓝 b)
    simpa only [shell_scaling d b hc h0] using H.2.1
  · simpa only [shell_scaling d b hc h0] using H.2.2
  · intro n
    apply tendsto_const_nhds.add (cutoff_tendsto hc h0 ?_ n)
    intro k
    exact ⟨(dyadic_bounds 2 k).1, (dyadic_bounds 2 k).2.trans (by norm_num [dyadic])⟩

end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat
