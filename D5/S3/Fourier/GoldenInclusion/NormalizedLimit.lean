/- GID: D5/S3/Fourier/GoldenInclusion/NormalizedLimit
   generality: I
   mirror-B: D5/B/S3/Fourier/GoldenInclusion/NormalizedLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two Fibonacci-scale limits rule out convergence of the normalized cosine inclusion length. -/

import D5.S3.Fourier.GoldenInclusion.CosineLocalModel
import D5.S3.Fourier.GoldenInclusion.GoldenOrbitGap
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Nonconvergence of the normalized golden cosine inclusion length

Przybylski, arXiv:2611.00973v3, §8.8 Question 3, asks about the right-hand limit
of `ε L(ε)` for the scale-one cosine sum. `inclusionLength` uses the infimum of
lengths for which every closed real interval meets the sublevel set of the
supremum translation error over all real evaluation times.

At `ε = κ * c * φ ^ (-j) / 2`, the transverse window has full width
`c * φ ^ (-j)` up to a quadratic error. For `1 < c < φ`, the inner and outer
widths eventually give the same Fibonacci gap. The change from integer
returns to real shifts changes the inclusion length by at most `2 * A * ε`.
`inclusionLength_fibonacci_asymptotics` combines these estimates with Binet's
formula to give the limit `κ * c * φ ^ 2 / (2 * √5)`.
-/

namespace D5.S3.Fourier.GoldenInclusion

open Filter Set
open scoped Topology

local notation "φ" => Real.goldenRatio

noncomputable section

/-- Positive lengths for which every closed real interval meets the set. -/
private def coveringLengths (S : Set ℝ) : Set ℝ :=
  {L | 0 < L ∧ ∀ a : ℝ, ∃ x ∈ S, x ∈ Icc a (a + L)}

/-- The infimum of all positive covering lengths, used for relatively dense sets. -/
private def setInclusionLength (S : Set ℝ) : ℝ := sInf (coveringLengths S)

private theorem coveringLengths_bddBelow (S : Set ℝ) : BddBelow (coveringLengths S) :=
  ⟨0, fun _ h => h.1.le⟩

private theorem coveringLength_of_near {S T : Set ℝ} {δ L : ℝ} (hδ : 0 ≤ δ)
    (hnear : ∀ x ∈ S, ∃ y ∈ T, |y - x| ≤ δ) (hL : L ∈ coveringLengths S) :
    L + 2 * δ ∈ coveringLengths T := by
  refine ⟨by linarith [hL.1], fun a => ?_⟩
  obtain ⟨x, hx, hxI⟩ := hL.2 (a + δ)
  obtain ⟨y, hy, hyx⟩ := hnear x hx
  have ht := abs_le.mp hyx
  exact ⟨y, hy, ⟨by linarith [hxI.1], by linarith [hxI.2]⟩⟩

/-- A witness within distance `δ` of each source point increases the inclusion
length by at most `2 * δ`. Applying the estimate in both directions gives
stability under mutual proximity. -/
private theorem setInclusionLength_le_of_near {S T : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : (coveringLengths S).Nonempty)
    (hnear : ∀ x ∈ S, ∃ y ∈ T, |y - x| ≤ δ) :
    setInclusionLength T ≤ setInclusionLength S + 2 * δ := by
  apply sub_le_iff_le_add.mp
  apply le_csInf hS
  intro L hL
  exact sub_le_iff_le_add.mpr
    (csInf_le (coveringLengths_bddBelow T) (coveringLength_of_near hδ hnear hL))

private theorem int_image_inclusionLength {R : Set ℤ} {d : ℕ} (hd : 0 < d)
    (hcover : ∀ n : ℤ, ∃ k ∈ R, n ≤ k ∧ k < n + (d : ℤ))
    (hgap : ∃ n : ℤ, ∀ k : ℤ, n < k → k < n + (d : ℤ) → k ∉ R) :
    (d : ℝ) ∈ coveringLengths ((fun n : ℤ => (n : ℝ)) '' R) ∧
    setInclusionLength ((fun n : ℤ => (n : ℝ)) '' R) = (d : ℝ) := by
  let S := (fun n : ℤ => (n : ℝ)) '' R
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmem : (d : ℝ) ∈ coveringLengths S := by
    refine ⟨hdR, fun a => ?_⟩
    obtain ⟨k, hk, hlo, hhi⟩ := hcover ⌈a⌉
    have hle : k ≤ ⌈a⌉ + (d : ℤ) - 1 := by omega
    have hklo : (⌈a⌉ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlo
    have hkhi : (k : ℝ) ≤ (⌈a⌉ : ℝ) + d - 1 := by exact_mod_cast hle
    exact ⟨k, ⟨k, hk, rfl⟩, ⟨(Int.le_ceil a).trans hklo,
      by linarith [Int.ceil_lt_add_one a]⟩⟩
  refine ⟨hmem, le_antisymm (csInf_le (coveringLengths_bddBelow S) hmem) ?_⟩
  change (d : ℝ) ≤ sInf (coveringLengths S)
  apply le_csInf (⟨(d : ℝ), hmem⟩ : (coveringLengths S).Nonempty)
  intro L hL
  by_contra! hshort
  obtain ⟨n, hn⟩ := hgap
  obtain ⟨x, ⟨k, hk, rfl⟩, hx⟩ := hL.2 ((n : ℝ) + ((d : ℝ) - L) / 2)
  have hn₁ : (n : ℝ) < (k : ℝ) := by linarith [hx.1]
  have hn₂ : (k : ℝ) < (n : ℝ) + d := by linarith [hx.2]
  exact hn k (by exact_mod_cast hn₁) (by exact_mod_cast hn₂) hk

private theorem mem_centered_returns (n : ℤ) (r : ℝ) :
    n ∈ goldenReturns (-r) (2 * r) ↔ |φ * (n : ℝ) - ↑(round (φ * (n : ℝ)))| ≤ r := by
  change (∃ m : ℤ, (n : ℝ) * φ - (m : ℝ) - -r ∈ Icc 0 (2 * r)) ↔ _
  constructor
  · rintro ⟨m, hm⟩
    apply (round_le (φ * (n : ℝ)) m).trans
    rw [abs_le, mul_comm φ]
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · intro h
    refine ⟨round (φ * (n : ℝ)), ?_⟩
    rw [mul_comm (n : ℝ)]
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩

private theorem centered_returns_inclusionLength (j : ℕ) (r : ℝ)
    (hlo : φ ^ (-(j : ℤ)) < 2 * r) (hhi : 2 * r < φ ^ (1 - (j : ℤ))) :
    let T := (fun n : ℤ => (n : ℝ)) '' goldenReturns (-r) (2 * r)
    (Nat.fib (j + 2) : ℝ) ∈ coveringLengths T ∧
      setInclusionLength T = (Nat.fib (j + 2) : ℝ) := by
  obtain ⟨hcover, n, _, _, hgap⟩ := golden_window_gap j (-r) (2 * r) hlo hhi
  exact int_image_inclusionLength (Nat.fib_pos.mpr (by omega)) hcover ⟨n, hgap⟩

private theorem inclusionLength_of_return_windows
    {ε δ rInner rOuter : ℝ} {j : ℕ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hinner : ∀ n : ℤ, |φ * (n : ℝ) - ↑(round (φ * (n : ℝ)))| ≤ rInner →
      ∃ τ ∈ almostPeriods ε, |τ - (n : ℝ)| ≤ δ)
    (houter : ∀ τ ∈ almostPeriods ε, |τ - ↑(round τ)| ≤ δ ∧
      |φ * (round τ : ℝ) - ↑(round (φ * (round τ : ℝ)))| ≤ rOuter)
    (hInnerLo : φ ^ (-(j : ℤ)) < 2 * rInner)
    (hInnerHi : 2 * rInner < φ ^ (1 - (j : ℤ)))
    (hOuterLo : φ ^ (-(j : ℤ)) < 2 * rOuter)
    (hOuterHi : 2 * rOuter < φ ^ (1 - (j : ℤ))) :
    |inclusionLength ε - (Nat.fib (j + 2) : ℝ)| ≤ 2 * δ := by
  obtain ⟨hInnerCover, hInnerLength⟩ := centered_returns_inclusionLength j rInner hInnerLo hInnerHi
  obtain ⟨_, hOuterLength⟩ := centered_returns_inclusionLength j rOuter hOuterLo hOuterHi
  have hupper := setInclusionLength_le_of_near (S := _ '' goldenReturns (-rInner) (2 * rInner))
    (T := almostPeriods ε) hδ ⟨_, hInnerCover⟩ (by
      rintro _ ⟨n, hn, rfl⟩
      exact hinner n ((mem_centered_returns n rInner).1 hn))
  have hlower := setInclusionLength_le_of_near
    (S := almostPeriods ε) (T := (fun n : ℤ => (n : ℝ)) '' goldenReturns (-rOuter) (2 * rOuter))
    hδ (show (coveringLengths (almostPeriods ε)).Nonempty from inclusionLengths_nonempty hε)
    (fun τ hτ => by
      obtain ⟨hdist, hret⟩ := houter τ hτ
      exact ⟨round τ, ⟨round τ, (mem_centered_returns (round τ) rOuter).2 hret, rfl⟩,
        by simpa only [abs_sub_comm] using hdist⟩)
  rw [hInnerLength] at hupper
  rw [hOuterLength] at hlower
  change inclusionLength ε ≤ _ at hupper
  change _ ≤ inclusionLength ε + _ at hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A geometric sequence of tolerances inside a Fibonacci window. -/
def fibonacciTolerance (κ c : ℝ) (j : ℕ) : ℝ := (κ * c / 2) * (φ⁻¹) ^ j

private theorem inverse_powers_zero : Tendsto (fun j : ℕ => (φ⁻¹) ^ j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le)
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)

private theorem fibonacciTolerance_pos {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (j : ℕ) :
    0 < fibonacciTolerance κ c j := by
  unfold fibonacciTolerance
  positivity [Real.goldenRatio_pos]

private theorem fibonacciTolerance_zero (κ c : ℝ) :
    Tendsto (fibonacciTolerance κ c) atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => κ * c / 2 * (φ⁻¹) ^ j) atTop (𝓝 0)
  simpa only [mul_zero] using inverse_powers_zero.const_mul (κ * c / 2)

private theorem fibonacciTolerance_tendsto {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    Tendsto (fibonacciTolerance κ c) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨fibonacciTolerance_zero κ c, Eventually.of_forall (fibonacciTolerance_pos hκ hc)⟩

private theorem eventually_inclusionLength_error
    {κ A B ε₀ : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hB : 0 < B) (hε₀ : 0 < ε₀)
    (hsandwich : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ n : ℤ, |φ * (n : ℝ) - ↑(round (φ * (n : ℝ)))| ≤ ε / κ - B * ε ^ 2 →
        ∃ τ ∈ almostPeriods ε, |τ - (n : ℝ)| ≤ A * ε) ∧
      (∀ τ ∈ almostPeriods ε, |τ - ↑(round τ)| ≤ A * ε ∧
        |φ * (round τ : ℝ) - ↑(round (φ * (round τ : ℝ)))| ≤ ε / κ + B * ε ^ 2))
    {c : ℝ} (hc : 1 < c) (hcφ : c < φ) :
    ∀ᶠ j : ℕ in atTop,
      |inclusionLength (fibonacciTolerance κ c j) - (Nat.fib (j + 2) : ℝ)| ≤
        2 * A * fibonacciTolerance κ c j := by
  set K := κ * c / 2 with hK
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hcorr : Tendsto (fun j : ℕ => 2 * B * K ^ 2 * (φ⁻¹) ^ j) atTop (𝓝 0) := by
    simpa using inverse_powers_zero.const_mul (2 * B * K ^ 2)
  filter_upwards [(fibonacciTolerance_zero κ c).eventually_lt_const hε₀,
    hcorr.eventually_lt_const (sub_pos.mpr hc), hcorr.eventually_lt_const (sub_pos.mpr hcφ)]
    with j hj hjlo hjhi
  let ε := fibonacciTolerance κ c j
  let q := (φ⁻¹) ^ j
  have hq : 0 < q := pow_pos (inv_pos.mpr Real.goldenRatio_pos) _
  have hε : 0 < ε := fibonacciTolerance_pos hκ hc₀ j
  obtain ⟨hinner, houter⟩ := hsandwich ε hε hj
  have heq : 2 * (ε / κ) = c * q := by
    dsimp only [ε, fibonacciTolerance, q]
    field_simp [hκ.ne']
  have hcorr_eq : 2 * B * ε ^ 2 = (2 * B * K ^ 2 * q) * q := by
    dsimp [ε, fibonacciTolerance, hK, q]
    ring
  have hlo : q < 2 * (ε / κ - B * ε ^ 2) := by
    have h := mul_lt_mul_of_pos_right hjlo hq
    linarith only [h, heq, hcorr_eq, show (c - 1) * q = c * q - q by ring]
  have hhi : 2 * (ε / κ + B * ε ^ 2) < φ * q := by
    have h := mul_lt_mul_of_pos_right hjhi hq
    linarith only [h, heq, hcorr_eq, show (φ - c) * q = φ * q - c * q by ring]
  have hwlo : φ ^ (-(j : ℤ)) = q := by rw [zpow_neg, zpow_natCast, ← inv_pow]
  have hwhi : φ ^ (1 - (j : ℤ)) = φ * q := by
    rw [zpow_sub₀ Real.goldenRatio_ne_zero, zpow_one, div_eq_mul_inv, zpow_natCast, ← inv_pow]
  have hle : ε / κ - B * ε ^ 2 ≤ ε / κ + B * ε ^ 2 := by linarith [mul_nonneg hB.le (sq_nonneg ε)]
  have hwle := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 by norm_num)
  change |inclusionLength ε - (Nat.fib (j + 2) : ℝ)| ≤ 2 * A * ε
  rw [mul_assoc (2 : ℝ) A ε]
  apply inclusionLength_of_return_windows (j := j) hε (mul_nonneg hA.le hε.le) hinner houter
  · rw [hwlo]
    exact hlo
  · rw [hwhi]
    exact hwle.trans_lt hhi
  · rw [hwlo]
    exact hlo.trans_le hwle
  · rw [hwhi]
    exact hhi

private theorem scaled_fib_tendsto :
    Tendsto (fun j : ℕ => (φ⁻¹) ^ j * (Nat.fib (j + 2) : ℝ)) atTop (𝓝 (φ ^ 2 / √5)) := by
  have hψ : |Real.goldenConj| < 1 := abs_lt.mpr
    ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
  have hz := (tendsto_pow_atTop_nhds_zero_iff.mpr hψ).mul inverse_powers_zero
  have hlim := ((hz.const_mul (Real.goldenConj ^ 2)).const_sub (φ ^ 2)).div_const (√5)
  apply (show Tendsto (fun j : ℕ =>
    (φ ^ 2 - Real.goldenConj ^ 2 * (Real.goldenConj ^ j * (φ⁻¹) ^ j)) / √5)
    atTop (𝓝 (φ ^ 2 / √5)) by simpa using hlim).congr
  intro j
  have hcancel : (φ⁻¹) ^ j * φ ^ j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow]
  rw [Real.coe_fib_eq, pow_add φ, pow_add Real.goldenConj, ← mul_div_assoc, mul_sub,
    ← mul_assoc ((φ⁻¹) ^ j) (φ ^ j), hcancel, one_mul]
  ring

private theorem scaled_inclusionLength_tendsto {κ c A : ℝ}
    (hκ : 0 < κ) (hc : 0 < c)
    (hgap : ∀ᶠ j : ℕ in atTop,
      |inclusionLength (fibonacciTolerance κ c j) - (Nat.fib (j + 2) : ℝ)| ≤
        2 * A * fibonacciTolerance κ c j) :
    Tendsto (fun j : ℕ => fibonacciTolerance κ c j * inclusionLength (fibonacciTolerance κ c j))
      atTop (𝓝 (κ * c * φ ^ 2 / (2 * √5))) := by
  have hbase : Tendsto (fun j : ℕ => fibonacciTolerance κ c j * (Nat.fib (j + 2) : ℝ))
      atTop (𝓝 (κ * c * φ ^ 2 / (2 * √5))) := by
    convert scaled_fib_tendsto.const_mul (κ * c / 2) using 1
    · ext j
      unfold fibonacciTolerance
      ring
    · congr 1
      ring
  have hsmall : Tendsto (fun j : ℕ => 2 * A * fibonacciTolerance κ c j ^ 2) atTop (𝓝 0) := by
    simpa using ((fibonacciTolerance_zero κ c).pow 2).const_mul (2 * A)
  have hlo :
      (fun j : ℕ => fibonacciTolerance κ c j * (Nat.fib (j + 2) : ℝ) -
          2 * A * fibonacciTolerance κ c j ^ 2) ≤ᶠ[atTop]
        (fun j : ℕ => fibonacciTolerance κ c j * inclusionLength (fibonacciTolerance κ c j)) := by
    filter_upwards [hgap] with j hj
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hj).1 (fibonacciTolerance_pos hκ hc j).le
    linarith only [h, show fibonacciTolerance κ c j * -(2 * A * fibonacciTolerance κ c j) =
      -(2 * A * fibonacciTolerance κ c j ^ 2) by ring,
      show fibonacciTolerance κ c j * (inclusionLength (fibonacciTolerance κ c j) - (Nat.fib (j + 2) : ℝ)) =
        fibonacciTolerance κ c j * inclusionLength (fibonacciTolerance κ c j) -
        fibonacciTolerance κ c j * (Nat.fib (j + 2) : ℝ) by ring]
  have hhi :
      (fun j : ℕ => fibonacciTolerance κ c j * inclusionLength (fibonacciTolerance κ c j)) ≤ᶠ[atTop]
        (fun j : ℕ => fibonacciTolerance κ c j * (Nat.fib (j + 2) : ℝ) +
          2 * A * fibonacciTolerance κ c j ^ 2) := by
    filter_upwards [hgap] with j hj
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hj).2 (fibonacciTolerance_pos hκ hc j).le
    rw [mul_sub, show fibonacciTolerance κ c j * (2 * A * fibonacciTolerance κ c j) =
      2 * A * fibonacciTolerance κ c j ^ 2 by ring] at h
    linarith only [h]
  have hlow := hbase.sub hsmall
  have hhigh := hbase.add hsmall
  rw [sub_zero] at hlow
  rw [add_zero] at hhigh
  exact hlow.squeeze' hhigh hlo hhi

end

noncomputable section

private theorem inclusionLength_fibonacci_asymptotics :
    ∃ s₀ κ A : ℝ, κ = cosineDirectionalNorm (s₀, φ * s₀ + 1) ∧
      0 < κ ∧ (∀ s : ℝ, κ ≤ cosineDirectionalNorm (s, φ * s + 1)) ∧ 0 < A ∧
      ∀ c : ℝ, 1 < c → c < φ →
        Tendsto (fibonacciTolerance κ c) atTop (𝓝[>] 0) ∧
        (∀ᶠ j : ℕ in atTop,
          |inclusionLength (fibonacciTolerance κ c j) - (Nat.fib (j + 2) : ℝ)| ≤
            2 * A * fibonacciTolerance κ c j) ∧
        Tendsto (fun j => fibonacciTolerance κ c j * inclusionLength (fibonacciTolerance κ c j))
          atTop (𝓝 (κ * c * φ ^ 2 / (2 * √5))) := by
  obtain ⟨s₀, κ, A, B, ε₀, hκeq, hκ, hmin, hA, hB, hε₀, hwindow⟩ :=
    cosine_transverse_window_sandwich
  refine ⟨s₀, κ, A, hκeq, hκ, hmin, hA, fun c hc hcφ => ?_⟩
  have herror := eventually_inclusionLength_error hκ hA hB hε₀ (by
    intro ε hε hsmall
    obtain ⟨hin, hout⟩ := hwindow ε hε hsmall
    exact ⟨fun n hn => let ⟨hτ, hd, _⟩ := hin n hn; ⟨_, hτ, hd⟩, hout⟩) hc hcφ
  exact ⟨fibonacciTolerance_tendsto hκ (zero_lt_one.trans hc), herror,
    scaled_inclusionLength_tendsto hκ (zero_lt_one.trans hc) herror⟩

end

/-- The scales `5/4` and `3/2` give strictly ordered normalized limits for
the same positive transverse minimum of the scale-one cosine sum. -/
theorem cosine_normalized_distinct_subsequence_limits :
    ∃ s₀ κ : ℝ, κ = cosineDirectionalNorm (s₀, φ * s₀ + 1) ∧ 0 < κ ∧
      (∀ s : ℝ, κ ≤ cosineDirectionalNorm (s, φ * s + 1)) ∧
      Tendsto (fibonacciTolerance κ (5 / 4)) atTop (𝓝[>] 0) ∧
      Tendsto (fibonacciTolerance κ (3 / 2)) atTop (𝓝[>] 0) ∧
      Tendsto (fun j => fibonacciTolerance κ (5 / 4) j *
        inclusionLength (fibonacciTolerance κ (5 / 4) j)) atTop
        (𝓝 (κ * (5 / 4) * φ ^ 2 / (2 * √5))) ∧
      Tendsto (fun j => fibonacciTolerance κ (3 / 2) j *
        inclusionLength (fibonacciTolerance κ (3 / 2) j)) atTop
        (𝓝 (κ * (3 / 2) * φ ^ 2 / (2 * √5))) ∧
      κ * (5 / 4) * φ ^ 2 / (2 * √5) < κ * (3 / 2) * φ ^ 2 / (2 * √5) := by
  obtain ⟨s₀, κ, _, hκeq, hκ, hmin, _, hasymptotic⟩ := inclusionLength_fibonacci_asymptotics
  have hφ : (3 / 2 : ℝ) < φ := by
    have hs : (2 : ℝ) < √5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    unfold Real.goldenRatio
    linarith
  have hscales : (5 / 4 : ℝ) < 3 / 2 := by norm_num
  obtain ⟨hseq₁, _, hlim₁⟩ := hasymptotic (5 / 4) (by norm_num) (hscales.trans hφ)
  obtain ⟨hseq₂, _, hlim₂⟩ := hasymptotic (3 / 2) (by norm_num) hφ
  refine ⟨s₀, κ, hκeq, hκ, hmin, hseq₁, hseq₂, hlim₁, hlim₂, ?_⟩
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hscales hκ)
      (pow_pos Real.goldenRatio_pos 2)) (by positivity)

/-- Question 3 has a negative answer for the scale-one cosine sum. -/
theorem cosine_normalized_no_limit :
    ¬ ∃ l : ℝ, Tendsto (fun ε => ε * inclusionLength ε) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨_, _, _, _, _, hseq₁, hseq₂, hlim₁, hlim₂, hlt⟩ :=
    cosine_normalized_distinct_subsequence_limits
  rintro ⟨l, hl⟩
  exact hlt.ne ((tendsto_nhds_unique hlim₁ (hl.comp hseq₁)).trans
    (tendsto_nhds_unique (hl.comp hseq₂) hlim₂))

end D5.S3.Fourier.GoldenInclusion
