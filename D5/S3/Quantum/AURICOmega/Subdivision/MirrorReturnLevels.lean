/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorReturnLevels
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorReturnLevels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With the thresholds e_k of the corner step u -> lam (u - 2) (e_0 = 0, e_{k+1} = e_k / lam + 2) and the centres c_k (c_0 = 1, c_{k+1} = c_k / y + 2), where y = sigma(lam) for an embedding sigma of Q(lam) into C, for lam > 0 and y != 0 the first-return condition at a pair (t, z) holds if and only if z lies outside the closed unit disc about 1 when t <= 2 and outside the closed disc of radius |y|^-(k+1) about c_{k+1} when e_{k+1} < t <= e_{k+2}; so, given a set U in the closed right half-plane that contains 1 and 2 and is mapped into itself by s -> s / y + 2 and by s -> 2 / (s + 1), the rational starts that reach 1 or 2 are exactly those of the trivial list when, level by level, the points y x and, after one central step, s / y - 1 for rational x and s keep away from these discs, and this holds whenever lam, Re y and |Im y| satisfy four explicit inequalities. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The first-return criterion `mirrorStep_hits_iff_of_firstReturn` of `MirrorFirstReturn` asks, for
every positive rational `x`, that some step of the paired orbit of `(lam * x, y * x)` satisfy
`FirstReturnOutside`, a condition quantified over the number of corner steps `u ↦ lam (u - 2)`
taken before the real coordinate first returns to a value at most `2`. This module rewrites that
condition so that it can be checked from `lam` and `y`.

For `lam > 0` the number of corner steps is read off from the thresholds
`returnLevel lam k`: the real coordinate `t` returns after exactly `k + 1` corner steps when
`returnLevel lam (k + 1) < t ≤ returnLevel lam (k + 2)`. For `y ≠ 0` the second coordinate moved
by `k + 1` steps `s ↦ y (s - 2)` lies outside the closed unit disc about `1` exactly when the
unmoved one lies outside the closed disc of radius `‖y⁻¹‖ ^ (k + 1)` about `levelCentre y (k + 1)`,
the centre of the one-disc family of `MirrorConjugateDisc`. This is
`firstReturnOutside_iff_levels`.

`mirrorStep_hits_iff_of_returnLevels` uses it with at most one central step: the hypotheses say
that the points `y * x` and, after one central step `x ↦ s = 2 / x`, the points `s / y - 1` keep
away from the discs of the corresponding levels; the latter are written through `s - 2 y` and
`s - 3 y`. `rayLevel_of_norm` and `centralLevel_of_re`
show that a norm bound, respectively a real-part bound, at one level gives these conditions at all
later levels, and `mirrorStep_hits_iff_of_levelRegion` collects four explicit inequalities in
`lam`, `Re y` and `|Im y|` under which all levels are covered.
-/

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels

open IntermediateField Complex
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn

/-- Return thresholds of the corner step `u ↦ lam (u - 2)`: `returnLevel lam 0 = 0`,
`returnLevel lam (k + 1) = returnLevel lam k / lam + 2`. -/
def returnLevel (lam : ℝ) (k : ℕ) : ℝ := (fun t : ℝ => lam⁻¹ * t + 2)^[k] 0

/-- Centres of the level discs: `levelCentre y 0 = 1`,
`levelCentre y (k + 1) = y⁻¹ * levelCentre y k + 2`. -/
def levelCentre (y : ℂ) (k : ℕ) : ℂ := (fun s : ℂ => y⁻¹ * s + 2)^[k] 1

/-! ### Levels and centres -/

private theorem rl_succ (lam : ℝ) (k : ℕ) :
    returnLevel lam (k + 1) = lam⁻¹ * returnLevel lam k + 2 := by
  unfold returnLevel
  rw [Function.iterate_succ_apply']

private theorem rl_zero (lam : ℝ) : returnLevel lam 0 = 0 := rfl

private theorem rl_one (lam : ℝ) : returnLevel lam 1 = 2 := by
  rw [rl_succ, rl_zero, mul_zero, zero_add]

private theorem rl_two (lam : ℝ) : returnLevel lam 2 = lam⁻¹ * 2 + 2 := by
  rw [rl_succ, rl_one]

private theorem rl_succ_sub (lam : ℝ) (k : ℕ) :
    returnLevel lam (k + 1) - returnLevel lam k = 2 * lam⁻¹ ^ k := by
  induction k with
  | zero => rw [rl_one, rl_zero]; ring
  | succ k ih =>
    rw [rl_succ lam (k + 1), pow_succ]
    linear_combination (-1 : ℝ) * rl_succ lam k + lam⁻¹ * ih

private theorem rl_mono {lam : ℝ} (hlam : 0 < lam) : Monotone (returnLevel lam) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h := rl_succ_sub lam k
  have : 0 ≤ 2 * lam⁻¹ ^ k := by positivity
  linarith

private theorem rl_nonneg {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : 0 ≤ returnLevel lam k := by
  have := rl_mono hlam (Nat.zero_le k)
  rwa [rl_zero] at this

/-- After `j` corner steps the point is at most `returnLevel lam k` exactly when the start is at
most `returnLevel lam (k + j)`. -/
private theorem iter_le_iff {lam : ℝ} (hlam : 0 < lam) (j k : ℕ) (t : ℝ) :
    (fun u : ℝ => lam * (u - 2))^[j] t ≤ returnLevel lam k ↔ t ≤ returnLevel lam (k + j) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← add_assoc, rl_succ]
    have e : lam * (lam⁻¹ * returnLevel lam (k + j) + 2 - 2) = returnLevel lam (k + j) := by
      field_simp
      ring
    constructor
    · intro h
      have : lam * (t - 2) ≤ lam * (lam⁻¹ * returnLevel lam (k + j) + 2 - 2) := by rw [e]; exact h
      have := le_of_mul_le_mul_left this hlam
      linarith
    · intro h
      rw [← e]
      exact mul_le_mul_of_nonneg_left (by linarith) hlam.le

private theorem iter_le_two_iff {lam : ℝ} (hlam : 0 < lam) (j : ℕ) (t : ℝ) :
    (fun u : ℝ => lam * (u - 2))^[j] t ≤ 2 ↔ t ≤ returnLevel lam (j + 1) := by
  have := iter_le_iff hlam j 1 t
  rwa [rl_one, Nat.add_comm] at this

private theorem lc_succ (y : ℂ) (k : ℕ) :
    levelCentre y (k + 1) = y⁻¹ * levelCentre y k + 2 := by
  unfold levelCentre
  rw [Function.iterate_succ_apply']

private theorem lc_zero (y : ℂ) : levelCentre y 0 = 1 := rfl

/-- Moving `z` by `j` steps `s ↦ y (s - 2)` and subtracting `1` gives
`y ^ j * (z - levelCentre y j)`. -/
private theorem iter_G_sub {y : ℂ} (hy : y ≠ 0) (j : ℕ) (z : ℂ) :
    (fun s : ℂ => y * (s - 2))^[j] z - 1 = y ^ j * (z - levelCentre y j) := by
  induction j generalizing z with
  | zero => simp [lc_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, lc_succ, pow_succ]
    field_simp
    ring

private theorem one_lt_norm_iff {y : ℂ} (hy : y ≠ 0) (j : ℕ) (w : ℂ) :
    1 < ‖y ^ j * w‖ ↔ ‖y⁻¹‖ ^ j < ‖w‖ := by
  have hp : 0 < ‖y‖ ^ j := pow_pos (norm_pos_iff.2 hy) j
  rw [norm_mul, norm_pow, norm_inv, inv_pow]
  constructor
  · intro h
    rw [inv_lt_iff_one_lt_mul₀' hp]; exact h
  · intro h
    rw [inv_lt_iff_one_lt_mul₀' hp] at h; exact h

/-- **Level form of the first-return condition.** For `lam > 0` and `y ≠ 0`,
`FirstReturnOutside lam y (t, z)` says that `z` lies outside the closed unit disc about `1` when
`t ≤ 2`, and outside the closed disc of radius `‖y⁻¹‖ ^ (k + 1)` about `levelCentre y (k + 1)`
when `returnLevel lam (k + 1) < t ≤ returnLevel lam (k + 2)`. -/
theorem firstReturnOutside_iff_levels {lam : ℝ} (hlam : 0 < lam) {y : ℂ} (hy : y ≠ 0)
    (p : ℝ × ℂ) :
    FirstReturnOutside lam y p ↔
      (p.1 ≤ 2 → 1 < ‖p.2 - 1‖) ∧
      ∀ k : ℕ, returnLevel lam (k + 1) < p.1 → p.1 ≤ returnLevel lam (k + 2) →
        ‖y⁻¹‖ ^ (k + 1) < ‖p.2 - levelCentre y (k + 1)‖ := by
  constructor
  · intro h
    refine ⟨fun h2 => ?_, fun k h1 h2 => ?_⟩
    · have := h 0 (fun i hi => absurd hi (Nat.not_lt_zero i)) h2
      simpa using this
    · have hpre : ∀ i < k + 1, 2 < (fun u : ℝ => lam * (u - 2))^[i] p.1 := by
        intro i hi
        rw [← not_le, iter_le_two_iff hlam, not_le]
        exact lt_of_le_of_lt (rl_mono hlam (by omega)) h1
      have hj : (fun u : ℝ => lam * (u - 2))^[k + 1] p.1 ≤ 2 := by
        rw [iter_le_two_iff hlam]; exact h2
      have := h (k + 1) hpre hj
      rwa [iter_G_sub hy, one_lt_norm_iff hy] at this
  · rintro ⟨hA, hB⟩ j hpre hj
    cases j with
    | zero => simpa using hA (by simpa using hj)
    | succ k =>
      have h1 := hpre k (Nat.lt_succ_self k)
      rw [← not_le, iter_le_two_iff hlam, not_le] at h1
      rw [iter_le_two_iff hlam] at hj
      rw [iter_G_sub hy, one_lt_norm_iff hy]
      exact hB k h1 hj

private theorem norm_lc_succ_le (y : ℂ) (k : ℕ) :
    ‖levelCentre y (k + 1)‖ ≤ ‖y‖⁻¹ * ‖levelCentre y k‖ + 2 := by
  rw [lc_succ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_inv]; norm_num

/-- **Ray levels from a norm bound.** For `lam ≤ ‖y‖`, a norm bound at level `J` gives the
condition on the ray `x ↦ y x` at every level `k ≥ J`. -/
theorem rayLevel_of_norm {lam : ℝ} (hlam : 0 < lam) {y : ℂ} (hle : lam ≤ ‖y‖) (J : ℕ)
    (hJ : ‖levelCentre y (J + 1)‖ + ‖y⁻¹‖ ^ (J + 1) ≤ ‖y‖ / lam * returnLevel lam (J + 1))
    {k : ℕ} (hk : J ≤ k) {x : ℝ} (hx : returnLevel lam (k + 1) < lam * x) :
    ‖y⁻¹‖ ^ (k + 1) < ‖y * (x : ℂ) - levelCentre y (k + 1)‖ := by
  have hu : 0 < ‖y‖ := lt_of_lt_of_le hlam hle
  have hy : y ≠ 0 := norm_pos_iff.1 hu
  have hν : 1 ≤ ‖y‖ / lam := by rw [le_div_iff₀ hlam]; linarith
  have hρ : ‖y⁻¹‖ ≤ lam⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ hlam hle
  have hρ0 : 0 ≤ ‖y⁻¹‖ := norm_nonneg _
  have key : ∀ k, J ≤ k →
      ‖levelCentre y (k + 1)‖ + ‖y⁻¹‖ ^ (k + 1) ≤ ‖y‖ / lam * returnLevel lam (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hJ
    | succ k _ ih =>
      have hc : ‖levelCentre y (k + 1 + 1)‖ ≤ ‖y⁻¹‖ * ‖levelCentre y (k + 1)‖ + 2 := by
        rw [norm_inv]; exact norm_lc_succ_le y (k + 1)
      have hA : 0 ≤ ‖y‖ / lam * returnLevel lam (k + 1) :=
        mul_nonneg (by positivity) (rl_nonneg hlam _)
      have h1 : ‖y⁻¹‖ * (‖y‖ / lam * returnLevel lam (k + 1)) ≤
          lam⁻¹ * (‖y‖ / lam * returnLevel lam (k + 1)) :=
        mul_le_mul_of_nonneg_right hρ hA
      have h2 : ‖y⁻¹‖ * (‖levelCentre y (k + 1)‖ + ‖y⁻¹‖ ^ (k + 1)) ≤
          ‖y⁻¹‖ * (‖y‖ / lam * returnLevel lam (k + 1)) :=
        mul_le_mul_of_nonneg_left ih hρ0
      rw [rl_succ lam (k + 1), pow_succ]
      have e : ‖y‖ / lam * (lam⁻¹ * returnLevel lam (k + 1) + 2) =
          lam⁻¹ * (‖y‖ / lam * returnLevel lam (k + 1)) + 2 * (‖y‖ / lam) := by ring
      rw [e]
      nlinarith
  have hK := key k hk
  have he := rl_nonneg hlam (k + 1)
  have hx0 : 0 < x := by
    by_contra h
    push Not at h
    nlinarith
  have hyx : ‖y * (x : ℂ)‖ = ‖y‖ * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hgt : ‖y‖ / lam * returnLevel lam (k + 1) < ‖y‖ * x := by
    have : ‖y‖ / lam * returnLevel lam (k + 1) < ‖y‖ / lam * (lam * x) :=
      mul_lt_mul_of_pos_left hx (by positivity)
    have e2 : ‖y‖ / lam * (lam * x) = ‖y‖ * x := by field_simp
    rwa [e2] at this
  have := norm_sub_norm_le (y * (x : ℂ)) (levelCentre y (k + 1))
  rw [hyx] at this
  linarith

private theorem lc_succ_sub (y : ℂ) (k : ℕ) :
    levelCentre y (k + 1) - levelCentre y k = y⁻¹ ^ k * (y⁻¹ + 1) := by
  induction k with
  | zero => rw [lc_succ, lc_zero]; ring
  | succ k ih =>
    rw [lc_succ y (k + 1), pow_succ]
    linear_combination (-1 : ℂ) * lc_succ y k + y⁻¹ * ih

/-- **Real-ray levels from a real-part bound.** For `lam ≤ ‖y‖` and `lam ^ K ≤ ‖y‖ ^ (K + 1)`, a
real-part bound at level `K` gives the condition on the real ray `s ↦ s - 3 y` at every level
`k ≥ K`. -/
theorem centralLevel_of_re {lam : ℝ} (hlam : 0 < lam) {y : ℂ} (hle : lam ≤ ‖y‖) (K : ℕ)
    (hpow : lam ^ K ≤ ‖y‖ ^ (K + 1))
    (hK : (3 * y + levelCentre y K).re + ‖y⁻¹‖ ^ K ≤ 3 * lam + returnLevel lam K)
    {k : ℕ} (hk : K ≤ k) {s : ℝ} (hs : 3 * lam + returnLevel lam k < s) :
    ‖y⁻¹‖ ^ k < ‖(s : ℂ) - 3 * y - levelCentre y k‖ := by
  have hu : 0 < ‖y‖ := lt_of_lt_of_le hlam hle
  have hy : y ≠ 0 := norm_pos_iff.1 hu
  have hρ0 : 0 ≤ ‖y⁻¹‖ := norm_nonneg _
  have hpowk : ∀ k, K ≤ k → lam ^ k ≤ ‖y‖ ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hpow
    | succ k _ ih =>
      rw [pow_succ, pow_succ _ (k + 1)]
      exact mul_le_mul ih hle hlam.le (by positivity)
  have hρk : ∀ k, K ≤ k → ‖y⁻¹‖ ^ (k + 1) ≤ lam⁻¹ ^ k := by
    intro k hk
    rw [norm_inv, inv_pow, inv_pow]
    exact inv_anti₀ (pow_pos hlam k) (hpowk k hk)
  have key : ∀ k, K ≤ k →
      (3 * y + levelCentre y k).re + ‖y⁻¹‖ ^ k ≤ 3 * lam + returnLevel lam k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hK
    | succ k hk ih =>
      have hd := lc_succ_sub y k
      have hre : (levelCentre y (k + 1)).re ≤ (levelCentre y k).re + ‖y⁻¹‖ ^ k * (‖y⁻¹‖ + 1) := by
        have e : levelCentre y (k + 1) = levelCentre y k + y⁻¹ ^ k * (y⁻¹ + 1) := by
          rw [← hd]; ring
        rw [e, Complex.add_re]
        have h1 := Complex.re_le_norm (y⁻¹ ^ k * (y⁻¹ + 1))
        have h2 : ‖y⁻¹ ^ k * (y⁻¹ + 1)‖ ≤ ‖y⁻¹‖ ^ k * (‖y⁻¹‖ + 1) := by
          rw [norm_mul, norm_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (norm_add_le _ _).trans (by simp)
        linarith
      have hsub := rl_succ_sub lam k
      have hr := hρk k hk
      simp only [Complex.add_re] at ih ⊢
      rw [pow_succ] at hr ⊢
      nlinarith
  have hQ := key k hk
  have h1 := Complex.re_le_norm ((s : ℂ) - 3 * y - levelCentre y k)
  have e : ((s : ℂ) - 3 * y - levelCentre y k).re = s - (3 * y + levelCentre y k).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]; ring
  rw [e] at h1
  linarith

/-! ### The criterion on the two rays -/

private theorem inv_affine_lt {lam : ℝ} (hlam : 0 < lam) (E s : ℝ) :
    lam⁻¹ * E + 2 < lam⁻¹ * s - 1 ↔ E + 3 * lam < s := by
  have key : lam⁻¹ * s - 1 - (lam⁻¹ * E + 2) = lam⁻¹ * (s - (E + 3 * lam)) := by
    field_simp; ring
  rw [← sub_pos, key, mul_pos_iff_of_pos_left (inv_pos.2 hlam), sub_pos]

private theorem inv_affine_le {lam : ℝ} (hlam : 0 < lam) (E s : ℝ) :
    lam⁻¹ * s - 1 ≤ lam⁻¹ * E + 2 ↔ s ≤ E + 3 * lam := by
  have key : lam⁻¹ * E + 2 - (lam⁻¹ * s - 1) = lam⁻¹ * (E + 3 * lam - s) := by
    field_simp; ring
  rw [← sub_nonneg, key, mul_nonneg_iff_of_pos_left (inv_pos.2 hlam), sub_nonneg]

private theorem gen_ne_zero {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) (hlam : lam ≠ 0) :
    σ (AdjoinSimple.gen ℚ lam) ≠ 0 := by
  refine (map_ne_zero σ).2 ?_
  intro h
  have : ((AdjoinSimple.gen ℚ lam : ℚ⟮lam⟯) : ℝ) = 0 := by rw [h]; rfl
  rw [AdjoinSimple.coe_gen] at this
  exact hlam this

/-- `‖y x - 1‖ ≤ 1` with `x > 0` says `‖y‖ ^ 2 ≤ (2 / x) * Re y`. -/
private theorem sq_norm_le_of_near_one {y : ℂ} {X : ℝ} (hX : 0 < X)
    (h : ‖y * (X : ℂ) - 1‖ ≤ 1) : ‖y‖ ^ 2 ≤ 2 / X * y.re := by
  have h2 : ‖y * (X : ℂ) - 1‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (y * (X : ℂ) - 1)]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.sub_im, Complex.mul_im, Complex.one_im, mul_zero, sub_zero] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hX]
  nlinarith

/-- **Criterion on the levels.** For `U` in the closed right half-plane, the rational starts that
reach `1` or `2` are those of the trivial list when the points `y * x` for rational `x` and, after
one central step, the points `s / y - 1` for rational `s` keep away from the discs of their
levels. -/
theorem mirrorStep_hits_iff_of_returnLevels {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {U : Set ℂ}
    (h1U : (1 : ℂ) ∈ U) (h2U : (2 : ℂ) ∈ U)
    (hh : ∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U)
    (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U) (hre : ∀ s ∈ U, 0 ≤ s.re)
    (hray : ∀ (k : ℕ) (x : ℚ), returnLevel lam (k + 1) < lam * (x : ℝ) →
      lam * (x : ℝ) ≤ returnLevel lam (k + 2) →
      ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ ^ (k + 1) <
        ‖σ (AdjoinSimple.gen ℚ lam) * (((x : ℚ) : ℝ) : ℂ) -
          levelCentre (σ (AdjoinSimple.gen ℚ lam)) (k + 1)‖)
    (hcen : ∀ s : ℚ, lam ≤ (s : ℝ) → (s : ℝ) ≤ 3 * lam →
      ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 ≤ (s : ℝ) * (σ (AdjoinSimple.gen ℚ lam)).re →
      ‖σ (AdjoinSimple.gen ℚ lam)‖ < ‖(((s : ℚ) : ℝ) : ℂ) - 2 * σ (AdjoinSimple.gen ℚ lam)‖)
    (hlev : ∀ (k : ℕ) (s : ℚ), 3 * lam + returnLevel lam k < (s : ℝ) →
      (s : ℝ) ≤ 3 * lam + returnLevel lam (k + 1) →
      ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 ≤ (s : ℝ) * (σ (AdjoinSimple.gen ℚ lam)).re →
      ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ ^ k <
        ‖(((s : ℚ) : ℝ) : ℂ) - 3 * σ (AdjoinSimple.gen ℚ lam) -
          levelCentre (σ (AdjoinSimple.gen ℚ lam)) k‖)
    (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  rcases le_or_gt lam 0 with hl | hlam
  · exact mirrorStep_hits_iff (Or.inl hl) q
  have hy : σ (AdjoinSimple.gen ℚ lam) ≠ 0 := gen_ne_zero σ hlam.ne'
  refine mirrorStep_hits_iff_of_firstReturn σ h1U h2U hh hc hre (fun x hx => ?_) q
  set y := σ (AdjoinSimple.gen ℚ lam) with hydef
  have hX : (0 : ℝ) < x := by exact_mod_cast hx
  have hxc : ((x : ℚ) : ℂ) = (((x : ℚ) : ℝ) : ℂ) := (Complex.ofReal_ratCast x).symm
  rw [hxc]
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = (x : ℝ) := ⟨_, rfl⟩
  rw [← hXd] at hX ⊢
  have hu : 0 < ‖y‖ := norm_pos_iff.2 hy
  by_cases hA : 2 < lam * X
  · refine ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    simp only [Function.iterate_zero, id_eq]
    rw [firstReturnOutside_iff_levels hlam hy]
    exact ⟨fun h => absurd h (not_le.2 hA), fun k h1 h2 => by subst hXd; exact hray k x h1 h2⟩
  push Not at hA
  by_cases hB : 1 < ‖y * (X : ℂ) - 1‖
  · refine ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    simp only [Function.iterate_zero, id_eq]
    rw [firstReturnOutside_iff_levels hlam hy]
    refine ⟨fun _ => hB, fun k h1 _ => ?_⟩
    have := rl_mono hlam (show 1 ≤ k + 1 by omega)
    rw [rl_one] at this
    simp only at h1
    linarith
  push Not at hB
  -- the central step: `s = 2 / x`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 / X := ⟨_, rfl⟩
  have hcast : (((2 / x : ℚ)) : ℝ) = 2 / X := by rw [hXd]; push_cast; ring
  have hcenR : ∀ r : ℝ, r = 2 / X → lam ≤ r → r ≤ 3 * lam → ‖y‖ ^ 2 ≤ r * y.re →
      ‖y‖ < ‖(r : ℂ) - 2 * y‖ := by
    rintro r rfl; rw [← hcast]; exact hcen _
  have hlevR : ∀ (k : ℕ) (r : ℝ), r = 2 / X → 3 * lam + returnLevel lam k < r →
      r ≤ 3 * lam + returnLevel lam (k + 1) → ‖y‖ ^ 2 ≤ r * y.re →
      ‖y⁻¹‖ ^ k < ‖(r : ℂ) - 3 * y - levelCentre y k‖ := by
    rintro k r rfl; rw [← hcast]; exact hlev k _
  have hls : lam ≤ s := by rw [hs, le_div_iff₀ hX]; linarith
  have hms : ‖y‖ ^ 2 ≤ s * y.re := by rw [hs]; exact sq_norm_le_of_near_one hX hB
  have hstep : (pairStep lam y)^[1] (lam * X, y * (X : ℂ)) =
      (lam⁻¹ * s - 1, y⁻¹ * (s : ℂ) - 1) := by
    have hn : ¬ 2 < lam * X := not_lt.2 hA
    simp only [Function.iterate_one, pairStep, hn, ite_false, Prod.mk.injEq]
    have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    constructor
    · rw [hs]; field_simp
    · rw [hs]; push_cast; field_simp
  refine ⟨1, fun m hm => ?_, ?_⟩
  · obtain rfl : m = 0 := by omega
    simp only [Function.iterate_zero, id_eq, ne_eq, Prod.mk.injEq, not_and]
    intro h1 h2
    have hyl : y = (lam : ℂ) := by
      have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
      have h1c : (lam : ℂ) * X = 2 := by exact_mod_cast h1
      exact mul_right_cancel₀ hX0 (h2.trans h1c.symm)
    have := hcenR lam ((eq_div_iff hX.ne').2 h1) le_rfl (by linarith) (by
      rw [hyl, Complex.norm_real, Real.norm_of_nonneg hlam.le, Complex.ofReal_re]; nlinarith)
    rw [hyl] at this
    have e : (lam : ℂ) - 2 * (lam : ℂ) = -(lam : ℂ) := by ring
    rw [e, norm_neg] at this
    exact lt_irrefl _ this
  rw [hstep, firstReturnOutside_iff_levels hlam hy]
  have hyinv : ‖y⁻¹‖ = ‖y‖⁻¹ := norm_inv y
  refine ⟨fun hT => ?_, fun k h1 h2 => ?_⟩
  · -- the return point itself
    have hs3 : s ≤ 3 * lam := by
      have := (inv_affine_le hlam 0 s).1 (by simpa using hT)
      linarith
    have h := hcenR s hs hls hs3 hms
    have e : y⁻¹ * (s : ℂ) - 1 - 1 = y⁻¹ * ((s : ℂ) - 2 * y) := by
      field_simp; ring
    simp only
    rw [e, norm_mul, hyinv, inv_mul_eq_div, one_lt_div hu]
    exact h
  · -- later levels
    simp only at h1 h2
    rw [rl_succ lam k] at h1
    rw [show k + 2 = (k + 1) + 1 from rfl, rl_succ lam (k + 1)] at h2
    have hlo := (inv_affine_lt hlam _ s).1 h1
    have hhi := (inv_affine_le hlam _ s).1 h2
    have h := hlevR k s hs (by linarith) (by linarith) hms
    have e : y⁻¹ * (s : ℂ) - 1 - levelCentre y (k + 1) =
        y⁻¹ * ((s : ℂ) - 3 * y - levelCentre y k) := by
      rw [lc_succ]; field_simp; ring
    rw [e, norm_mul, pow_succ, mul_comm]
    exact mul_lt_mul_of_pos_left h (norm_pos_iff.2 (inv_ne_zero hy))

/-! ### The explicit region -/

private theorem lc_one (y : ℂ) : levelCentre y 1 = y⁻¹ + 2 := by
  rw [lc_succ, lc_zero, mul_one]

private theorem lc_two (y : ℂ) : levelCentre y 2 = y⁻¹ * (y⁻¹ + 2) + 2 := by
  rw [lc_succ, lc_one]

/-- Either case of the ray inequality gives `lam ≤ u`, `lam ^ 2 ≤ u ^ 3` and
`lam ^ 3 ≤ u ^ 4`. -/
private theorem real_hray_facts {lam u : ℝ} (hlam : 0 < lam) (hu : 0 < u)
    (h : lam * (1 + u) ≤ u ^ 2 ∨ lam ^ 2 * (1 + u) ≤ u ^ 3) :
    lam ≤ u ∧ lam ^ 2 ≤ u ^ 3 ∧ lam ^ 3 ≤ u ^ 4 := by
  have h12 : lam ≤ u ∧ lam ^ 2 ≤ u ^ 3 := by
    rcases h with h | h
    · have hl : lam ≤ u := by
        by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 + u)]
      refine ⟨hl, ?_⟩
      have h1 : (lam * (1 + u)) ^ 2 ≤ (u ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
      have h2 : u ^ 4 ≤ u ^ 3 * (1 + u) ^ 2 := by nlinarith [pow_pos hu 3, pow_pos hu 4]
      have h3 : lam ^ 2 * (1 + u) ^ 2 ≤ u ^ 3 * (1 + u) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    · have h2 : lam ^ 2 ≤ u ^ 3 := by nlinarith [sq_nonneg lam]
      refine ⟨?_, h2⟩
      by_contra hc
      push Not at hc
      have : u ^ 2 < lam ^ 2 := by nlinarith
      nlinarith [pow_pos hu 2]
  refine ⟨h12.1, h12.2, ?_⟩
  have := mul_le_mul h12.1 h12.2 (by positivity) hu.le
  nlinarith

private theorem real_ray0 {lam u : ℝ} (hlam : 0 < lam) (hu : 0 < u)
    (h : lam * (1 + u) ≤ u ^ 2) : u⁻¹ + 2 + u⁻¹ ≤ u / lam * 2 := by
  have key : u / lam * 2 - (u⁻¹ + 2 + u⁻¹) = 2 * (u ^ 2 - lam * (1 + u)) / (lam * u) := by
    field_simp; ring
  have : 0 ≤ 2 * (u ^ 2 - lam * (1 + u)) / (lam * u) :=
    div_nonneg (by linarith) (by positivity)
  linarith

private theorem real_ray1 {lam u : ℝ} (hlam : 0 < lam) (hu : 0 < u) (hl : lam ≤ u)
    (h : lam ^ 2 * (1 + u) ≤ u ^ 3) :
    u⁻¹ * (u⁻¹ + 2) + 2 + u⁻¹ ^ 2 ≤ u / lam * (lam⁻¹ * 2 + 2) := by
  have key : u / lam * (lam⁻¹ * 2 + 2) - (u⁻¹ * (u⁻¹ + 2) + 2 + u⁻¹ ^ 2) =
      2 * ((u ^ 3 - lam ^ 2 * (1 + u)) + lam * u ^ 2 * (u - lam)) / (lam ^ 2 * u ^ 2) := by
    field_simp; ring
  have : 0 ≤ 2 * ((u ^ 3 - lam ^ 2 * (1 + u)) + lam * u ^ 2 * (u - lam)) / (lam ^ 2 * u ^ 2) := by
    refine div_nonneg ?_ (by positivity)
    have : 0 ≤ lam * u ^ 2 * (u - lam) := by
      have := sub_nonneg.2 hl; positivity
    linarith
  linarith

private theorem real_ray_im {a b u : ℝ} (hu : 0 < u)
    (h : u ^ 2 < 2 * |b| * (u ^ 2 + a)) :
    u⁻¹ < u * |-(a / u ^ 2 * (-b / u ^ 2) + -b / u ^ 2 * (a / u ^ 2 + 2))| := by
  have hpos : 0 < u ^ 2 + a := by
    by_contra hc; push Not at hc
    nlinarith [abs_nonneg b]
  have e : -(a / u ^ 2 * (-b / u ^ 2) + -b / u ^ 2 * (a / u ^ 2 + 2)) =
      b * (2 * (u ^ 2 + a)) / u ^ 4 := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (u ^ 2 + a)),
    abs_of_pos (by positivity : (0 : ℝ) < u ^ 4)]
  have key : u * (|b| * (2 * (u ^ 2 + a)) / u ^ 4) - u⁻¹ =
      (2 * |b| * (u ^ 2 + a) - u ^ 2) / u ^ 3 := by
    field_simp
  have : 0 < (2 * |b| * (u ^ 2 + a) - u ^ 2) / u ^ 3 := div_pos (by linarith) (by positivity)
  linarith

private theorem real_lev0 {lam a b u s : ℝ} (hlam : 0 < lam) (hu : 0 < u)
    (hm : u ^ 2 = a ^ 2 + b ^ 2) (hb : 9 * b ^ 2 ≤ 1) (hI : u < |b| * (3 * u ^ 2 - 1))
    (hs : 3 * lam < s) (hms : u ^ 2 ≤ s * a)
    (hcen : 3 * lam * a < u ^ 2 ∨ u ^ 2 < 4 * b ^ 2 ∨
      (3 * lam ≤ 2 * a ∧ u ^ 2 < (2 * a - 3 * lam) ^ 2 + 4 * b ^ 2)) :
    2 < 3 * a - 3 * lam := by
  have hb2 : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  have hβ : |b| ≤ 1 / 3 := by nlinarith [abs_nonneg b]
  have h3 : 0 < 3 * u ^ 2 - 1 := by
    by_contra hc; push Not at hc
    nlinarith [abs_nonneg b, mul_nonneg (abs_nonneg b) (neg_nonneg.2 hc)]
  have hu3 : u < (3 * u ^ 2 - 1) / 3 := by
    have := mul_le_mul_of_nonneg_right hβ h3.le
    linarith
  have hu54 : 5 / 4 < u := by
    by_contra hc; push Not at hc
    nlinarith
  have ha0 : 0 < a := by
    by_contra hc; push Not at hc
    have : s * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    nlinarith
  have ha76 : 7 / 6 < a := by nlinarith
  rcases hcen with h | h | ⟨h1, h2⟩
  · by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc ha0.le]
  · nlinarith
  · by_contra hc; push Not at hc
    have hx : 0 ≤ 2 * a - 3 * lam := by linarith
    have hc' : 2 * a - 3 * lam ≤ 2 - a := by linarith
    nlinarith [mul_le_mul hc' hc' hx (by linarith : (0 : ℝ) ≤ 2 - a)]

private theorem real_lev1 {b u : ℝ} (hu : 0 < u) (hI : u < |b| * (3 * u ^ 2 - 1)) :
    u⁻¹ < |-(3 * b) - -b / u ^ 2| := by
  have h3 : 0 < 3 * u ^ 2 - 1 := by
    by_contra hc; push Not at hc
    nlinarith [abs_nonneg b, mul_nonneg (abs_nonneg b) (neg_nonneg.2 hc)]
  have e : -(3 * b) - -b / u ^ 2 = -(b * (3 * u ^ 2 - 1) / u ^ 2) := by
    field_simp; ring
  rw [e, abs_neg, abs_div, abs_mul, abs_of_pos h3, abs_of_pos (by positivity : (0 : ℝ) < u ^ 2)]
  have key : |b| * (3 * u ^ 2 - 1) / u ^ 2 - u⁻¹ = (|b| * (3 * u ^ 2 - 1) - u) / u ^ 2 := by
    field_simp
  have : 0 < (|b| * (3 * u ^ 2 - 1) - u) / u ^ 2 := div_pos (by linarith) (by positivity)
  linarith

private theorem real_deep1 {lam a b u : ℝ} (hlam : 0 < lam) (hu : 0 < u)
    (hm : u ^ 2 = a ^ 2 + b ^ 2)
    (h : lam * a * (3 * u ^ 4 + 2 * u ^ 2 + 2 * a) ≤ (3 * lam ^ 2 + 2) * u ^ 4) :
    3 * a + (a / u ^ 2 * (a / u ^ 2 + 2) - -b / u ^ 2 * (-b / u ^ 2) + 2) + u⁻¹ ^ 2 ≤
      3 * lam + (lam⁻¹ * 2 + 2) := by
  have hb : b ^ 2 = u ^ 2 - a ^ 2 := by linarith
  have key : 3 * lam + (lam⁻¹ * 2 + 2) -
      (3 * a + (a / u ^ 2 * (a / u ^ 2 + 2) - -b / u ^ 2 * (-b / u ^ 2) + 2) + u⁻¹ ^ 2) =
      ((3 * lam ^ 2 + 2) * u ^ 4 - lam * a * (3 * u ^ 4 + 2 * u ^ 2 + 2 * a)) / (lam * u ^ 4) := by
    have e : -b / u ^ 2 * (-b / u ^ 2) = (u ^ 2 - a ^ 2) / u ^ 4 := by
      rw [← hb]; field_simp
    rw [e]
    field_simp; ring
  have : 0 ≤ ((3 * lam ^ 2 + 2) * u ^ 4 - lam * a * (3 * u ^ 4 + 2 * u ^ 2 + 2 * a)) /
      (lam * u ^ 4) := div_nonneg (by linarith) (by positivity)
  linarith

private theorem real_deep2 {a b u : ℝ} (hu : 0 < u)
    (h : u ^ 2 < |b| * (3 * u ^ 4 - 2 * u ^ 2 - 2 * a)) :
    u⁻¹ ^ 2 < |-(3 * b) - (a / u ^ 2 * (-b / u ^ 2) + -b / u ^ 2 * (a / u ^ 2 + 2))| := by
  have e : -(3 * b) - (a / u ^ 2 * (-b / u ^ 2) + -b / u ^ 2 * (a / u ^ 2 + 2)) =
      -(b * (3 * u ^ 4 - 2 * u ^ 2 - 2 * a) / u ^ 4) := by
    field_simp; ring
  rw [e, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u ^ 4)]
  have h1 : |b| * (3 * u ^ 4 - 2 * u ^ 2 - 2 * a) ≤ |b| * |3 * u ^ 4 - 2 * u ^ 2 - 2 * a| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg b)
  have key : |b| * (3 * u ^ 4 - 2 * u ^ 2 - 2 * a) / u ^ 4 - u⁻¹ ^ 2 =
      (|b| * (3 * u ^ 4 - 2 * u ^ 2 - 2 * a) - u ^ 2) / u ^ 4 := by
    field_simp
  have h2 : 0 < (|b| * (3 * u ^ 4 - 2 * u ^ 2 - 2 * a) - u ^ 2) / u ^ 4 :=
    div_pos (by linarith) (by positivity)
  have h3 : |b| * (3 * u ^ 4 - 2 * u ^ 2 - 2 * a) / u ^ 4 ≤
      |b| * |3 * u ^ 4 - 2 * u ^ 2 - 2 * a| / u ^ 4 :=
    div_le_div_of_nonneg_right h1 (by positivity)
  linarith

private theorem real_deep3 {lam a u : ℝ} (hlam : 0 < lam) (hu : 0 < u)
    (h : lam ^ 2 * (3 * a * u ^ 3 + 2 * u ^ 2 + 2 * u + 2) ≤ u ^ 3 * (3 * lam ^ 3 + 2 * lam + 2)) :
    3 * a + (u⁻¹ * (u⁻¹ * (u⁻¹ + 2) + 2) + 2) + u⁻¹ ^ 3 ≤
      3 * lam + (lam⁻¹ * (lam⁻¹ * 2 + 2) + 2) := by
  have key : 3 * lam + (lam⁻¹ * (lam⁻¹ * 2 + 2) + 2) -
      (3 * a + (u⁻¹ * (u⁻¹ * (u⁻¹ + 2) + 2) + 2) + u⁻¹ ^ 3) =
      (u ^ 3 * (3 * lam ^ 3 + 2 * lam + 2) - lam ^ 2 * (3 * a * u ^ 3 + 2 * u ^ 2 + 2 * u + 2)) /
        (lam ^ 2 * u ^ 3) := by
    field_simp; ring
  have : 0 ≤ (u ^ 3 * (3 * lam ^ 3 + 2 * lam + 2) -
      lam ^ 2 * (3 * a * u ^ 3 + 2 * u ^ 2 + 2 * u + 2)) / (lam ^ 2 * u ^ 3) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- **Explicit region.** With `y = σ lam` and `U` in the closed right half-plane, four inequalities
in `lam`, `Re y` and `|Im y|` give the conclusion: `hray` covers the ray levels, `hcen` the point
after the central step, `hI` the first level of the real ray and `hdeep` its later levels. -/
theorem mirrorStep_hits_iff_of_levelRegion {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {U : Set ℂ}
    (h1U : (1 : ℂ) ∈ U) (h2U : (2 : ℂ) ∈ U)
    (hh : ∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U)
    (hre : ∀ s ∈ U, 0 ≤ s.re)
    (hray : lam * (1 + ‖σ (AdjoinSimple.gen ℚ lam)‖) ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 ∨
      (lam ^ 2 * (1 + ‖σ (AdjoinSimple.gen ℚ lam)‖) ≤ ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 ∧
        ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 < 2 * |(σ (AdjoinSimple.gen ℚ lam)).im| *
          (‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 + (σ (AdjoinSimple.gen ℚ lam)).re)))
    (hcen : 3 * lam * (σ (AdjoinSimple.gen ℚ lam)).re < ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 ∨
      ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 < 4 * (σ (AdjoinSimple.gen ℚ lam)).im ^ 2 ∨
      (3 * lam ≤ 2 * (σ (AdjoinSimple.gen ℚ lam)).re ∧
        ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 <
          (2 * (σ (AdjoinSimple.gen ℚ lam)).re - 3 * lam) ^ 2 +
            4 * (σ (AdjoinSimple.gen ℚ lam)).im ^ 2))
    (hI : ‖σ (AdjoinSimple.gen ℚ lam)‖ <
      |(σ (AdjoinSimple.gen ℚ lam)).im| * (3 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 - 1))
    (hdeep : lam * (σ (AdjoinSimple.gen ℚ lam)).re *
        (3 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 +
          2 * (σ (AdjoinSimple.gen ℚ lam)).re) ≤
        (3 * lam ^ 2 + 2) * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4 ∨
      (‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 < |(σ (AdjoinSimple.gen ℚ lam)).im| *
          (3 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4 - 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 -
            2 * (σ (AdjoinSimple.gen ℚ lam)).re) ∧
        lam ^ 2 * (3 * (σ (AdjoinSimple.gen ℚ lam)).re * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 +
            2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ + 2) ≤
          ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 * (3 * lam ^ 3 + 2 * lam + 2)))
    (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  rcases le_or_gt lam 0 with hl | hlam
  · exact mirrorStep_hits_iff (Or.inl hl) q
  have hy : σ (AdjoinSimple.gen ℚ lam) ≠ 0 := gen_ne_zero σ hlam.ne'
  refine mirrorStep_hits_iff_of_returnLevels σ h1U h2U hh hc hre ?_ ?_ ?_ q
  all_goals set y := σ (AdjoinSimple.gen ℚ lam) with hydef
  all_goals
    have hu : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hm : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hτr : (y⁻¹).re = y.re / ‖y‖ ^ 2 := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hτi : (y⁻¹).im = -y.im / ‖y‖ ^ 2 := by
      rw [Complex.inv_im, Complex.normSq_eq_norm_sq]
    have hρ : ‖y⁻¹‖ = ‖y‖⁻¹ := norm_inv y
    obtain ⟨hlu, hp2, hp3⟩ := real_hray_facts hlam hu (hray.imp id And.left)
    have hc1 : ‖levelCentre y 1‖ ≤ ‖y‖⁻¹ + 2 := by
      have := norm_lc_succ_le y 0
      rwa [lc_zero, norm_one, mul_one] at this
    have hc2 : ‖levelCentre y 2‖ ≤ ‖y‖⁻¹ * (‖y‖⁻¹ + 2) + 2 := by
      have := norm_lc_succ_le y 1
      have := mul_le_mul_of_nonneg_left hc1 (inv_nonneg.2 hu.le)
      linarith
  · -- the ray condition
    intro k x0 h1 h2
    generalize ((x0 : ℚ) : ℝ) = x at h1 h2 ⊢
    rcases hray with H1 | ⟨H2a, H2b⟩
    · refine rayLevel_of_norm hlam hlu 0 ?_ (Nat.zero_le k) h1
      simp only [zero_add, pow_one, rl_one, hρ]
      linarith [real_ray0 hlam hu H1]
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [zero_add, pow_one, rl_one, hρ] at h1 ⊢
        have e : y * (x : ℂ) - levelCentre y 1 = y * ((x : ℂ) - y⁻¹ * (y⁻¹ + 2)) := by
          rw [lc_one]; field_simp
        rw [e, norm_mul]
        have him : ((x : ℂ) - y⁻¹ * (y⁻¹ + 2)).im =
            -(y.re / ‖y‖ ^ 2 * (-y.im / ‖y‖ ^ 2) + -y.im / ‖y‖ ^ 2 * (y.re / ‖y‖ ^ 2 + 2)) := by
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.add_re,
            Complex.add_im, hτr, hτi, Complex.re_ofNat, Complex.im_ofNat]
          ring
        have hle := Complex.abs_im_le_norm ((x : ℂ) - y⁻¹ * (y⁻¹ + 2))
        rw [him] at hle
        have := real_ray_im hu H2b
        have := mul_le_mul_of_nonneg_left hle hu.le
        linarith
      · refine rayLevel_of_norm hlam hlu 1 ?_ hk h1
        rw [show (1 + 1 : ℕ) = 2 from rfl, rl_two, hρ]
        linarith [real_ray1 hlam hu hlu H2a]
  · -- the central condition
    intro s0 hs1 hs3 hms
    generalize ((s0 : ℚ) : ℝ) = s at hs1 hs3 hms ⊢
    have hs0 : 0 < s := lt_of_lt_of_le hlam hs1
    rcases hcen with C | C | ⟨C1, C2⟩
    · exfalso
      rcases le_or_gt y.re 0 with ha | ha
      · have : s * y.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le ha
        nlinarith
      · have : s * y.re ≤ 3 * lam * y.re := mul_le_mul_of_nonneg_right hs3 ha.le
        linarith
    · have hle := Complex.abs_im_le_norm ((s : ℂ) - 2 * y)
      have e : ((s : ℂ) - 2 * y).im = -(2 * y.im) := by
        simp [Complex.sub_im, Complex.mul_im]
      rw [e, abs_neg, abs_mul, abs_two] at hle
      have : ‖y‖ < 2 * |y.im| := by
        by_contra hc; push Not at hc
        nlinarith [sq_abs y.im, abs_nonneg y.im]
      linarith
    · have hsq : ‖(s : ℂ) - 2 * y‖ ^ 2 = (s - 2 * y.re) ^ 2 + 4 * y.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
        ring
      have hx : 0 ≤ 2 * y.re - 3 * lam := by linarith
      have h3 : (2 * y.re - 3 * lam) ^ 2 ≤ (s - 2 * y.re) ^ 2 := by
        have hx2 : 2 * y.re - 3 * lam ≤ 2 * y.re - s := by linarith
        nlinarith [mul_le_mul hx2 hx2 hx (by linarith : (0 : ℝ) ≤ 2 * y.re - s)]
      have : ‖y‖ ^ 2 < ‖(s : ℂ) - 2 * y‖ ^ 2 := by rw [hsq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  · -- the real ray `s ↦ s - 3 y`
    intro k s0 h1 h2 hms
    generalize ((s0 : ℚ) : ℝ) = s at h1 h2 hms ⊢
    match k, h1, h2 with
    | 0, h1, h2 =>
      simp only [rl_zero, add_zero, zero_add, rl_one, pow_zero, lc_zero] at h1 h2 ⊢
      by_cases hb : 1 < 9 * y.im ^ 2
      · have hle := Complex.abs_im_le_norm ((s : ℂ) - 3 * y - 1)
        have e : ((s : ℂ) - 3 * y - 1).im = -(3 * y.im) := by
          simp [Complex.sub_im, Complex.mul_im]
        rw [e, abs_neg, abs_mul] at hle
        have : 1 < 3 * |y.im| := by
          by_contra hc; push Not at hc
          nlinarith [sq_abs y.im, abs_nonneg y.im]
        norm_num at hle
        linarith
      · push Not at hb
        have key := real_lev0 hlam hu hm hb hI h1 hms hcen
        have hle := Complex.abs_re_le_norm ((s : ℂ) - 3 * y - 1)
        have e : ((s : ℂ) - 3 * y - 1).re = s - 3 * y.re - 1 := by
          simp [Complex.sub_re, Complex.mul_re]
        rw [e] at hle
        have := neg_abs_le (s - 3 * y.re - 1)
        linarith
    | 1, h1, h2 =>
      rw [pow_one, hρ, lc_one]
      have hle := Complex.abs_im_le_norm ((s : ℂ) - 3 * y - (y⁻¹ + 2))
      have e : ((s : ℂ) - 3 * y - (y⁻¹ + 2)).im = -(3 * y.im) - -y.im / ‖y‖ ^ 2 := by
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.add_im, hτi,
          Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [e] at hle
      linarith [real_lev1 hu hI]
    | k + 2, h1, h2 =>
      rcases hdeep with D | ⟨D1, D2⟩
      · refine centralLevel_of_re hlam hlu 2 hp2 ?_ (by omega) h1
        rw [lc_two, rl_two, hρ]
        have e : (3 * y + (y⁻¹ * (y⁻¹ + 2) + 2)).re =
            3 * y.re + (y.re / ‖y‖ ^ 2 * (y.re / ‖y‖ ^ 2 + 2) -
              -y.im / ‖y‖ ^ 2 * (-y.im / ‖y‖ ^ 2) + 2) := by
          simp only [Complex.add_re, Complex.mul_re, Complex.add_im, hτr, hτi,
            Complex.re_ofNat, Complex.im_ofNat]
          ring
        rw [e]
        exact real_deep1 hlam hu hm D
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [hρ, lc_two]
          have hle := Complex.abs_im_le_norm ((s : ℂ) - 3 * y - (y⁻¹ * (y⁻¹ + 2) + 2))
          have e : ((s : ℂ) - 3 * y - (y⁻¹ * (y⁻¹ + 2) + 2)).im =
              -(3 * y.im) - (y.re / ‖y‖ ^ 2 * (-y.im / ‖y‖ ^ 2) +
                -y.im / ‖y‖ ^ 2 * (y.re / ‖y‖ ^ 2 + 2)) := by
            simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.add_re,
              Complex.add_im, hτr, hτi, Complex.re_ofNat, Complex.im_ofNat]
            ring
          rw [e] at hle
          linarith [real_deep2 hu D1]
        · refine centralLevel_of_re hlam hlu 3 hp3 ?_ (by omega) h1
          have hc3 : ‖levelCentre y 3‖ ≤ ‖y‖⁻¹ * (‖y‖⁻¹ * (‖y‖⁻¹ + 2) + 2) + 2 := by
            have := norm_lc_succ_le y 2
            have := mul_le_mul_of_nonneg_left hc2 (inv_nonneg.2 hu.le)
            linarith
          have hre3 : (3 * y + levelCentre y 3).re ≤ 3 * y.re + ‖levelCentre y 3‖ := by
            rw [Complex.add_re]
            have := Complex.re_le_norm (levelCentre y 3)
            have e : (3 * y).re = 3 * y.re := by simp [Complex.mul_re]
            linarith
          rw [show (3 : ℕ) = 2 + 1 from rfl, rl_succ, rl_two, hρ]
          have := real_deep3 hlam hu D2
          linarith

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorReturnLevels

end
