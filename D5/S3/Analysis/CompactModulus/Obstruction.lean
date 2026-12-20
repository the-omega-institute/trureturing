/- GID: D5/S3/Analysis/CompactModulus/Obstruction
   generality: G
   mirror-B: D5/B/S3/Analysis/CompactModulus/Obstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive weakly continuous geometric series obstructs a compact modulus. -/

module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A triangular obstruction to compact moduli

A sequence of functionals that detects every point of a hyperplane and has a triangular
pairing with unit-ball vectors gives a positive weakly continuous scalar function.
Its reciprocal diverges along these vectors and yields a dual-valued operator.
-/

public section

set_option autoImplicit false

open Filter
open scoped ENNReal NNReal Topology

namespace D5.S3.Analysis.CompactModulus

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The sequential convention of Kasyanov's Definition 2.6. -/
@[expose] def WeakToStrong (A : X → StrongDual ℝ X) : Prop :=
  ∀ (u : ℕ → X) (x : X), Tendsto (fun n => toWeakSpace ℝ X (u n)) atTop
    (𝓝 (toWeakSpace ℝ X x)) → Tendsto (fun n => A (u n)) atTop (𝓝 (A x))

/-- Definition 2.2, stated as a norm bound and a seminorm-Cauchy subsequence. -/
@[expose] def IsCompactSeminorm (p : Seminorm ℝ X) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x, p x ≤ C * ‖x‖) ∧
    ∀ (u : ℕ → X), (∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → p (u (k m) - u (k n)) < ε

/-- A finite modulus on the nonnegative reals, with the right limit at zero. -/
@[expose] def IsModulus (ω : ℝ≥0 → ℝ≥0) : Prop :=
  Monotone ω ∧ ω 0 = 0 ∧ Tendsto ω (𝓝[>] 0) (𝓝 0)

/-- The extended supremum on the seminorm unit ball. The ball contains zero, so taking
the nonnegative part of each value before the supremum preserves the source definition. -/
@[expose] def dualSeminorm (p : Seminorm ℝ X) (f : StrongDual ℝ X) : ℝ≥0∞ :=
  ⨆ w : {w : X // p w ≤ 1}, ENNReal.ofReal (f w)

/-- Definition 2.9 and equation (2.3), with the same seminorm on every closed ball. -/
@[expose] def HasCompactModulus (A : X → StrongDual ℝ X) : Prop :=
  ∃ p : Seminorm ℝ X, IsCompactSeminorm p ∧
    ∀ R : ℝ, 0 < R → ∃ ω : ℝ≥0 → ℝ≥0, IsModulus ω ∧
      ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
        dualSeminorm p (A u - A v) ≤ (ω ⟨p (u - v), apply_nonneg p _⟩ : ℝ≥0∞)

private theorem eval_le_of_dualSeminorm_le {p : Seminorm ℝ X} {f : StrongDual ℝ X}
    {M : ℝ≥0} (h : dualSeminorm p f ≤ (M : ℝ≥0∞)) {w : X} (hw : p w ≤ 1) :
    f w ≤ (M : ℝ) := by
  have hsup := (le_iSup (fun v : {v : X // p v ≤ 1} => ENNReal.ofReal (f v)) ⟨w, hw⟩).trans h
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hsup

/-- A finite upper bound for the extended dual seminorm is exactly the homogeneous
absolute-value estimate, including vectors in the kernel of the seminorm. The forward
bound is Kasyanov’s Lemma 2.4(a) for continuous seminorms. -/
theorem dualSeminorm_le_iff (p : Seminorm ℝ X) (f : StrongDual ℝ X) (M : ℝ≥0) :
    dualSeminorm p f ≤ (M : ℝ≥0∞) ↔ ∀ w, |f w| ≤ (M : ℝ) * p w := by
  constructor
  · intro h w
    have habs (v : X) (hv : p v ≤ 1) : |f v| ≤ (M : ℝ) := by
      refine abs_le.mpr ⟨?_, eval_le_of_dualSeminorm_le h hv⟩
      have hn := eval_le_of_dualSeminorm_le h (w := -v) (by simpa using hv)
      rw [map_neg] at hn
      linarith
    apply le_of_forall_pos_le_add
    intro ε hε
    let s := p w + ε / ((M : ℝ) + 1)
    have hden : 0 < (M : ℝ) + 1 := by positivity
    have he : 0 < ε / ((M : ℝ) + 1) := div_pos hε hden
    have hs : 0 < s := add_pos_of_nonneg_of_pos (apply_nonneg p w) he
    have hw : p (s⁻¹ • w) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div,
        div_le_iff₀ hs, one_mul]
      exact le_add_of_nonneg_right he.le
    have hb := habs (s⁻¹ • w) hw
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div,
      div_le_iff₀ hs] at hb
    calc
      |f w| ≤ (M : ℝ) * s := hb
      _ ≤ (M : ℝ) * p w + ε := by
        dsimp [s]
        rw [mul_add]
        gcongr
        have ht := (div_mul_cancel₀ ε (ne_of_gt hden))
        nlinarith
  · intro h
    apply iSup_le
    intro ⟨w, hw⟩
    apply (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr
    rw [ENNReal.coe_toReal]
    exact (le_abs_self _).trans ((h w).trans (mul_le_of_le_one_right M.coe_nonneg hw))

variable (δ : ℝ) (f : ℕ → StrongDual ℝ X) (g : StrongDual ℝ X)

/-- The clipped ramp in the triangular construction. -/
private def ramp (t : ℝ) : ℝ := min 1 (max 0 (2 * t / δ - 1))

private theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp δ t :=
  le_min zero_le_one (le_max_left _ _)

private theorem ramp_le_one (t : ℝ) : ramp δ t ≤ 1 := min_le_left _ _

private theorem ramp_zero : ramp δ 0 = 0 := by norm_num [ramp]

private theorem ramp_eq_one {t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : ramp δ t = 1 := by
  apply min_eq_left
  have h : 1 ≤ 2 * t / δ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith
  exact h.trans (le_max_right _ _)

private theorem ramp_lt_one {t : ℝ} (hδ : 0 < δ) (ht : t < δ) : ramp δ t < 1 := by
  apply (min_le_right _ _).trans_lt
  refine max_lt zero_lt_one ?_
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hδ]
  linarith

private def weight (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

private theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

private theorem weight_hasSum : HasSum weight 1 := by
  convert hasSum_geometric_two.mul_left (1 / 2) using 1
  · ext n
    exact pow_succ' _ _
  · norm_num

private def term (x : X) (n : ℕ) : ℝ := weight n * (1 - ramp δ (f n x))

private theorem term_nonneg (x : X) (n : ℕ) : 0 ≤ term δ f x n :=
  mul_nonneg (weight_pos n).le (sub_nonneg.mpr (ramp_le_one δ _))

private theorem term_norm_le (x : X) (n : ℕ) : ‖term δ f x n‖ ≤ weight n := by
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg δ f x n)]
  exact mul_le_of_le_one_right (weight_pos n).le (by
    linarith [ramp_nonneg δ (f n x)])

private theorem term_summable (x : X) : Summable (term δ f x) :=
  Summable.of_norm_bounded weight_hasSum.summable (term_norm_le δ f x)

/-- The positive denominator used by both explicit models. -/
def weakDenominator (x : X) : ℝ := |g x| + ∑' n, term δ f x n

private theorem eval_weak_continuous (l : StrongDual ℝ X) :
    Continuous (fun x : WeakSpace ℝ X => l ((toWeakSpace ℝ X).symm x)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ X).flip l

private theorem continuous_weakDenominator :
    Continuous (fun x : WeakSpace ℝ X => weakDenominator δ f g ((toWeakSpace ℝ X).symm x)) := by
  refine (eval_weak_continuous g).abs.add (continuous_tsum ?_ weight_hasSum.summable ?_)
  · intro n
    unfold term ramp
    have hscaled := (continuous_const (y := (2 : ℝ))).mul (eval_weak_continuous (f n))
    have hramp := (hscaled.div_const δ).sub (continuous_const (y := (1 : ℝ)))
    exact continuous_const.mul (continuous_const.sub (continuous_const.min
      (continuous_const.max hramp)))
  · exact fun n x => term_norm_le δ f ((toWeakSpace ℝ X).symm x) n

private theorem weakDenominator_pos (hδ : 0 < δ)
    (hdetect : ∀ x, g x = 0 → ∃ j, f j x < δ) (x : X) : 0 < weakDenominator δ f g x := by
  by_cases hg : g x = 0
  · obtain ⟨j, hj⟩ := hdetect x hg
    have hpos : 0 < term δ f x j :=
      mul_pos (weight_pos j) (sub_pos.mpr (ramp_lt_one δ hδ hj))
    have hle := (term_summable δ f x).le_tsum j (fun n _ => term_nonneg δ f x n)
    simpa [weakDenominator, hg] using hpos.trans_le hle
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hg) (tsum_nonneg (term_nonneg δ f x))

private theorem weakDenominator_zero : weakDenominator δ f g 0 = 1 := by
  simpa [weakDenominator, term, ramp_zero] using weight_hasSum.tsum_eq

private theorem weakDenominator_prefix (hδ : 0 < δ) (m : ℕ) (x : X) (hg : g x = 0)
    (hprefix : ∀ j ≤ m, δ ≤ f j x) (htail : ∀ j, m < j → f j x = 0) :
    weakDenominator δ f g x = weight m := by
  have hsum := (term_summable δ f x).sum_add_tsum_nat_add (m + 1)
  have hfirst : ∑ j ∈ Finset.range (m + 1), term δ f x j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [term, ramp_eq_one δ hδ (hprefix j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))]
  have hrest (j : ℕ) : term δ f x (j + (m + 1)) = weight m * weight j := by
    rw [term, htail _ (by omega), ramp_zero, sub_zero, mul_one]
    unfold weight
    rw [← pow_add]
    congr 1
    omega
  rw [hfirst, zero_add] at hsum
  simp only [weakDenominator, hg, abs_zero, zero_add, ← hsum, hrest,
    tsum_mul_left, weight_hasSum.tsum_eq, mul_one]

/-- A rank-one operator obtained from the reciprocal of the positive denominator. -/
def rankOne (x₀ x : X) : StrongDual ℝ X :=
  ((weakDenominator δ f g x)⁻¹ - 1) • ((f 0 x₀)⁻¹ • f 0)

/-- The radius-one estimate with only a norm bound for the seminorm and monotonicity
for the finite modulus. This is implied by Definition 2.9. -/
@[expose] def HasUnitBallEstimate (A : X → StrongDual ℝ X) : Prop :=
  ∃ p : Seminorm ℝ X, (∃ C : ℝ, 0 ≤ C ∧ ∀ x, p x ≤ C * ‖x‖) ∧
    ∃ ω : ℝ≥0 → ℝ≥0, Monotone ω ∧
      ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        dualSeminorm p (A x - A y) ≤ (ω ⟨p (x - y), apply_nonneg p _⟩ : ℝ≥0∞)

/-- Triangular pairings yield a weakly continuous rank-one operator whose source modulus
estimate fails for every norm-continuous seminorm, already on the closed unit ball. -/
theorem triangular_obstruction {δ : ℝ} (hδ : 0 < δ) (f : ℕ → StrongDual ℝ X)
    (g : StrongDual ℝ X) (u : ℕ → X) (hunit : ∀ m, ‖u m‖ ≤ 1)
    (hzero : ∀ m, g (u m) = 0) (hprefix : ∀ m j, j ≤ m → δ ≤ f j (u m))
    (htail : ∀ m j, m < j → f j (u m) = 0)
    (hdetect : ∀ x, g x = 0 → ∃ j, f j x < δ) :
    let A := rankOne δ f g (u 0)
    Continuous (fun x : WeakSpace ℝ X => A ((toWeakSpace ℝ X).symm x)) ∧
      WeakToStrong A ∧ ¬ HasUnitBallEstimate A := by
  let A := rankOne δ f g (u 0)
  have hcont : Continuous (fun x : WeakSpace ℝ X => A ((toWeakSpace ℝ X).symm x)) := by
    exact (((continuous_weakDenominator δ f g).inv₀ fun x =>
      (weakDenominator_pos δ f g hδ hdetect ((toWeakSpace ℝ X).symm x)).ne').sub
      continuous_const).smul continuous_const
  refine ⟨hcont, ?_, ?_⟩
  · intro v x hv
    exact (hcont.tendsto (toWeakSpace ℝ X x)).comp hv
  · rintro ⟨p, ⟨C, hC, hbound⟩, ω, hmono, hω⟩
    let B : ℝ≥0 := ω ⟨C, hC⟩
    have hb (m : ℕ) : dualSeminorm p (A (u m) - A 0) ≤ (B : ℝ≥0∞) := by
      refine (hω (u m) 0 (hunit m) (by simp)).trans (ENNReal.coe_le_coe.mpr (hmono ?_))
      change p (u m - 0) ≤ C
      rw [sub_zero]
      exact (hbound _).trans (mul_le_of_le_one_right hC (hunit m))
    have hA0 : A 0 = 0 := by simp [A, rankOne, weakDenominator_zero]
    have hnorm : (0 : ℝ) < f 0 (u 0) := hδ.trans_le (hprefix 0 0 le_rfl)
    have hvalue (m : ℕ) : (A (u m) - A 0) (u 0) = (2 : ℝ) ^ (m + 1) - 1 := by
      rw [hA0, sub_zero]
      change (((weakDenominator δ f g (u m))⁻¹ - 1) • ((f 0 (u 0))⁻¹ • f 0)) (u 0) = _
      rw [weakDenominator_prefix δ f g hδ m (u m) (hzero m) (hprefix m) (htail m)]
      simp [smul_eq_mul, hnorm.ne', weight, ← inv_pow]
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((B : ℝ) * p (u 0) + 1) (by norm_num : (1 : ℝ) < 2)
    have hpow : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    have hh := (dualSeminorm_le_iff p (A (u m) - A 0) B).mp (hb m) (u 0)
    rw [hvalue] at hh
    linarith [le_abs_self ((2 : ℝ) ^ (m + 1) - 1)]

/-- The universal property in Problem 1. -/
@[expose] def UniversalCompactModulus (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ A : X → StrongDual ℝ X, WeakToStrong A → HasCompactModulus A

/-- A weak-to-strong operator failing the radius-one estimate refutes the universal
property from Definition 2.9. -/
theorem not_universal_of_no_unit_ball_estimate {A : X → StrongDual ℝ X}
    (hA : WeakToStrong A) (hfail : ¬ HasUnitBallEstimate A) : ¬ UniversalCompactModulus X := by
  intro hall
  obtain ⟨p, hp, hball⟩ := hall A hA
  obtain ⟨ω, hω, hestimate⟩ := hball 1 zero_lt_one
  exact hfail ⟨p, hp.1, ω, hω.1, hestimate⟩

end

end D5.S3.Analysis.CompactModulus
