/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonClockPeriods
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonClockPeriods
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full positive-width Poisson trace has only the zero period and strict visibility at nonzero lag. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Prime-power corners exclude nonzero periods of the full Poisson trace. Strictly
positive spectral weights then exclude both signs of unit visibility away from zero.

The abstract arguments are from the source proof in request #1552 by loning.
https://github.com/the-omega-institute/trureturing-requests/issues/1552#issuecomment-7431736561
-/

set_option autoImplicit false

noncomputable section

open D5.S3.Weil.Mertens.IntegratedExplicit
open PoissonTrace.ActualPoissonWidth

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods

/-- An integer scale that sends both two and three to prime powers is at most one. -/
theorem two_three_scale (l : ℕ) (h₂ : IsPrimePow (2 * l)) (h₃ : IsPrimePow (3 * l)) :
    l ≤ 1 := by
  by_contra! h
  obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
  obtain ⟨p₂, _, hu₂⟩ := isPrimePow_iff_unique_prime_dvd.mp h₂
  obtain ⟨p₃, _, hu₃⟩ := isPrimePow_iff_unique_prime_dvd.mp h₃
  have a := hu₂ 2 ⟨Nat.prime_two, dvd_mul_right 2 l⟩
  have b := hu₃ 3 ⟨Nat.prime_three, dvd_mul_right 3 l⟩
  have c := hu₂ p ⟨hp, dvd_mul_of_dvd_right hpl 2⟩
  have d := hu₃ p ⟨hp, dvd_mul_of_dvd_right hpl 3⟩
  omega

/-- Translation by a positive period would move the corners at log 2 and log 3
to two prime powers with the same scale greater than one. -/
theorem no_positive_period (f : ℝ → ℝ)
    (corners : ∀ t : ℝ, 0 < t →
      (DifferentiableAt ℝ f t ↔ ∀ n : ℕ, IsPrimePow n → t ≠ Real.log n))
    {T : ℝ} (hT : 0 < T) : ¬ Function.Periodic f T := by
  intro per
  have transfer (p : ℕ) (hp : Nat.Prime p) :
      ∃ n : ℕ, IsPrimePow n ∧ (n : ℝ) = p * Real.exp T := by
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have logpos := Real.log_pos hp1
    have bad : ¬ DifferentiableAt ℝ f (Real.log p) := by
      intro h
      exact (corners _ logpos).mp h p hp.isPrimePow rfl
    have bad' : ¬ DifferentiableAt ℝ f (Real.log p + T) := by
      intro h
      have hd := h.comp (Real.log p) ((differentiableAt_id (𝕜 := ℝ)).add_const T)
      apply bad
      convert hd using 1
      funext x
      exact (per x).symm
    rw [corners _ (by linarith)] at bad'
    push Not at bad'
    obtain ⟨n, hn, he⟩ := bad'
    refine ⟨n, hn, ?_⟩
    have nh : 0 < (n : ℝ) := by
      have hn0 : n ≠ 0 := fun e => not_isPrimePow_zero (e ▸ hn)
      exact_mod_cast Nat.pos_of_ne_zero hn0
    have eq := congrArg Real.exp he
    simpa [Real.exp_add, Real.exp_log nh, Real.exp_log (zero_lt_one.trans hp1)]
      using eq.symm
  obtain ⟨m, hm, eqm⟩ := transfer 2 Nat.prime_two
  obtain ⟨n, hn, eqn⟩ := transfer 3 Nat.prime_three
  norm_num at eqm eqn
  have rel : 3 * m = 2 * n := by
    exact_mod_cast (show (3 : ℝ)*m=2*n by linarith)
  let l := n - m
  have hm' : m = 2 * l := by
    dsimp [l]
    omega
  have hn' : n = 3 * l := by
    dsimp [l]
    omega
  have small := two_three_scale l (hm' ▸ hm) (hn' ▸ hn)
  have big : 1 < Real.exp T := Real.one_lt_exp_iff.mpr hT
  have mlarge : 2 < (m : ℝ) := by linarith
  have : 2 < m := by exact_mod_cast mlarge
  omega

/-- A real cosine mixture on an arbitrary index type. -/
def trace {ι : Type*} (w γ : ι → ℝ) (s : ℝ) : ℝ :=
  ∑' i, w i * Real.cos (γ i * s)

/-- Saturation at either sign would give a common period of twice the lag. -/
theorem abs_trace_lt_mass {ι : Type*} {w γ : ι → ℝ}
    (hs : Summable w) (hp : ∀ i, 0 < w i)
    (aper : ∀ T : ℝ, 0 < T → ¬ Function.Periodic (trace w γ) T)
    {s : ℝ} (hne : s ≠ 0) : |trace w γ s| < ∑' i, w i := by
  let a : ι → ℝ := fun i => w i * Real.cos (γ i * s)
  have ha : Summable a := hs.of_norm_bounded (fun i => by
    rw [Real.norm_eq_abs, show a i = w i * Real.cos (γ i * s) from rfl,
      abs_mul, abs_of_pos (hp i)]
    exact mul_le_of_le_one_right (hp i).le (Real.abs_cos_le_one _))
  have lo (i : ι) : 0 ≤ w i + a i := by
    dsimp [a]
    nlinarith [mul_nonneg (hp i).le (show 0 ≤ 1 + Real.cos (γ i * s) by linarith [Real.neg_one_le_cos (γ i * s)])]
  have hi (i : ι) : 0 ≤ w i - a i := by
    dsimp [a]
    nlinarith [mul_le_of_le_one_right (hp i).le (Real.cos_le_one (γ i * s))]
  have none (h : ∀ i, Real.cos (γ i * s) ^ 2 = 1) : False := by
    have hper : Function.Periodic (trace w γ) (2 * s) := by
      intro t
      unfold trace
      apply tsum_congr
      intro i
      have hc : Real.cos (γ i * (2 * s)) = 1 := by
        rw [show γ i * (2 * s) = 2 * (γ i * s) by ring, Real.cos_two_mul, h i]
        norm_num
      have hn : Real.sin (γ i * (2 * s)) = 0 := by
        have hsc := Real.sin_sq_add_cos_sq (γ i * (2 * s))
        rw [hc] at hsc
        nlinarith [sq_nonneg (Real.sin (γ i * (2 * s)))]
      rw [mul_add, Real.cos_add, hc, hn]
      ring
    rcases lt_or_gt_of_ne hne with neg | pos
    · exact aper _ (by linarith : 0 < -(2 * s)) hper.neg
    · exact aper _ (by linarith : 0 < 2 * s) hper
  change |∑' i, a i| < _
  apply abs_lt.mpr
  constructor
  · by_contra! h
    apply none
    intro i
    have h0 := (hs.add ha).le_tsum i (fun j _ => lo j)
    change w i + a i ≤ ∑' j, (w j + a j) at h0
    rw [hs.tsum_add ha] at h0
    have v : w i * (1 + Real.cos (γ i * s)) = 0 := by
      have he : w i + a i=0 := le_antisymm (by linarith) (lo i)
      dsimp [a] at he
      linarith
    have z := (mul_eq_zero.mp v).resolve_left (hp i).ne'
    have : Real.cos (γ i * s) = -1 := by linarith
    rw [this]
    norm_num
  · by_contra! h
    apply none
    intro i
    have h0 := (hs.sub ha).le_tsum i (fun j _ => hi j)
    change w i - a i ≤ ∑' j, (w j - a j) at h0
    rw [hs.tsum_sub ha] at h0
    have v : w i * (1 - Real.cos (γ i * s)) = 0 := by
      have he : w i - a i=0 := le_antisymm (by linarith) (hi i)
      dsimp [a] at he
      linarith
    have z := (mul_eq_zero.mp v).resolve_left (hp i).ne'
    have : Real.cos (γ i * s) = 1 := by linarith
    rw [this]
    norm_num

/-- A positive-width actual trace has exactly the zero translation as a period. -/
theorem actualTrace_periodic_iff {η T : ℝ} (hη : 0 < η) :
    Function.Periodic (actualTrace η) T ↔ T = 0 := by
  have noPeriod {P : ℝ} (hP : 0 < P) : ¬ Function.Periodic (actualTrace η) P :=
    no_positive_period (actualTrace η)
      (fun _ ht => (ActualPoissonPrimePowers.classify hη).2.1 ht) hP
  constructor
  · intro hp
    rcases lt_trichotomy T 0 with ht | rfl | ht
    · exact (noPeriod (neg_pos.mpr ht) hp.neg).elim
    · rfl
    · exact (noPeriod ht hp).elim
  · rintro rfl t
    rw [add_zero]

/-- Unnormalized spectral weight for each zero occurrence at Poisson width `η`. -/
def actualWeight (η : ℝ) (i : ℕ) : ℝ :=
  1 / (η ^ 2 + actualFrequency i ^ 2)

/-- Each actual spectral weight is positive at positive Poisson width. -/
theorem actualWeight_pos {η : ℝ} (hη : 0 < η) (i : ℕ) :
    0 < actualWeight η i := by
  unfold actualWeight
  positivity

/-- At positive Poisson width the actual spectral weights have finite total mass. -/
theorem actualWeight_summable {η : ℝ} (hη : 0 < η) :
    Summable (actualWeight η) := by
  have hBase : Summable (baseWeight actualFrequency) :=
    actualBase_summable fun t => Complex.hasSum_ofReal.mp
      (ActualKernelGlobalStrictPositivity.actual_cosine_hasSum _root_.riemannHypothesis t)
  let C : ℝ := max 1 (1 / (4 * η ^ 2))
  have hC : 1 ≤ C := le_max_left _ _
  have hCη : 1 / 4 ≤ C * η ^ 2 := by
    have hc : 1 / (4 * η ^ 2) ≤ C := le_max_right _ _
    have h := (div_le_iff₀ (show 0 < 4 * η ^ 2 by positivity)).mp hc
    linarith
  apply (hBase.mul_left C).of_nonneg_of_le (fun i => (actualWeight_pos hη i).le)
  intro i
  unfold actualWeight baseWeight
  rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    1 * (1 / 4 + actualFrequency i ^ 2) ≤
        C * η ^ 2 + C * actualFrequency i ^ 2 := by
      rw [one_mul]
      exact add_le_add hCη (le_mul_of_one_le_left (sq_nonneg _) hC)
    _ = C * (η ^ 2 + actualFrequency i ^ 2) := by ring

private theorem actualTrace_zero (η : ℝ) :
    actualTrace η 0 = ∑' i, actualWeight η i := by
  simp only [actualTrace, actualWeight, actualFrequency, mul_zero, Real.cos_zero, mul_one]

/-- The actual trace normalized by its value at lag zero is the cosine average
with the normalized spectral weights on the same occurrence enumeration. -/
theorem actualTrace_normalized_eq_spectral (η s : ℝ) :
    actualTrace η s / actualTrace η 0 =
      ∑' i : ℕ, (actualWeight η i / (∑' j : ℕ, actualWeight η j)) *
        Real.cos (actualFrequency i * s) := by
  rw [actualTrace_zero, actualTrace, ← tsum_div_const]
  apply tsum_congr
  intro i
  change actualWeight η i * Real.cos (actualFrequency i * s) / (∑' j, actualWeight η j) = _
  ring

/-- At positive width the actual normalized visibility lies strictly between
minus one and one at every nonzero lag. -/
theorem actualTrace_strict_visibility {η s : ℝ} (hη : 0 < η) (hs : s ≠ 0) :
    |actualTrace η s / actualTrace η 0| < 1 := by
  have hsum := actualWeight_summable hη
  have hp := actualWeight_pos hη
  have hmass : 0 < actualTrace η 0 := by
    rw [actualTrace_zero]
    exact (hp 0).trans_le (hsum.le_tsum 0 (fun i _ => (hp i).le))
  have hbound : |actualTrace η s| < actualTrace η 0 := by
    rw [actualTrace_zero]
    exact abs_trace_lt_mass hsum hp
      (fun T hT hper => hT.ne' ((actualTrace_periodic_iff hη).mp hper)) hs
  rw [abs_div, abs_of_pos hmass, div_lt_iff₀ hmass, one_mul]
  exact hbound

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
