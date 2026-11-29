/- GID: D5/S3/QuantumBounds/Designs/YangQubitHellinger/Scalar
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/YangQubitHellinger/Scalar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound finite squared Hellinger distance using four weighted moments. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace D5.S3.QuantumBounds.Designs.YangQubitHellinger

theorem sqrt_lower (u : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    u + u ^ 2 / 4 ≤ 2 * (1 - Real.sqrt (1 - u)) := by
  let s := Real.sqrt (1 - u)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ^ 2 = 1 - u := Real.sq_sqrt (sub_nonneg.mpr hu₁)
  have hs₁ : s ≤ 1 := by nlinarith
  have heq : u = 1 - s ^ 2 := by linarith
  change u + u ^ 2 / 4 ≤ 2 * (1 - s)
  rw [heq]
  have hfactor : 2 * (1 - s) - ((1 - s ^ 2) + (1 - s ^ 2) ^ 2 / 4) =
      (1 - s) ^ 3 * (s + 3) / 4 := by ring
  apply sub_nonneg.mp
  rw [hfactor]
  positivity

theorem reciprocal_lower (v : ℝ) (hv₀ : -1 < v) (hv₁ : v ≤ 1) :
    1 - v + v ^ 2 / 2 ≤ 1 / (1 + v) := by
  have ha : 0 < 1 + v := by linarith
  apply (le_div_iff₀ ha).mpr
  have hfactor : 1 - (1 - v + v ^ 2 / 2) * (1 + v) = v ^ 2 * (1 - v) / 2 := by
    ring
  apply sub_nonneg.mp
  rw [hfactor]
  positivity

theorem pointwise_lower (A B : ℝ) (hp : 0 ≤ A + B) (hq : 0 ≤ A - B)
    (ha₂ : A ≤ 2) :
    B ^ 2 * (1 - (A - 1) + (A - 1) ^ 2 / 2) + B ^ 4 / 32 ≤
      (Real.sqrt (A + B) - Real.sqrt (A - B)) ^ 2 := by
  have ha₀ : 0 ≤ A := by linarith
  rcases ha₀.eq_or_lt with ha | ha
  · have hb : B = 0 := by linarith
    simp [← ha, hb]
  have hprod : (A + B) * (A - B) = A ^ 2 - B ^ 2 := by ring
  have hbsq : B ^ 2 ≤ A ^ 2 := by nlinarith only [mul_nonneg hp hq, hprod]
  have hA2 : 0 < A ^ 2 := by positivity
  have hre : 0 ≤ 1 - B ^ 2 / A ^ 2 :=
    sub_nonneg.mpr ((div_le_one hA2).mpr hbsq)
  have hrad : A ^ 2 - B ^ 2 = A ^ 2 * (1 - B ^ 2 / A ^ 2) := by
    field_simp
  have hsqrt : Real.sqrt (A ^ 2 - B ^ 2) =
      A * Real.sqrt (1 - B ^ 2 / A ^ 2) := by
    rw [hrad, Real.sqrt_mul hA2.le, Real.sqrt_sq ha.le]
  have hvalue : (Real.sqrt (A + B) - Real.sqrt (A - B)) ^ 2 =
      A * (2 * (1 - Real.sqrt (1 - B ^ 2 / A ^ 2))) := by
    have hcross := Real.sqrt_mul hp (A - B)
    rw [hprod, hsqrt] at hcross
    rw [sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq, mul_assoc, ← hcross]
    ring
  have hquad : B ^ 2 * (1 - (A - 1) + (A - 1) ^ 2 / 2) ≤ B ^ 2 / A := by
    have hrec := reciprocal_lower (A - 1) (by linarith) (by linarith)
    have hnorm : 1 + (A - 1) = A := by ring
    rw [hnorm] at hrec
    convert mul_le_mul_of_nonneg_left hrec (sq_nonneg B) using 1; ring
  have hquart : B ^ 4 / 32 ≤ B ^ 4 / (4 * A ^ 3) := by
    have hden : 4 * A ^ 3 ≤ 32 := by
      have hpow : A ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ ha.le ha₂ 3
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  calc
    _ ≤ B ^ 2 / A + B ^ 4 / (4 * A ^ 3) := add_le_add hquad hquart
    _ = A * (B ^ 2 / A ^ 2 + (B ^ 2 / A ^ 2) ^ 2 / 4) := by
      field_simp
    _ ≤ A * (2 * (1 - Real.sqrt (1 - B ^ 2 / A ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (sqrt_lower _ (div_nonneg (sq_nonneg _) hA2.le) (sub_nonneg.mp hre)) ha.le
    _ = _ := hvalue.symm

/-- The unhalved squared Hellinger distance of finite real masses, as in Eq. (50). -/
noncomputable def hellingerSq {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2

theorem weighted_lower {ι : Type*} [Fintype ι]
    (w A B : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 ≤ A i + B i) (hq : ∀ i, 0 ≤ A i - B i) (ha : ∀ i, A i ≤ 2) :
    (∑ i, w i * (B i ^ 2 * (1 - (A i - 1) + (A i - 1) ^ 2 / 2) + B i ^ 4 / 32)) ≤
      hellingerSq (fun i => w i * (A i + B i)) (fun i => w i * (A i - B i)) := by
  unfold hellingerSq
  apply Finset.sum_le_sum
  intro i _
  rw [Real.sqrt_mul (hw i), Real.sqrt_mul (hw i), ← mul_sub, mul_pow, Real.sq_sqrt (hw i)]
  exact mul_le_mul_of_nonneg_left (pointwise_lower _ _ (hp i) (hq i) (ha i)) (hw i)

theorem lower_of_moments {ι : Type*} [Fintype ι] (ε : ℝ)
    (w v B : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 ≤ 1 + v i + B i) (hq : ∀ i, 0 ≤ 1 + v i - B i)
    (ha : ∀ i, 1 + v i ≤ 2)
    (h₂ : ∑ i, w i * B i ^ 2 = ε / 3)
    (h₃ : ∑ i, w i * B i ^ 2 * v i = 0)
    (h₂₂ : ∑ i, w i * B i ^ 2 * v i ^ 2 = ε * (1 - ε) / 15)
    (h₄ : ∑ i, w i * B i ^ 4 = ε ^ 2 / 5) :
    ε * (176 - 13 * ε) / 480 ≤
      hellingerSq (fun i => w i * (1 + v i + B i)) (fun i => w i * (1 + v i - B i)) := by
  have h := weighted_lower w (fun i => 1 + v i) B hw hp hq ha
  refine le_trans (le_of_eq ?_) h
  calc
    _ = ε / 3 - 0 + (ε * (1 - ε) / 15) * (1 / 2) + (ε ^ 2 / 5) * (1 / 32) := by ring
    _ = _ := by
      rw [← h₂, ← h₃, ← h₂₂, ← h₄, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem improved_of_moments {ι : Type*} [Fintype ι] (ε : ℝ) (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (w v B : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 ≤ 1 + v i + B i) (hq : ∀ i, 0 ≤ 1 + v i - B i)
    (ha : ∀ i, 1 + v i ≤ 2)
    (h₂ : ∑ i, w i * B i ^ 2 = ε / 3)
    (h₃ : ∑ i, w i * B i ^ 2 * v i = 0)
    (h₂₂ : ∑ i, w i * B i ^ 2 * v i ^ 2 = ε * (1 - ε) / 15)
    (h₄ : ∑ i, w i * B i ^ 4 = ε ^ 2 / 5) :
    163 / 480 * ε ≤
      hellingerSq (fun i => w i * (1 + v i + B i)) (fun i => w i * (1 + v i - B i)) := by
  refine le_trans ?_ (lower_of_moments ε w v B hw hp hq ha h₂ h₃ h₂₂ h₄)
  nlinarith only [mul_nonneg hε₀ (sub_nonneg.mpr hε₁)]

theorem equal_mass {ι : Type*} [Fintype ι] (p : ι → ℝ) : hellingerSq p p = 0 := by
  simp [hellingerSq]

end D5.S3.QuantumBounds.Designs.YangQubitHellinger
