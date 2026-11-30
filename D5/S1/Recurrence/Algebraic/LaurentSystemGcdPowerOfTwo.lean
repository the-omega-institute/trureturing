/- GID: D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo
   generality: I
   mirror-B: D5/B/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo
   mirror-E: none(waiver:rational-recurrence-proof)
   anchors: []
   utility: none
   digest: Forward coupled recurrences and gcd in Svinin's integer example. -/

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The offset-zero forward rational orbit in Svinin, arXiv:2611.02309v1, §6. -/

set_option autoImplicit false

namespace LaurentSystemGcdPowerOfTwo

/-- The positive rational solutions of (0.2) with Svinin's Section 6 initial data. -/
def IsSourcePair (x y : ℕ → ℚ) : Prop :=
  x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 2 ∧
  y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 3 ∧
  (∀ n : ℕ, 0 < x n ∧ 0 < y n) ∧
  (∀ n : ℕ,
    x n * y (n + 3) = 4 * x (n + 1) * y (n + 2) + 2 * x (n + 2) * y (n + 1)) ∧
  (∀ n : ℕ,
    y n * x (n + 3) = 4 * y (n + 1) * x (n + 2) + y (n + 2) * x (n + 1))

/-- Natural gcd of the reduced numerators. -/
def g (x y : ℕ → ℚ) (n : ℕ) : ℕ :=
  Nat.gcd (x n).num.natAbs (y n).num.natAbs

/-- The forward existence, integrality and gcd assertion for the Section 6 data. -/
def claim : Prop :=
  (∃ (x : ℕ → ℚ) (y : ℕ → ℚ), IsSourcePair x y) ∧
  ∀ (x : ℕ → ℚ) (y : ℕ → ℚ), IsSourcePair x y →
    (∀ n : ℕ, (x n).den = 1 ∧ (y n).den = 1) ∧
    ∃ ε : ℕ → ℕ,
      (∀ n : ℕ, g x y n = 2 ^ ε n) ∧
      (∀ n : ℕ, ε n ≤ ε (n + 1))

private def nextPair (a b c : ℚ × ℚ) : ℚ × ℚ :=
  ((4 * b.2 * c.1 + c.2 * b.1) / a.2, (4 * b.1 * c.2 + 2 * c.1 * b.2) / a.1)

private def pair : ℕ → ℚ × ℚ
  | 0 => (1, 1)
  | 1 => (1, 1)
  | 2 => (2, 3)
  | n + 3 => nextPair (pair n) (pair (n + 1)) (pair (n + 2))

private theorem pair_pos (n : ℕ) : 0 < (pair n).1 ∧ 0 < (pair n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [pair]
    | n + 3 =>
      obtain ⟨ha, ha'⟩ := ih n (by omega)
      obtain ⟨hb, hb'⟩ := ih (n + 1) (by omega)
      obtain ⟨hc, hc'⟩ := ih (n + 2) (by omega)
      rw [pair]
      dsimp [nextPair]
      exact ⟨by positivity, by positivity⟩

private theorem source_exists : ∃ x y : ℕ → ℚ, IsSourcePair x y := by
  refine ⟨fun n => (pair n).1, fun n => (pair n).2, rfl, rfl, rfl, rfl, rfl, rfl,
    pair_pos, ?_, ?_⟩
  · intro n
    change (pair n).1 * (pair (n + 3)).2 = _
    rw [pair]
    exact mul_div_cancel₀ _ (pair_pos n).1.ne'
  · intro n
    change (pair n).2 * (pair (n + 3)).1 = _
    rw [pair]
    exact mul_div_cancel₀ _ (pair_pos n).2.ne'

private def ratio (x y : ℕ → ℚ) (n : ℕ) : ℚ :=
  x n * y (n + 1) / (y n * x (n + 1))

private def step (v w : ℚ) : ℚ := (4 * w + 2) / (v * w * (w + 4))

private theorem step_pos {v w : ℚ} (hv : 0 < v) (hw : 0 < w) : 0 < step v w := by
  dsimp [step]
  positivity

private theorem ratio_pos {x y : ℕ → ℚ} (h : IsSourcePair x y) (n : ℕ) :
    0 < ratio x y n := by
  have := (h.2.2.2.2.2.2.1 n).1
  have := (h.2.2.2.2.2.2.1 n).2
  have := (h.2.2.2.2.2.2.1 (n + 1)).1
  have := (h.2.2.2.2.2.2.1 (n + 1)).2
  dsimp [ratio]
  positivity

private theorem ratio_initial {x y : ℕ → ℚ} (h : IsSourcePair x y) :
    ratio x y 0 = 1 ∧ ratio x y 1 = 3 / 2 := by
  obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2, -⟩ := h
  norm_num [ratio, hx0, hx1, hx2, hy0, hy1, hy2]

private theorem ratio_step {x y : ℕ → ℚ} (h : IsSourcePair x y) (n : ℕ) :
    ratio x y (n + 2) = step (ratio x y n) (ratio x y (n + 1)) := by
  obtain ⟨-, -, -, -, -, -, hp, hy, hx⟩ := h
  obtain ⟨ha, ha'⟩ := hp n
  obtain ⟨hb, hb'⟩ := hp (n + 1)
  obtain ⟨hc, hc'⟩ := hp (n + 2)
  obtain ⟨hd, hd'⟩ := hp (n + 3)
  have hxd : x (n + 3) = (4 * y (n + 1) * x (n + 2) + y (n + 2) * x (n + 1)) / y n := by
    apply (eq_div_iff ha'.ne').2
    rw [mul_comm (x (n + 3))]
    exact hx n
  have hyd : y (n + 3) = (4 * x (n + 1) * y (n + 2) + 2 * x (n + 2) * y (n + 1)) / x n := by
    apply (eq_div_iff ha.ne').2
    rw [mul_comm (y (n + 3))]
    exact hy n
  unfold ratio step
  simp only [show n + 1 + 1 = n + 2 by omega, show n + 2 + 1 = n + 3 by omega]
  rw [hxd, hyd]
  field_simp (disch := positivity)
  <;> ring

private def invariant (v w : ℚ) : ℚ :=
  4 / v + 4 / w + 4 * v + 4 * w + 2 / (v * w) + v * w

private theorem invariant_step {v w : ℚ} (hv : 0 < v) (hw : 0 < w) :
    invariant w (step v w) = invariant v w := by
  unfold invariant step
  field_simp (disch := positivity)
  <;> ring

private theorem ratio_invariant {x y : ℕ → ℚ} (h : IsSourcePair x y) (n : ℕ) :
    invariant (ratio x y n) (ratio x y (n + 1)) = 39 / 2 := by
  induction n with
  | zero =>
    obtain ⟨h0, h1⟩ := ratio_initial h
    norm_num [h0, h1, invariant]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, ratio_step h,
      invariant_step (ratio_pos h n) (ratio_pos h (n + 1)), ih]

private def scalarRatio (z : ℕ → ℚ) (n : ℕ) : ℚ :=
  z n * z (n + 3) / (z (n + 1) * z (n + 2))

private theorem scalar_ratios {x y : ℕ → ℚ} (h : IsSourcePair x y) (n : ℕ) :
    scalarRatio x n = ratio x y n * (4 + ratio x y (n + 1)) ∧
    scalarRatio y n = (4 + 2 / ratio x y (n + 1)) / ratio x y n := by
  obtain ⟨-, -, -, -, -, -, hp, hy, hx⟩ := h
  obtain ⟨ha, ha'⟩ := hp n
  obtain ⟨hb, hb'⟩ := hp (n + 1)
  obtain ⟨hc, hc'⟩ := hp (n + 2)
  have hxd : x (n + 3) = (4 * y (n + 1) * x (n + 2) + y (n + 2) * x (n + 1)) / y n := by
    apply (eq_div_iff ha'.ne').2
    rw [mul_comm (x (n + 3))]
    exact hx n
  have hyd : y (n + 3) = (4 * x (n + 1) * y (n + 2) + 2 * x (n + 2) * y (n + 1)) / x n := by
    apply (eq_div_iff ha.ne').2
    rw [mul_comm (y (n + 3))]
    exact hy n
  constructor
  · unfold scalarRatio ratio
    simp only [show n + 1 + 1 = n + 2 by omega]
    rw [hxd]
    field_simp (disch := positivity)
    <;> ring
  · unfold scalarRatio ratio
    simp only [show n + 1 + 1 = n + 2 by omega]
    rw [hyd]
    field_simp (disch := positivity)
    <;> ring

private theorem scalar_step {v w : ℚ} (hv : 0 < v) (hw : 0 < w) :
    let t := step v w
    let s := step w t
    v * (4 + w) * (w * (4 + t)) * (t * (4 + s)) =
        48 + 2 * invariant v w + 14 * (w * (4 + t)) ∧
    ((4 + 2 / w) / v) * ((4 + 2 / t) / w) * ((4 + 2 / s) / t) =
        48 + 2 * invariant v w + 14 * ((4 + 2 / t) / w) := by
  dsimp
  constructor <;> unfold step invariant <;> field_simp (disch := positivity) <;> ring

private theorem somos_of_scalarRatio {z : ℕ → ℚ} (hp : ∀ n, 0 < z n) (n : ℕ)
    (h : scalarRatio z n * scalarRatio z (n + 1) * scalarRatio z (n + 2) =
      87 + 14 * scalarRatio z (n + 1)) :
    z n * z (n + 5) = 87 * z (n + 2) * z (n + 3) + 14 * z (n + 1) * z (n + 4) := by
  have h1 := (hp (n + 1)).ne'
  have h2 := (hp (n + 2)).ne'
  have h3 := (hp (n + 3)).ne'
  have h4 := (hp (n + 4)).ne'
  have he :
      scalarRatio z n * scalarRatio z (n + 1) * scalarRatio z (n + 2) =
        z n * z (n + 5) / (z (n + 2) * z (n + 3)) := by
    unfold scalarRatio
    simp only [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 3 = n + 4 by omega, show n + 2 + 3 = n + 5 by omega]
    field_simp (disch := positivity)
    <;> ring
  rw [he] at h
  unfold scalarRatio at h
  simp only [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    show n + 1 + 3 = n + 4 by omega] at h
  have hm := (div_eq_iff (mul_ne_zero h2 h3)).1 h
  rw [hm]
  field_simp (disch := positivity)
  <;> ring

/-- Both components satisfy the scalar Somos-5 recurrence with coefficients 14 and 87. -/
private theorem source_somos {x y : ℕ → ℚ} (h : IsSourcePair x y) (n : ℕ) :
    (x n * x (n + 5) = 87 * x (n + 2) * x (n + 3) + 14 * x (n + 1) * x (n + 4)) ∧
    (y n * y (n + 5) = 87 * y (n + 2) * y (n + 3) + 14 * y (n + 1) * y (n + 4)) := by
  have hp := h.2.2.2.2.2.2.1
  have hs := scalar_step (ratio_pos h n) (ratio_pos h (n + 1))
  dsimp only at hs
  have hn := ratio_step h (n + 1)
  change ratio x y (n + 3) = step (ratio x y (n + 1)) (ratio x y (n + 2)) at hn
  rw [ratio_invariant h n, ← ratio_step h n, ← hn] at hs
  norm_num at hs
  constructor
  · apply somos_of_scalarRatio (fun k => (hp k).1) n
    simpa only [(scalar_ratios h n).1, (scalar_ratios h (n + 1)).1,
      (scalar_ratios h (n + 2)).1] using hs.1
  · apply somos_of_scalarRatio (fun k => (hp k).2) n
    simpa only [(scalar_ratios h n).2, (scalar_ratios h (n + 1)).2,
      (scalar_ratios h (n + 2)).2] using hs.2

private def honeSwartJ (a b c d e : ℚ) : ℚ :=
  d * a / (c * b) + e * b / (d * c) +
    14 * (c * b / (d * a) + d * c / (e * b)) + 87 * c ^ 2 / (e * a)

private theorem source_initial_invariants {x y : ℕ → ℚ} (h : IsSourcePair x y) :
    (x 3 = 11 ∧ x 4 = 164 ∧ y 3 = 16 ∧ y 4 = 194) ∧
    (honeSwartJ (x 0) (x 1) (x 2) (x 3) (x 4) = 39 / 2 ∧
     honeSwartJ (y 0) (y 1) (y 2) (y 3) (y 4) = 39 / 2) := by
  obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2, -, hy, hx⟩ := h
  have hx3 := hx 0
  have hy3 := hy 0
  norm_num [hx0, hx1, hx2, hy0, hy1, hy2] at hx3 hy3
  have hx4 := hx 1
  have hy4 := hy 1
  norm_num [hx1, hx2, hx3, hy1, hy2, hy3] at hx4 hy4
  norm_num [honeSwartJ, hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4]

end LaurentSystemGcdPowerOfTwo
