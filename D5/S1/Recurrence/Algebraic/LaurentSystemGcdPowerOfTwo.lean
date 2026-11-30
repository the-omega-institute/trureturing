/- GID: D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo
   generality: I
   mirror-B: D5/B/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo
   mirror-E: none(waiver:rational-recurrence-proof)
   anchors: []
   utility: none
   digest: Forward coupled recurrences and gcd in Svinin's integer example. -/

import D5.S1.Recurrence.Algebraic.LaurentSystemResidueChart
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The offset-zero forward rational orbit in Svinin, arXiv:2611.02309v1, §6. -/

set_option autoImplicit false

namespace LaurentSystemGcdPowerOfTwo

open ResidueChart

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

private theorem source_initial_terms {x y : ℕ → ℚ} (h : IsSourcePair x y) :
    x 3 = 11 ∧ x 4 = 164 ∧ y 3 = 16 ∧ y 4 = 194 := by
  obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2, -, hy, hx⟩ := h
  have hx3 := hx 0
  have hy3 := hy 0
  norm_num [hx0, hx1, hx2, hy0, hy1, hy2] at hx3 hy3
  have hx4 := hx 1
  have hy4 := hy 1
  norm_num [hx1, hx2, hx3, hy1, hy2, hy3] at hx4 hy4
  exact ⟨hx3, hx4, hy3, hy4⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local notation "val₂" => padicValRat 2

private def FirstEq {K : Type} [CommRing K] (a b : K) (x y : ℕ → K) (n : ℕ) : Prop :=
  x n * y (n + 3) = a * x (n + 1) * y (n + 2) + b * x (n + 2) * y (n + 1)

private def GoodAt {K : Type} [Zero K] (x y : ℕ → K) (k : ℕ) : Prop :=
  (x k = 0 → y k ≠ 0) ∧ (x (k - 1) = 0 → x k ≠ 0) ∧
    (y (k - 1) = 0 → y k ≠ 0)

private theorem good_prefix {K : Type} [Field K] {x y : ℕ → K} {N : ℕ}
    (h2 : (2 : K) ≠ 0) (h14 : (14 : K) ≠ 0)
    (hx0 : x 0 = 1) (hx1 : x 1 = 1) (hx2 : x 2 = 2)
    (hy0 : y 0 = 1) (hy1 : y 1 = 1)
    (hy : ∀ n, n + 3 ≤ N → FirstEq 4 2 x y n)
    (hx : ∀ n, n + 3 ≤ N → FirstEq 4 1 y x n) :
    ∀ k ≤ N, GoodAt x y k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => simp [GoodAt, hx0, hy0]
    | 1 => simp [GoodAt, hx1, hy1]
    | 2 => simp [GoodAt, hx2, hx1, hy1, h2]
    | n + 3 =>
      obtain ⟨hc₁, -, -⟩ := ih (n + 1) (by omega) (by omega)
      obtain ⟨hc₂, ha₂, hb₂⟩ := ih (n + 2) (by omega) (by omega)
      have ex := hx n hk
      have ey := hy n hk
      unfold FirstEq at ex ey
      change (_ → _) ∧ (x (n + 2) = 0 → x (n + 3) ≠ 0) ∧
        (y (n + 2) = 0 → y (n + 3) ≠ 0)
      refine ⟨?_, ?_, ?_⟩
      · intro hxn hyn
        rw [hxn, mul_zero] at ex
        rw [hyn, mul_zero] at ey
        have hP : (14 : K) * (x (n + 1) * y (n + 2)) = 0 := by
          linear_combination 2 * ex - 4 * ey
        have hQ : (14 : K) * (x (n + 2) * y (n + 1)) = 0 := by
          linear_combination ey - 4 * ex
        have hP := (mul_eq_zero.mp hP).resolve_left h14
        have hQ := (mul_eq_zero.mp hQ).resolve_left h14
        by_cases h : x (n + 1) = 0
        · exact ha₂ h ((mul_eq_zero.mp hQ).resolve_right (hc₁ h))
        · have hy₂ := (mul_eq_zero.mp hP).resolve_left h
          have hx₂ : x (n + 2) ≠ 0 := fun he => hc₂ he hy₂
          exact hb₂ ((mul_eq_zero.mp hQ).resolve_left hx₂) hy₂
      · intro h₁ h₂
        rw [h₁, h₂, mul_zero, mul_zero, zero_add] at ex
        simp only [one_mul] at ex
        exact ha₂ ((mul_eq_zero.mp ex.symm).resolve_left (hc₂ h₁)) h₁
      · intro h₁ h₂
        rw [h₁, h₂, mul_zero, mul_zero, zero_add] at ey
        have hne : x (n + 2) ≠ 0 := fun h => hc₂ h h₁
        exact hb₂ ((mul_eq_zero.mp ey.symm).resolve_left (mul_ne_zero h2 hne)) h₁

private theorem cast_num_of_den {q : ℚ} (h : q.den = 1) : (q.num : ℚ) = q := by
  simpa [h] using q.num_div_den

private theorem first_eq_num {x y : ℕ → ℚ} {a b : ℕ} {n : ℕ}
    (hy : FirstEq (a : ℚ) (b : ℚ) x y n)
    (h : ∀ k ≤ n + 3, (x k).den = 1 ∧ (y k).den = 1) :
    FirstEq (a : ℤ) (b : ℤ) (fun k => (x k).num) (fun k => (y k).num) n := by
  unfold FirstEq at hy ⊢
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [cast_num_of_den (h n (by omega)).1,
    cast_num_of_den (h (n + 1) (by omega)).1, cast_num_of_den (h (n + 2) (by omega)).1,
    cast_num_of_den (h (n + 1) (by omega)).2, cast_num_of_den (h (n + 2) (by omega)).2,
    cast_num_of_den (h (n + 3) (by omega)).2]
  exact hy

private theorem FirstEq.map {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
    {a b : K} {x y : ℕ → K} {n : ℕ} (h : FirstEq a b x y n) :
    FirstEq (f a) (f b) (f ∘ x) (f ∘ y) n := by
  simpa only [FirstEq, Function.comp_apply, map_mul, map_add] using congrArg f h

private def red (p : ℕ) (z : ℕ → ℚ) (n : ℕ) : ZMod p := (z n).num

private theorem reduced_eqs {p N : ℕ} {x y : ℕ → ℚ} (hs : IsSourcePair x y)
    (hi : ∀ k ≤ N, (x k).den = 1 ∧ (y k).den = 1) :
    (∀ n, n + 3 ≤ N → FirstEq 4 2 (red p x) (red p y) n) ∧
    (∀ n, n + 3 ≤ N → FirstEq 4 1 (red p y) (red p x) n) := by
  obtain ⟨-, -, -, -, -, -, -, hy, hx⟩ := hs
  constructor
  · intro n hn
    have he := first_eq_num (a := 4) (b := 2) (hy n) (fun k hk => hi k (hk.trans hn))
    simpa [FirstEq, red] using he.map (Int.castRingHom (ZMod p))
  · intro n hn
    have he := first_eq_num (a := 4) (b := 1) (x := y) (y := x) (n := n)
      (by simpa [FirstEq] using hx n) (fun k hk =>
        ⟨(hi k (hk.trans hn)).2, (hi k (hk.trans hn)).1⟩)
    simpa [FirstEq, red] using he.map (Int.castRingHom (ZMod p))

private theorem good_reduced_prefix {p N : ℕ} [Fact (Nat.Prime p)] {x y : ℕ → ℚ}
    (hp2 : p ≠ 2) (hp7 : p ≠ 7) (hs : IsSourcePair x y)
    (hi : ∀ k ≤ N, (x k).den = 1 ∧ (y k).den = 1) :
    ∀ k ≤ N, GoodAt (red p x) (red p y) k := by
  have hp := (Fact.out : Nat.Prime p)
  have hpnd2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.dvd_prime Nat.prime_two).1 h |>.resolve_left hp.ne_one)
  have hpnd7 : ¬ p ∣ 7 := fun h => hp7 ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 h |>.resolve_left hp.ne_one)
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact fun h => hpnd2 ((ZMod.natCast_eq_zero_iff 2 p).1 h)
  have h14 : (14 : ZMod p) ≠ 0 := by
    rw [show (14 : ZMod p) = (2 : ZMod p) * 7 by norm_num]
    refine mul_ne_zero h2 ?_
    exact fun h => hpnd7 ((ZMod.natCast_eq_zero_iff 7 p).1 h)
  obtain ⟨hy, hx⟩ := reduced_eqs hs hi (p := p)
  obtain ⟨hx0, hx1, hx2, hy0, hy1, -, -⟩ := hs
  exact good_prefix h2 h14 (by simp [red, hx0]) (by simp [red, hx1])
    (by norm_num [red, hx2, Rat.num_ofNat]) (by simp [red, hy0]) (by simp [red, hy1]) hy hx

private def xSeven : Fin 36 → ZMod 7 :=
  ![1, 1, 2, 4, 3, 3, 1, 3, 4, 3, 5, 1, 1, 2, 1, 4, 6, 5,
    1, 6, 2, 3, 3, 4, 1, 4, 4, 4, 5, 6, 1, 5, 1, 3, 6, 2]

private def ySeven : Fin 36 → ZMod 7 :=
  ![1, 1, 3, 2, 5, 4, 2, 6, 5, 3, 5, 5, 4, 1, 6, 1, 5, 1,
    1, 6, 3, 5, 5, 3, 2, 1, 5, 4, 5, 2, 4, 6, 6, 6, 5, 6]

/-- Check both equations and both unit conditions on each cyclic index. Addition in
`Fin 36` includes the windows that cross the end of the displayed period. -/
private theorem seven_cycle : ∀ i : Fin 36, xSeven i ≠ 0 ∧ ySeven i ≠ 0 ∧
    xSeven i * ySeven (i + 3) =
      4 * xSeven (i + 1) * ySeven (i + 2) + 2 * xSeven (i + 2) * ySeven (i + 1) ∧
    ySeven i * xSeven (i + 3) =
      4 * ySeven (i + 1) * xSeven (i + 2) + ySeven (i + 2) * xSeven (i + 1) := by
  decide

/-- Uniqueness of each update with unit divisors identifies any integral prefix
with the periodic orbit, starting from the three source pairs. -/
private theorem seven_prefix {N : ℕ} {x y : ℕ → ℚ} (hs : IsSourcePair x y)
    (hi : ∀ k ≤ N, (x k).den = 1 ∧ (y k).den = 1) :
    ∀ k ≤ N, red 7 x k ≠ 0 ∧ red 7 y k ≠ 0 := by
  let X (k : ℕ) := xSeven (Fin.ofNat 36 k)
  let Y (k : ℕ) := ySeven (Fin.ofNat 36 k)
  have hcycle (n : ℕ) : X n ≠ 0 ∧ Y n ≠ 0 ∧ FirstEq 4 2 X Y n ∧ FirstEq 4 1 Y X n := by
    have hAdd (d : ℕ) : Fin.ofNat 36 (n + d) = Fin.ofNat 36 n + Fin.ofNat 36 d := by
      apply Fin.ext
      simp [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod]
    simpa only [FirstEq, X, Y, hAdd, one_mul, show Fin.ofNat 36 1 = 1 from rfl,
      show Fin.ofNat 36 2 = 2 from rfl, show Fin.ofNat 36 3 = 3 from rfl] using seven_cycle (Fin.ofNat 36 n)
  have he (k : ℕ) : k ≤ N → red 7 x k = X k ∧ red 7 y k = Y k := by
    obtain ⟨hy, hx⟩ := reduced_eqs hs hi (p := 7)
    obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2, -⟩ := hs
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      match k with
      | 0 => simp [red, hx0, hy0, X, Y, xSeven, ySeven]
      | 1 =>
        simp only [red, hx1, hy1]
        decide
      | 2 =>
        simp only [red, hx2, hy2]
        decide
      | n + 3 =>
        obtain ⟨ex, ey⟩ := ih n (by omega) (by omega)
        obtain ⟨ex₁, ey₁⟩ := ih (n + 1) (by omega) (by omega)
        obtain ⟨ex₂, ey₂⟩ := ih (n + 2) (by omega) (by omega)
        obtain ⟨Xn, Yn, hY, hX⟩ := hcycle n
        have rx := hx n hk
        have ry := hy n hk
        unfold FirstEq at rx ry hX hY
        rw [ey, ey₁, ex₂, ey₂, ex₁, ← hX] at rx
        rw [ex, ex₁, ey₂, ex₂, ey₁, ← hY] at ry
        letI : Fact (Nat.Prime 7) := ⟨by decide⟩
        exact ⟨mul_left_cancel₀ Yn rx, mul_left_cancel₀ Xn ry⟩
  intro k hk
  rw [(he k hk).1, (he k hk).2]
  exact ⟨(hcycle k).1, (hcycle k).2.1⟩

/-- Three earlier update windows give an integer numerator for the next term
after multiplying it by four of the earlier factors. -/
private theorem cancellation {x y : ℕ → ℚ} {a b d c : ℚ} (k : ℕ)
    (hy₁ : FirstEq a b x y (k + 1)) (hy₂ : FirstEq a b x y (k + 2))
    (hy₃ : FirstEq a b x y (k + 3))
    (hx₀ : FirstEq d c y x k) (hx₁ : FirstEq d c y x (k + 1))
    (hx₂ : FirstEq d c y x (k + 2)) (hn : x (k + 3) ≠ 0) :
    (c * x (k + 1) * x (k + 2) * y (k + 2)) * y (k + 6) =
      c * x (k + 1) *
        (a ^ 2 * x (k + 4) * y (k + 2) * y (k + 4) +
         b * c * y (k + 4) ^ 2 * x (k + 2)) +
      c * b ^ 2 * d * x (k + 2) * y (k + 3) * x (k + 4) * y (k + 2) +
      a * b * x (k + 4) * y (k + 3) *
        (x (k + 4) * y k - d ^ 2 * y (k + 2) * x (k + 2)) := by
  unfold FirstEq at *
  apply mul_left_cancel₀ hn
  linear_combination
    (c * x (k + 1) * x (k + 2) * y (k + 2)) * hy₃ +
    (c * x (k + 1) * a * x (k + 4) * y (k + 2)) * hy₂ +
    (c * x (k + 1) * b * y (k + 4) * x (k + 2)) * hx₂ +
    (c * b * d * x (k + 2) * y (k + 3) * x (k + 4)) * hy₁ -
    (a * b * x (k + 4) ^ 2 * y (k + 3)) * hx₀ -
    (a * b * d * x (k + 4) * y (k + 3) * x (k + 2)) * hx₁

private theorem not_dvd_den_of_mul {p : ℕ} {q : ℚ} {a b : ℤ}
    (hb : (b : ZMod p) ≠ 0) (he : (b : ℚ) * q = a) : ¬ p ∣ q.den := by
  have hb' : b ≠ 0 := fun h => hb (by simp [h])
  have he' : q = Rat.divInt a b := by
    rw [Rat.divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr hb'), mul_comm]
    exact he
  have hd : (q.den : ℤ) ∣ b := by rw [he']; exact Rat.den_dvd a b
  intro hp
  exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).2
    ((Int.natCast_dvd_natCast.2 hp).trans hd))

private theorem not_dvd_next_of_unit {p : ℕ} {x y : ℕ → ℚ} {a b n : ℕ}
    (he : FirstEq (a : ℚ) (b : ℚ) x y n)
    (hi : ∀ k ≤ n + 2, (x k).den = 1 ∧ (y k).den = 1)
    (hx : red p x n ≠ 0) : ¬ p ∣ (y (n + 3)).den := by
  let A : ℤ := (a : ℤ) * (x (n + 1)).num * (y (n + 2)).num +
    (b : ℤ) * (x (n + 2)).num * (y (n + 1)).num
  apply not_dvd_den_of_mul (a := A) hx
  dsimp [A]
  push_cast
  simp only [cast_num_of_den (hi n (by omega)).1, cast_num_of_den (hi (n + 1) (by omega)).1,
    cast_num_of_den (hi (n + 2) (by omega)).1, cast_num_of_den (hi (n + 1) (by omega)).2,
    cast_num_of_den (hi (n + 2) (by omega)).2]
  exact he

private theorem ratioBlock_eq {x y : ℕ → ℚ} (h : IsSourcePair x y) (n i : ℕ) :
    ratioBlock (ratio x y n) (2 * ratio x y (n + 1)) i = ratio x y (n + i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rfl
    | 1 =>
      change 2 * ratio x y (n + 1) / 2 = ratio x y (n + 1)
      ring
    | i + 2 =>
      rw [ratioBlock, ih i (by omega), ih (i + 1) (by omega),
        show n + (i + 2) = (n + i) + 2 by omega, ratio_step h (n + i)]
      rw [Nat.add_assoc]

private def InChart (v : ℕ → ℚ) (n : ℕ) (e : Bool) : Prop :=
  Res (v n) (inputU e) ∧ Res (2 * v (n + 1)) (inputW e)

private theorem source_chart {x y : ℕ → ℚ} (h : IsSourcePair x y) {n : ℕ} {e : Bool}
    (he : InChart (ratio x y) n e) :
    InChart (ratio x y) (n + 5) (!e) ∧
    (∀ i : Fin 5, val₂ (ratio x y (n + i)) = ratioVals e i) ∧
    (∀ i : Fin 6, val₂ (4 + ratio x y (n + i)) = shiftVals e i) := by
  have hn := ratio_pos h (n + 1)
  obtain ⟨hv5, hv6, hval, hshift⟩ := chart_transition e (ratio_pos h n)
    (show 0 < 2 * ratio x y (n + 1) by positivity) he.1 he.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [ratioBlock_eq h n 5] using hv5
  · simpa only [ratioBlock_eq h n 6] using hv6
  · intro i
    simpa only [ratioBlock_eq h n i] using hval i
  · intro i
    simpa only [ratioBlock_eq h n i] using hshift i

private theorem source_charts {x y : ℕ → ℚ} (h : IsSourcePair x y) (q : ℕ) :
    InChart (ratio x y) (10 * q) true ∧ InChart (ratio x y) (10 * q + 5) false := by
  have he : InChart (ratio x y) (10 * q) true := by
    induction q with
    | zero =>
      obtain ⟨h0, h1⟩ := ratio_initial h
      change Res (ratio x y 0) 1 ∧ Res (2 * ratio x y 1) 3
      rw [h0, h1, show (2 : ℚ) * (3 / 2) = 3 by norm_num]
      exact ⟨⟨1, 1, by norm_num, by decide, by decide⟩,
        ⟨3, 1, by norm_num, by decide, by decide⟩⟩
    | succ q ih =>
      have ho := (source_chart h ih).1
      have he : InChart (ratio x y) (10 * q + 5 + 5) true := (source_chart h ho).1
      simpa only [show 10 * q + 5 + 5 = 10 * (q + 1) by omega] using he
  exact ⟨he, (source_chart h he).1⟩

private def sAt (i : ℕ) : ℤ :=
  (![0, -1, 5, -5, 2, 0, -1, 4, -4, 2] : Fin 10 → ℤ) (Fin.ofNat 10 i)

private def tAt (i : ℕ) : ℤ :=
  (![-1, 1, 0, -1, 2, -1, 1, 0, -1, 2] : Fin 10 → ℤ) (Fin.ofNat 10 i)

private theorem periodic_vals {x y : ℕ → ℚ} (h : IsSourcePair x y) (q i : ℕ) (hi : i < 10) :
    val₂ (ratio x y (10 * q + i)) = sAt i ∧
    val₂ (ratio x y (10 * q + i)) + val₂ (4 + ratio x y (10 * q + i + 1)) = tAt i := by
  obtain ⟨he, ho⟩ := source_charts h q
  obtain ⟨-, se, te⟩ := source_chart h he
  obtain ⟨-, so, hoShift⟩ := source_chart h ho
  have he' (j : Fin 5) :
      val₂ (ratio x y (10 * q + j)) + val₂ (4 + ratio x y (10 * q + j + 1)) =
        tAt j := by
    rw [se j, Nat.add_assoc, te ⟨j + 1, by have := j.isLt; omega⟩]
    fin_cases j <;> rfl
  have ho' (j : Fin 5) :
      val₂ (ratio x y (10 * q + 5 + j)) + val₂ (4 + ratio x y (10 * q + 5 + j + 1)) =
        tAt (5 + j) := by
    rw [so j, Nat.add_assoc, hoShift ⟨j + 1, by have := j.isLt; omega⟩]
    fin_cases j <;> rfl
  interval_cases i
  · exact ⟨se 0, he' 0⟩
  · exact ⟨se 1, he' 1⟩
  · exact ⟨se 2, he' 2⟩
  · exact ⟨se 3, he' 3⟩
  · exact ⟨se 4, he' 4⟩
  · exact ⟨so 0, ho' 0⟩
  · have ha := so 1
    have hb := ho' 1
    change val₂ (ratio x y (10 * q + 5 + 1)) = sAt 6 at ha
    change val₂ (ratio x y (10 * q + 5 + 1)) +
      val₂ (4 + ratio x y (10 * q + 5 + 1 + 1)) = tAt 6 at hb
    rw [show 10 * q + 5 + 1 = 10 * q + 6 by omega] at ha hb
    exact ⟨ha, hb⟩
  · have ha := so 2
    have hb := ho' 2
    change val₂ (ratio x y (10 * q + 5 + 2)) = sAt 7 at ha
    change val₂ (ratio x y (10 * q + 5 + 2)) +
      val₂ (4 + ratio x y (10 * q + 5 + 2 + 1)) = tAt 7 at hb
    rw [show 10 * q + 5 + 2 = 10 * q + 7 by omega] at ha hb
    exact ⟨ha, hb⟩
  · have ha := so 3
    have hb := ho' 3
    change val₂ (ratio x y (10 * q + 5 + 3)) = sAt 8 at ha
    change val₂ (ratio x y (10 * q + 5 + 3)) +
      val₂ (4 + ratio x y (10 * q + 5 + 3 + 1)) = tAt 8 at hb
    rw [show 10 * q + 5 + 3 = 10 * q + 8 by omega] at ha hb
    exact ⟨ha, hb⟩
  · have ha := so 4
    have hb := ho' 4
    change val₂ (ratio x y (10 * q + 5 + 4)) = sAt 9 at ha
    change val₂ (ratio x y (10 * q + 5 + 4)) +
      val₂ (4 + ratio x y (10 * q + 5 + 4 + 1)) = tAt 9 at hb
    rw [show 10 * q + 5 + 4 = 10 * q + 9 by omega] at ha hb
    exact ⟨ha, hb⟩

private theorem valuation_recurrences {x y : ℕ → ℚ} (h : IsSourcePair x y) (n : ℕ) :
    (val₂ (x (n + 3)) = val₂ (x (n + 2)) + val₂ (x (n + 1)) - val₂ (x n) + tAt n) ∧
    (val₂ (y (n + 1)) - val₂ (x (n + 1)) =
      val₂ (y n) - val₂ (x n) + sAt n) := by
  have he : 10 * (n / 10) + n % 10 = n := by omega
  have hs := periodic_vals h (n / 10) (n % 10) (Nat.mod_lt _ (by decide))
  rw [he] at hs
  have hs' : sAt (n % 10) = sAt n := by
    unfold sAt
    congr 1
    apply Fin.ext
    simp [Fin.coe_ofNat_eq_mod]
  have ht' : tAt (n % 10) = tAt n := by
    unfold tAt
    congr 1
    apply Fin.ext
    simp [Fin.coe_ofNat_eq_mod]
  rw [hs', ht'] at hs
  have hp := h.2.2.2.2.2.2.1
  have hxn := (hp n).1.ne'
  have hyn := (hp n).2.ne'
  have hx₁ := (hp (n + 1)).1.ne'
  have hy₁ := (hp (n + 1)).2.ne'
  have hx₂ := (hp (n + 2)).1.ne'
  have hx₃ := (hp (n + 3)).1.ne'
  have hr₀ := ratio_pos h n
  have hr₁ := ratio_pos h (n + 1)
  have hshift : 0 < 4 + ratio x y (n + 1) := by positivity
  have hx := congrArg (padicValRat 2) (scalar_ratios h n).1
  unfold scalarRatio at hx
  rw [padicValRat.div (mul_ne_zero hxn hx₃) (mul_ne_zero hx₁ hx₂),
    padicValRat.mul hxn hx₃, padicValRat.mul hx₁ hx₂, padicValRat.mul hr₀.ne' hshift.ne',
    hs.2] at hx
  have hy := hs.1
  unfold ratio at hy
  rw [padicValRat.div (mul_ne_zero hxn hy₁) (mul_ne_zero hyn hx₁),
    padicValRat.mul hxn hy₁, padicValRat.mul hyn hx₁] at hy
  exact ⟨by omega, by omega⟩

private theorem GoodAt.swap {K : Type} [Zero K] {x y : ℕ → K} {k : ℕ}
    (h : GoodAt x y k) : GoodAt y x k :=
  ⟨fun hy hx => h.1 hx hy, h.2.2, h.2.1⟩

private theorem not_dvd_next_of_cancel {p k a b d c : ℕ} [Fact (Nat.Prime p)] {x y : ℕ → ℚ}
    (hpos : x (k + 3) ≠ 0)
    (hy : ∀ j, FirstEq (a : ℚ) (b : ℚ) x y j)
    (hx : ∀ j, FirstEq (d : ℚ) (c : ℚ) y x j)
    (hi : ∀ j ≤ k + 5, (x j).den = 1 ∧ (y j).den = 1)
    (hg : GoodAt (red p x) (red p y) (k + 3))
    (hd : (d : ZMod p) ≠ 0) (hc : (c : ZMod p) ≠ 0) :
    ¬ p ∣ (y (k + 3 + 3)).den := by
  by_cases h : red p x (k + 3) = 0
  · have hB : red p x (k + 2) ≠ 0 := fun hB => hg.2.1 hB h
    have hC : red p y (k + 3) ≠ 0 := hg.1 h
    have hm (j : ℕ) (hj : j + 3 ≤ k + 5) :
        FirstEq (d : ZMod p) (c : ZMod p) (red p y) (red p x) j := by
      have he := first_eq_num (hx j) (fun l hl =>
        ⟨(hi l (hl.trans hj)).2, (hi l (hl.trans hj)).1⟩)
      simpa only [FirstEq, red, Function.comp_apply, Int.coe_castRingHom, Int.cast_natCast]
        using he.map (Int.castRingHom (ZMod p))
    have hm₁ := hm (k + 1) (by omega)
    unfold FirstEq at hm₁
    change red p y (k + 1) * red p x (k + 4) =
      (d : ZMod p) * red p y (k + 2) * red p x (k + 3) +
        (c : ZMod p) * red p y (k + 3) * red p x (k + 2) at hm₁
    rw [h, mul_zero, zero_add] at hm₁
    have hy₁ : red p y (k + 1) ≠ 0 := by
      intro he
      rw [he, zero_mul] at hm₁
      exact mul_ne_zero (mul_ne_zero hc hC) hB hm₁.symm
    have hm₀ := hm k (by omega)
    unfold FirstEq at hm₀
    rw [h, mul_zero] at hm₀
    have hAy : red p y (k + 2) * red p x (k + 1) ≠ 0 := by
      intro he
      have he' : (c : ZMod p) * red p y (k + 2) * red p x (k + 1) = 0 := by
        rw [mul_assoc, he, mul_zero]
      rw [he', add_zero] at hm₀
      exact mul_ne_zero (mul_ne_zero hd hy₁) hB hm₀.symm
    obtain ⟨hb₁, ha₁⟩ := mul_ne_zero_iff.mp hAy
    let B : ℤ := (c : ℤ) * (x (k + 1)).num * (x (k + 2)).num * (y (k + 2)).num
    let A : ℤ := (c : ℤ) * (x (k + 1)).num *
        ((a : ℤ) ^ 2 * (x (k + 4)).num * (y (k + 2)).num * (y (k + 4)).num +
         (b : ℤ) * (c : ℤ) * (y (k + 4)).num ^ 2 * (x (k + 2)).num) +
      (c : ℤ) * (b : ℤ) ^ 2 * (d : ℤ) * (x (k + 2)).num * (y (k + 3)).num *
        (x (k + 4)).num * (y (k + 2)).num +
      (a : ℤ) * (b : ℤ) * (x (k + 4)).num * (y (k + 3)).num *
        ((x (k + 4)).num * (y k).num - (d : ℤ) ^ 2 * (y (k + 2)).num * (x (k + 2)).num)
    have hBn : (B : ZMod p) ≠ 0 := by
      simpa only [B, Int.cast_mul, Int.cast_natCast, red] using
        mul_ne_zero (mul_ne_zero (mul_ne_zero hc ha₁) hB) hb₁
    apply not_dvd_den_of_mul (a := A) hBn
    dsimp [A, B]
    push_cast
    simp only [cast_num_of_den (hi k (by omega)).2,
      cast_num_of_den (hi (k + 1) (by omega)).1,
      cast_num_of_den (hi (k + 2) (by omega)).1, cast_num_of_den (hi (k + 2) (by omega)).2,
      cast_num_of_den (hi (k + 3) (by omega)).2,
      cast_num_of_den (hi (k + 4) (by omega)).1, cast_num_of_den (hi (k + 4) (by omega)).2]
    exact cancellation k (hy (k + 1)) (hy (k + 2)) (hy (k + 3)) (hx k) (hx (k + 1))
      (hx (k + 2)) hpos
  · exact not_dvd_next_of_unit (hy (k + 3)) hi h

private theorem odd_den_next {p k : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {x y : ℕ → ℚ} (hs : IsSourcePair x y)
    (hi : ∀ j ≤ k + 5, (x j).den = 1 ∧ (y j).den = 1) :
    ¬ p ∣ (x (k + 6)).den ∧ ¬ p ∣ (y (k + 6)).den := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hpos := hs.2.2.2.2.2.2.1 (k + 3)
  have hy (n : ℕ) : FirstEq 4 2 x y n := hs.2.2.2.2.2.2.2.1 n
  have hx (n : ℕ) : FirstEq 4 1 y x n := by
    simpa [FirstEq] using hs.2.2.2.2.2.2.2.2 n
  have his : ∀ j ≤ k + 5, (y j).den = 1 ∧ (x j).den = 1 := fun j hj =>
    ⟨(hi j hj).2, (hi j hj).1⟩
  by_cases hp7 : p = 7
  · subst p
    obtain ⟨hX, hY⟩ := seven_prefix hs hi (k + 3) (by omega)
    exact ⟨not_dvd_next_of_unit (a := 4) (b := 1) (hx (k + 3)) his hY,
      not_dvd_next_of_unit (a := 4) (b := 2) (hy (k + 3)) hi hX⟩
  · have hg := good_reduced_prefix hp2 hp7 hs hi (k + 3) (by omega)
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hpnd2 := (ZMod.natCast_eq_zero_iff 2 p).1 h
      exact hp2 ((Nat.dvd_prime Nat.prime_two).1 hpnd2 |>.resolve_left hp.ne_one)
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    exact ⟨not_dvd_next_of_cancel (a := 4) (b := 1) (d := 4) (c := 2)
        hpos.2.ne' hx hy his hg.swap h4 h2,
      not_dvd_next_of_cancel (a := 4) (b := 2) (d := 4) (c := 1)
        hpos.1.ne' hy hx hi hg h4 (by simp)⟩

private def cAt (n : ℕ) : ℤ := ([0, 0, 1, 0, 2, 1, 2, 3, 3, 5] : List ℤ)[n]?.getD 0
private def dAt (n : ℕ) : ℤ := ([0, 0, 0, 4, 1, 2, 3, 3, 7, 5] : List ℤ)[n]?.getD 0

private def valA (n : ℕ) : ℤ :=
  5 * (↑(n / 10) : ℤ) ^ 2 + ↑(n % 10) * ↑(n / 10) + cAt (n % 10)

private def valB (n : ℕ) : ℤ :=
  5 * (↑(n / 10) : ℤ) ^ 2 + (↑(n % 10) + 2) * ↑(n / 10) + dAt (n % 10)

private theorem valA_at (q r : ℕ) :
    valA (10 * q + r) =
      5 * (↑(q + r / 10) : ℤ) ^ 2 + ↑(r % 10) * ↑(q + r / 10) + cAt (r % 10) := by
  unfold valA
  rw [show (10 * q + r) / 10 = q + r / 10 by omega,
    show (10 * q + r) % 10 = r % 10 by omega]

private theorem valB_at (q r : ℕ) :
    valB (10 * q + r) =
      5 * (↑(q + r / 10) : ℤ) ^ 2 + (↑(r % 10) + 2) * ↑(q + r / 10) + dAt (r % 10) := by
  unfold valB
  rw [show (10 * q + r) / 10 = q + r / 10 by omega,
    show (10 * q + r) % 10 = r % 10 by omega]

private theorem sAt_period (q r : ℕ) : sAt (10 * q + r) = sAt r := by
  unfold sAt
  congr 1
  apply Fin.ext
  change (10 * q + r) % 10 = r % 10
  omega

private theorem tAt_period (q r : ℕ) : tAt (10 * q + r) = tAt r := by
  unfold tAt
  congr 1
  apply Fin.ext
  change (10 * q + r) % 10 = r % 10
  omega

private theorem formula_recurrences (n : ℕ) :
    (valA (n + 3) = valA (n + 2) + valA (n + 1) - valA n + tAt n) ∧
    (valB (n + 1) - valA (n + 1) = valB n - valA n + sAt n) := by
  let q := n / 10
  let r := n % 10
  have hn : n = 10 * q + r := by dsimp [q, r]; omega
  have hr : r < 10 := Nat.mod_lt _ (by decide)
  rw [hn]
  simp only [Nat.add_assoc, valA_at, valB_at, tAt_period, sAt_period]
  interval_cases r <;>
    norm_num [cAt, dAt, tAt, sAt, Fin.ofNat, Matrix.cons_val_succ', Matrix.cons_val_zero'] <;>
    constructor <;> ring

private theorem source_values {x y : ℕ → ℚ} (h : IsSourcePair x y) (n : ℕ) :
    val₂ (x n) = valA n ∧ val₂ (y n) = valB n := by
  have h₀ := h
  obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2, -⟩ := h₀
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hx0, hy0, valA, valB, cAt, dAt]
    | 1 => simp [hx1, hy1, valA, valB, cAt, dAt]
    | 2 =>
      rw [hx2, hy2]
      have h2 : val₂ 2 = 1 :=
        show val₂ (↑(2 : ℕ)) = 1 from padicValRat.self (by decide : 1 < 2)
      have h3 : val₂ 3 = 0 := by
        change val₂ (↑(3 : ℕ)) = 0
        rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
        rfl
      rw [h2, h3]
      decide
    | n + 3 =>
      obtain ⟨e₀, -⟩ := ih n (by omega)
      obtain ⟨e₁, -⟩ := ih (n + 1) (by omega)
      obtain ⟨e₂, e₂'⟩ := ih (n + 2) (by omega)
      have ex := (valuation_recurrences h n).1
      have ey := (valuation_recurrences h (n + 2)).2
      have fx := (formula_recurrences n).1
      have fy := (formula_recurrences (n + 2)).2
      change val₂ (y (n + 3)) - val₂ (x (n + 3)) =
        val₂ (y (n + 2)) - val₂ (x (n + 2)) + sAt (n + 2) at ey
      change valB (n + 3) - valA (n + 3) = valB (n + 2) - valA (n + 2) + sAt (n + 2) at fy
      exact ⟨by omega, by omega⟩

private theorem formula_nonneg (n : ℕ) : 0 ≤ valA n ∧ 0 ≤ valB n := by
  have hr : n % 10 < 10 := Nat.mod_lt _ (by decide)
  unfold valA valB
  generalize n % 10 = r at *
  interval_cases r <;> norm_num [cAt, dAt] <;> exact ⟨by positivity, by positivity⟩

private theorem minimum_monotone (n : ℕ) :
    min (valA n) (valB n) ≤ min (valA (n + 1)) (valB (n + 1)) := by
  by_cases hn : n < 10
  · interval_cases n <;> decide
  · let q := n / 10
    let r := n % 10
    have he : n = 10 * q + r := by dsimp [q, r]; omega
    have hr : r < 10 := Nat.mod_lt _ (by decide)
    have hq : (1 : ℤ) ≤ (q : ℤ) := by
      have : 0 < q := by dsimp [q]; omega
      exact_mod_cast this
    rw [he, Nat.add_assoc]
    simp only [valA_at, valB_at]
    apply le_min <;> apply min_le_of_left_le <;>
      interval_cases r <;> norm_num [cAt, dAt] <;> linarith

private theorem no_two_den {q : ℚ} (hq : 0 ≤ val₂ q) : ¬ 2 ∣ q.den := by
  intro hd
  have hv := one_le_padicValNat_of_dvd q.den_ne_zero hd
  rcases Rat.num_or_den_zero_padicVal q Nat.prime_two with ha | hb
  · rw [padicValRat_def, ha] at hq
    omega
  · omega

private theorem source_integral {x y : ℕ → ℚ} (hs : IsSourcePair x y) (n : ℕ) :
    (x n).den = 1 ∧ (y n).den = 1 := by
  have hp := hs
  obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2, -, -, -⟩ := hp
  obtain ⟨hx3, hx4, hy3, hy4⟩ := source_initial_terms hs
  have h5 := source_somos hs 0
  norm_num [hx0, hy0, hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4] at h5
  obtain ⟨hx5, hy5⟩ := h5
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hx0, hy0]
    | 1 => simp [hx1, hy1]
    | 2 => rw [hx2, hy2]; decide
    | 3 => rw [hx3, hy3]; decide
    | 4 => rw [hx4, hy4]; decide
    | 5 => rw [hx5, hy5]; decide
    | k + 6 =>
      have hVals := source_values hs (k + 6)
      have hNonneg := formula_nonneg (k + 6)
      have hx2' := no_two_den (show 0 ≤ val₂ (x (k + 6)) from hVals.1 ▸ hNonneg.1)
      have hy2' := no_two_den (show 0 ≤ val₂ (y (k + 6)) from hVals.2 ▸ hNonneg.2)
      have hh (p : ℕ) (hp : p.Prime) :
          ¬ p ∣ (x (k + 6)).den ∧ ¬ p ∣ (y (k + 6)).den := by
        by_cases he : p = 2
        · subst p
          exact ⟨hx2', hy2'⟩
        · exact odd_den_next hp he hs (fun j hj => ih j (by omega))
      constructor
      · by_contra hn
        obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
        exact (hh p hp).1 hd
      · by_contra hn
        obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
        exact (hh p hp).2 hd

private theorem odd_not_dvd_gcd {x y : ℕ → ℚ} (hs : IsSourcePair x y) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) : ¬ p ∣ g x y n := by
  intro hd
  have hx : red p x n = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (Int.natCast_dvd.2 (hd.trans (Nat.gcd_dvd_left _ _)))
  have hy : red p y n = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (Int.natCast_dvd.2 (hd.trans (Nat.gcd_dvd_right _ _)))
  have hi (k : ℕ) (_ : k ≤ n) := source_integral hs k
  by_cases hp7 : p = 7
  · subst p
    exact (seven_prefix hs hi n le_rfl).1 hx
  · letI : Fact (Nat.Prime p) := ⟨hp⟩
    exact (good_reduced_prefix hp2 hp7 hs hi n le_rfl).1 hx hy

private theorem numerator_exponent {q : ℚ} (h : q.den = 1) :
    q.num.natAbs.factorization 2 = (val₂ q).toNat := by
  rw [Nat.factorization_def _ Nat.prime_two, padicValRat_def, h]
  simp [padicValInt]

private theorem gcd_eq_power {x y : ℕ → ℚ} (hs : IsSourcePair x y) (n : ℕ) :
    g x y n = 2 ^ (min (valA n) (valB n)).toNat := by
  obtain ⟨hxp, hyp⟩ := hs.2.2.2.2.2.2.1 n
  have hx : (x n).num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.2 hxp.ne'
  have hy : (y n).num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.2 hyp.ne'
  apply Nat.eq_pow_of_factorization_eq_single (Nat.gcd_ne_zero_left hx)
  ext p
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨hxi, hyi⟩ := source_integral hs n
    obtain ⟨hxa, hyb⟩ := source_values hs n
    rw [Nat.factorization_gcd hx hy, Finsupp.inf_apply, Finsupp.single_eq_same,
      numerator_exponent hxi, numerator_exponent hyi, hxa, hyb]
    omega
  · rw [Finsupp.single_eq_of_ne hp2]
    by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (odd_not_dvd_gcd hs hp hp2 n)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp

/-- Both forward components are positive integers. Their gcd is a power of two
whose exponent is nondecreasing at every natural index. -/
theorem result : claim := by
  refine ⟨source_exists, ?_⟩
  intro x y h
  refine ⟨source_integral h, fun n => (min (valA n) (valB n)).toNat, gcd_eq_power h, ?_⟩
  intro n
  exact Int.toNat_le_toNat (minimum_monotone n)

end LaurentSystemGcdPowerOfTwo
