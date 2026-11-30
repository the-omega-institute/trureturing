/- GID: D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo
   generality: I
   mirror-B: D5/B/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo
   mirror-E: none(waiver:rational-recurrence-proof)
   anchors: []
   utility: none
   digest: Forward coupled recurrences and gcd in Svinin's integer example. -/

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

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local notation "val₂" => padicValRat 2

private def modTwo : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide) _

/-- A residue of a rational with odd denominator, defined by an integer presentation. -/
private def Res (q : ℚ) (r : ZMod 8) : Prop :=
  ∃ a b : ℤ, q = (a : ℚ) / (b : ℚ) ∧ (b : ZMod 2) ≠ 0 ∧
    (a : ZMod 8) = r * (b : ZMod 8)

private theorem Res.nat (n : ℕ) : Res n n :=
  ⟨n, 1, by simp, by simp, by simp⟩

private theorem Res.add {q t : ℚ} {r s : ZMod 8} (hq : Res q r) (ht : Res t s) :
    Res (q + t) (r + s) := by
  obtain ⟨a, b, rfl, hb, ha⟩ := hq
  obtain ⟨c, d, rfl, hd, hc⟩ := ht
  have hb' : b ≠ 0 := fun h => hb (by simp [h])
  have hd' : d ≠ 0 := fun h => hd (by simp [h])
  refine ⟨a * d + c * b, b * d, ?_, by simpa using mul_ne_zero hb hd, ?_⟩
  · push_cast
    field_simp
  · simp only [Int.cast_add, Int.cast_mul, ha, hc]
    ring

private theorem Res.mul {q t : ℚ} {r s : ZMod 8} (hq : Res q r) (ht : Res t s) :
    Res (q * t) (r * s) := by
  obtain ⟨a, b, rfl, hb, ha⟩ := hq
  obtain ⟨c, d, rfl, hd, hc⟩ := ht
  refine ⟨a * c, b * d, ?_, by simpa using mul_ne_zero hb hd, ?_⟩
  · push_cast
    exact div_mul_div_comm _ _ _ _
  · simp only [Int.cast_mul, ha, hc]
    ring

private theorem Res.div {q t : ℚ} {r s : ZMod 8} (hq : Res q (r * s)) (ht : Res t s)
    (hs : modTwo s ≠ 0) : Res (q / t) r := by
  obtain ⟨a, b, rfl, hb, ha⟩ := hq
  obtain ⟨c, d, rfl, hd, hc⟩ := ht
  have hc' : (c : ZMod 2) ≠ 0 := by
    have he := congrArg modTwo hc
    simp only [map_mul, modTwo, map_intCast] at he
    rw [he]
    exact mul_ne_zero hs hd
  refine ⟨a * d, b * c, ?_, by simpa using mul_ne_zero hb hc', ?_⟩
  · push_cast
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
  · simp only [Int.cast_mul, ha, hc]
    ring

private theorem val₂_of_odd {a : ℤ} (ha : (a : ZMod 2) ≠ 0) : val₂ (a : ℚ) = 0 := by
  have hd := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).2 h)
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hd]
  rfl

private theorem Res.val_unit {q : ℚ} {r : ZMod 8} (h : Res q r) (hr : modTwo r ≠ 0) :
    val₂ q = 0 := by
  obtain ⟨a, b, rfl, hb, ha⟩ := h
  have ha' : (a : ZMod 2) ≠ 0 := by
    have he := congrArg modTwo ha
    simp only [map_mul, modTwo, map_intCast] at he
    rw [he]
    exact mul_ne_zero hr hb
  have han : a ≠ 0 := fun h => ha' (by simp [h])
  have hbn : b ≠ 0 := fun h => hb (by simp [h])
  rw [padicValRat.div (Int.cast_ne_zero.mpr han) (Int.cast_ne_zero.mpr hbn),
    val₂_of_odd ha', val₂_of_odd hb, sub_zero]

private theorem val₂_two : val₂ 2 = 1 :=
  show val₂ (↑(2 : ℕ)) = 1 from padicValRat.self (by decide : 1 < 2)

private theorem Res.val_even {q : ℚ} {r k : ℕ} (h : Res q r) (m t : ℤ)
    (hr : (r : ℤ) = 2 ^ k * m) (hm : (m : ZMod 2) ≠ 0) (ht : (8 : ℤ) = 2 ^ k * (2 * t)) :
    val₂ q = k := by
  obtain ⟨a, b, rfl, hb, ha⟩ := h
  have hc : (8 : ℤ) ∣ a - (r : ℤ) * b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1
    simpa [Int.cast_sub, Int.cast_mul, ha]
  obtain ⟨c, hc⟩ := hc
  let oddPart := m * b + 2 * t * c
  have ho : (oddPart : ZMod 2) ≠ 0 := by
    simpa [oddPart, show (2 : ZMod 2) = 0 by decide] using mul_ne_zero hm hb
  have hae : a = 2 ^ k * oddPart := by
    rw [hr, ht] at hc
    dsimp [oddPart]
    linear_combination hc
  have hbn : b ≠ 0 := fun h => hb (by simp [h])
  have hon : oddPart ≠ 0 := fun h => ho (by simp [h])
  rw [hae]
  push_cast
  have hpow : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hodd : (oddPart : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hon
  rw [padicValRat.div (mul_ne_zero hpow hodd) (Int.cast_ne_zero.mpr hbn),
    padicValRat.mul hpow hodd, val₂_of_odd ho, val₂_of_odd hb,
    padicValRat.pow, val₂_two]
  simp

private theorem val₂_four : val₂ 4 = 2 := Res.val_even (Res.nat 4) 1 1
  (by norm_num : (4 : ℤ) = 2 ^ 2 * 1) (by decide) (by norm_num)

private theorem val₂_eight : val₂ 8 = 3 := by
  rw [show (8 : ℚ) = 2 ^ 3 by norm_num, padicValRat.pow, val₂_two]
  norm_num

private def ratioBlock (u w : ℚ) : ℕ → ℚ
  | 0 => u
  | 1 => w / 2
  | n + 2 => step (ratioBlock u w n) (ratioBlock u w (n + 1))

private structure Chart (K : Type) where
  z : K
  R : K
  A : K
  B : K
  C : K
  D : K
  E : K
  F : K

private def chart {K : Type} [CommSemiring K] (u w : K) : Chart K :=
  let z := w + 1
  let R := u * w * (w + 8)
  let A := R + 16 * z
  let B := R + 2 * z
  let C := u * (w + 8) * A + 4 * z * B
  let D := u * (w + 8) * A + 32 * z * B
  let E := u * A * (8 * w * B + A) + 32 * z ^ 2 * B * (u * w + 2)
  let F := u * (w + 8) ^ 2 * A * (u * w + 2) + 4 * w * B ^ 2 + 32 * A * B
  ⟨z, R, A, B, C, D, E, F⟩

private theorem chart_formula {u w : ℚ} (hu : 0 < u) (hw : 0 < w) :
    let c := chart u w
    let v := ratioBlock u w
    v 2 = 8 * c.z / c.R ∧
    v 3 = u * (w + 8) * c.A / (8 * c.z * c.B) ∧
    v 4 = 4 * w * c.B * c.C / (c.A * c.D) ∧
    v 5 = c.D * c.E / (u * w * c.C * c.F) ∧
    2 * v 6 = u * c.A * c.F * (2 * c.D * c.E + u * w * c.C * c.F) /
      (c.B * c.E * (c.D * c.E + 4 * (u * w * c.C * c.F))) := by
  let c := chart u w
  let v := ratioBlock u w
  change v 2 = _ ∧ v 3 = _ ∧ v 4 = _ ∧ v 5 = _ ∧ 2 * v 6 = _
  have hz : 0 < c.z := by dsimp [c, chart]; positivity
  have hR : 0 < c.R := by dsimp [c, chart]; positivity
  have hA : 0 < c.A := by dsimp [c, chart]; positivity
  have hB : 0 < c.B := by dsimp [c, chart]; positivity
  have hC : 0 < c.C := by dsimp [c, chart]; positivity
  have hD : 0 < c.D := by dsimp [c, chart]; positivity
  have hE : 0 < c.E := by dsimp [c, chart]; positivity
  have hF : 0 < c.F := by dsimp [c, chart]; positivity
  have h1 : w * c.B + c.A = c.z * (w + 8) * (u * w + 2) := by dsimp [c, chart]; ring
  have h2 : w * c.B * c.C + c.A * c.D = c.z * c.F := by
    change w * c.B * (u * (w + 8) * c.A + 4 * c.z * c.B) +
      c.A * (u * (w + 8) * c.A + 32 * c.z * c.B) =
      c.z * (u * (w + 8) ^ 2 * c.A * (u * w + 2) + 4 * w * c.B ^ 2 + 32 * c.A * c.B)
    linear_combination u * (w + 8) * c.A * h1
  have h3 : 8 * w * c.B * c.C + c.A * c.D = (w + 8) * c.E := by
    change 8 * w * c.B * (u * (w + 8) * c.A + 4 * c.z * c.B) +
      c.A * (u * (w + 8) * c.A + 32 * c.z * c.B) =
      (w + 8) * (u * c.A * (8 * w * c.B + c.A) + 32 * c.z ^ 2 * c.B * (u * w + 2))
    linear_combination 32 * c.z * c.B * h1
  have hv2 : v 2 = 8 * c.z / c.R := by
    change step u (w / 2) = 8 * (w + 1) / (u * w * (w + 8))
    unfold step
    field_simp (disch := positivity)
    <;> ring
  have hv3 : v 3 = u * (w + 8) * c.A / (8 * c.z * c.B) := by
    change step (w / 2) (v 2) = _
    rw [hv2]
    have ha : 4 * (8 * c.z / c.R) + 2 = 2 * c.A / c.R := by
      change _ = 2 * (c.R + 16 * c.z) / c.R
      field_simp
      <;> ring
    have hb : 8 * c.z / c.R + 4 = 4 * c.B / c.R := by
      change _ = 4 * (c.R + 2 * c.z) / c.R
      field_simp
      <;> ring
    unfold step
    rw [ha, hb]
    field_simp (disch := positivity)
    change _ = _
    have hr : c.R = u * w * (w + 8) := rfl
    rw [hr]
    ring
  have hv4 : v 4 = 4 * w * c.B * c.C / (c.A * c.D) := by
    change step (v 2) (v 3) = _
    rw [hv2, hv3]
    let N := u * (w + 8) * c.A
    have hN : 0 < N := by dsimp [N]; positivity
    have hc : 4 * (N / (8 * c.z * c.B)) + 2 = 4 * c.C / (8 * c.z * c.B) := by
      change _ = 4 * (N + 4 * c.z * c.B) / (8 * c.z * c.B)
      field_simp (disch := positivity)
      <;> ring
    have hd : N / (8 * c.z * c.B) + 4 = c.D / (8 * c.z * c.B) := by
      change _ = (N + 32 * c.z * c.B) / (8 * c.z * c.B)
      field_simp (disch := positivity)
      <;> ring
    change step (8 * c.z / c.R) (N / (8 * c.z * c.B)) = _
    unfold step
    rw [hc, hd]
    field_simp (disch := positivity)
    rw [show c.R = u * w * (w + 8) from rfl]
    dsimp [N]
    ring
  have hv5 : v 5 = c.D * c.E / (u * w * c.C * c.F) := by
    change step (v 3) (v 4) = _
    rw [hv3, hv4]
    have hh : 4 * w * c.B * c.C / (c.A * c.D) + 4 = 4 * (c.z * c.F) / (c.A * c.D) := by
      rw [← h2]
      field_simp (disch := positivity)
      <;> ring
    have he : 4 * (4 * w * c.B * c.C / (c.A * c.D)) + 2 =
        2 * ((w + 8) * c.E) / (c.A * c.D) := by
      rw [← h3]
      field_simp (disch := positivity)
      <;> ring
    unfold step
    rw [hh, he]
    field_simp (disch := positivity)
    <;> ring
  have hv6 : 2 * v 6 = u * c.A * c.F * (2 * c.D * c.E + u * w * c.C * c.F) /
      (c.B * c.E * (c.D * c.E + 4 * (u * w * c.C * c.F))) := by
    change 2 * step (v 4) (v 5) = _
    rw [hv4, hv5]
    unfold step
    field_simp (disch := positivity)
    <;> ring
  exact ⟨hv2, hv3, hv4, hv5, hv6⟩

private structure ChartRes (c : Chart ℚ) (r : Chart (ZMod 8)) : Prop where
  z : Res c.z r.z
  R : Res c.R r.R
  A : Res c.A r.A
  B : Res c.B r.B
  C : Res c.C r.C
  D : Res c.D r.D
  E : Res c.E r.E
  F : Res c.F r.F

private theorem chart_res {u w : ℚ} {u₀ w₀ : ZMod 8} (hu : Res u u₀) (hw : Res w w₀) :
    ChartRes (chart u w) (chart u₀ w₀) := by
  have hz := hw.add (Res.nat 1)
  have hw8 := hw.add (Res.nat 8)
  have huw := (hu.mul hw).add (Res.nat 2)
  have hR := (hu.mul hw).mul hw8
  have hA := hR.add ((Res.nat 16).mul hz)
  have hB := hR.add ((Res.nat 2).mul hz)
  have hN := (hu.mul hw8).mul hA
  have hC := hN.add (((Res.nat 4).mul hz).mul hB)
  have hD := hN.add (((Res.nat 32).mul hz).mul hB)
  have hE := ((hu.mul hA).mul ((((Res.nat 8).mul hw).mul hB).add hA)).add
    ((((Res.nat 32).mul (hz.mul hz)).mul hB).mul huw)
  have hF := (((hu.mul (hw8.mul hw8)).mul hA).mul huw).add
    (((Res.nat 4).mul hw).mul (hB.mul hB)) |>.add (((Res.nat 32).mul hA).mul hB)
  simpa only [pow_two] using (show ChartRes (chart u w) (chart u₀ w₀) from
    ⟨hz, hR, hA, hB, hC, hD, by simpa only [chart, pow_two, Nat.cast_ofNat, Nat.cast_one] using hE,
      by simpa only [chart, pow_two, Nat.cast_ofNat, Nat.cast_one] using hF⟩)

private theorem block_pos {u w : ℚ} (hu : 0 < u) (hw : 0 < w) (n : ℕ) :
    0 < ratioBlock u w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact hu
    | 1 => exact div_pos hw (by norm_num)
    | n + 2 =>
      rw [ratioBlock]
      exact step_pos (ih n (by omega)) (ih (n + 1) (by omega))

private def inputU (e : Bool) : ZMod 8 := if e then 1 else 3
private def inputW (e : Bool) : ZMod 8 := if e then 3 else 1
private def ratioVals (e : Bool) : Fin 5 → ℤ :=
  ![0, -1, if e then 5 else 4, if e then -5 else -4, 2]
private def shiftVals (e : Bool) : Fin 6 → ℤ :=
  ![0, -1, 2, if e then -5 else -4, if e then 4 else 3, 0]

private theorem chart_transition (e : Bool) {u w : ℚ} (hu : 0 < u) (hw : 0 < w)
    (hu₀ : Res u (inputU e)) (hw₀ : Res w (inputW e)) :
    let v := ratioBlock u w
    Res (v 5) (inputU (!e)) ∧ Res (2 * v 6) (inputW (!e)) ∧
    (∀ i : Fin 5, val₂ (v i) = ratioVals e i) ∧
    (∀ i : Fin 6, val₂ (4 + v i) = shiftVals e i) := by
  let c := chart u w
  let r := chart (inputU e) (inputW e)
  let v := ratioBlock u w
  obtain ⟨hv2, hv3, hv4, hv5, hv6⟩ := chart_formula hu hw
  change v 2 = 8 * c.z / c.R at hv2
  change v 3 = u * (w + 8) * c.A / (8 * c.z * c.B) at hv3
  change v 4 = 4 * w * c.B * c.C / (c.A * c.D) at hv4
  change v 5 = c.D * c.E / (u * w * c.C * c.F) at hv5
  change 2 * v 6 = u * c.A * c.F * (2 * c.D * c.E + u * w * c.C * c.F) /
    (c.B * c.E * (c.D * c.E + 4 * (u * w * c.C * c.F))) at hv6
  have h := chart_res hu₀ hw₀
  have hwp : Res (w + 8) (inputW e + 8) := hw₀.add (Res.nat 8)
  have hvalz : val₂ c.z = if e then 2 else 1 := by
    cases e
    · exact Res.val_even h.z 1 2 (by norm_num : (2 : ℤ) = 2 ^ 1 * 1)
        (by decide) (by norm_num)
    · exact Res.val_even h.z 1 1 (by norm_num : (4 : ℤ) = 2 ^ 2 * 1)
        (by decide) (by norm_num)
  have hscaled : Res (w * c.B * c.C / (c.A * c.D)) (if e then 3 else 5) := by
    refine Res.div ?_ (h.A.mul h.D) (by cases e <;> decide)
    have he := (hw₀.mul h.B).mul h.C
    change Res _ (inputW e * r.B * r.C) at he
    rwa [show inputW e * r.B * r.C = (if e then 3 else 5) * (r.A * r.D) by
      cases e <;> decide] at he
  have hres5 : Res (v 5) (inputU (!e)) := by
    rw [hv5]
    refine Res.div ?_ (((hu₀.mul hw₀).mul h.C).mul h.F) (by cases e <;> decide)
    have he := h.D.mul h.E
    change Res _ (r.D * r.E) at he
    rwa [show r.D * r.E = inputU (!e) * (inputU e * inputW e * r.C * r.F) by
      cases e <;> decide] at he
  have hres6 : Res (2 * v 6) (inputW (!e)) := by
    rw [hv6]
    have hDE := h.D.mul h.E
    have hUWCF := ((hu₀.mul hw₀).mul h.C).mul h.F
    refine Res.div ?_ ((h.B.mul h.E).mul (hDE.add ((Res.nat 4).mul hUWCF)))
      (by cases e <;> decide)
    have he := ((hu₀.mul h.A).mul h.F).mul (((Res.nat 2).mul h.D |>.mul h.E).add hUWCF)
    change Res _ (inputU e * r.A * r.F * (2 * r.D * r.E + inputU e * inputW e * r.C * r.F)) at he
    rwa [show inputU e * r.A * r.F * (2 * r.D * r.E + inputU e * inputW e * r.C * r.F) =
      inputW (!e) * (r.B * r.E * (r.D * r.E + 4 * (inputU e * inputW e * r.C * r.F))) by
      cases e <;> decide] at he
  have hv0val : val₂ (v 0) = 0 := hu₀.val_unit (by cases e <;> decide)
  have hv1val : val₂ (v 1) = -1 := by
    change val₂ (w / 2) = -1
    rw [padicValRat.div hw.ne' (by norm_num), hw₀.val_unit (by cases e <;> decide), val₂_two]
    norm_num
  have hcpos : 0 < c.z := by dsimp [c, chart]; positivity
  have hrpos : 0 < c.R := by dsimp [c, chart]; positivity
  have hbpos : 0 < c.B := by dsimp [c, chart]; positivity
  have hapos : 0 < c.A := by dsimp [c, chart]; positivity
  have h8z : 0 < 8 * c.z := by positivity
  have hv2val : val₂ (v 2) = if e then 5 else 4 := by
    rw [hv2, padicValRat.div h8z.ne' hrpos.ne',
      padicValRat.mul (by norm_num) hcpos.ne', val₂_eight, hvalz,
      h.R.val_unit (by cases e <;> decide)]
    cases e <;> decide
  have hv3val : val₂ (v 3) = if e then -5 else -4 := by
    have hwp' : 0 < w + 8 := by positivity
    rw [hv3, padicValRat.div (by positivity) (by positivity),
      padicValRat.mul (mul_pos hu hwp').ne' hapos.ne', padicValRat.mul hu.ne' hwp'.ne',
      padicValRat.mul h8z.ne' hbpos.ne', padicValRat.mul (by norm_num) hcpos.ne',
      hu₀.val_unit (by cases e <;> decide), hwp.val_unit (by cases e <;> decide),
      h.A.val_unit (by cases e <;> decide), val₂_eight, hvalz,
      h.B.val_unit (by cases e <;> decide)]
    cases e <;> decide
  have hv4scale : v 4 = 4 * (w * c.B * c.C / (c.A * c.D)) := by rw [hv4]; ring
  have hunitpos : 0 < w * c.B * c.C / (c.A * c.D) := by dsimp [c, chart]; positivity
  have hv4val : val₂ (v 4) = 2 := by
    rw [hv4scale, padicValRat.mul (by norm_num) hunitpos.ne', val₂_four,
      hscaled.val_unit (by cases e <;> decide), add_zero]
  have hshift0 : val₂ (4 + v 0) = 0 :=
    ((Res.nat 4).add hu₀).val_unit (by cases e <;> decide)
  have hshift1 : val₂ (4 + v 1) = -1 := by
    have he : 4 + v 1 = (w + 8) / 2 := by change 4 + w / 2 = _; ring
    rw [he, padicValRat.div (by positivity) (by norm_num),
      hwp.val_unit (by cases e <;> decide), val₂_two]
    norm_num
  have hshift2 : val₂ (4 + v 2) = 2 := by
    have he : 4 + v 2 = 4 * c.B / c.R := by
      rw [hv2]
      change 4 + 8 * c.z / c.R = 4 * (c.R + 2 * c.z) / c.R
      field_simp (disch := positivity)
      <;> ring
    rw [he, padicValRat.div (by positivity) hrpos.ne',
      padicValRat.mul (by norm_num) hbpos.ne', val₂_four,
      h.B.val_unit (by cases e <;> decide), h.R.val_unit (by cases e <;> decide)]
    norm_num
  have hshift3 : val₂ (4 + v 3) = if e then -5 else -4 := by
    have hlt : val₂ (v 3) < val₂ 4 := by rw [hv3val, val₂_four]; cases e <;> decide
    have hp := block_pos hu hw 3
    have hp' : 0 < v 3 := hp
    rw [add_comm, padicValRat.add_eq_of_lt (by positivity) hp'.ne' (by norm_num) hlt, hv3val]
  have hshift4 : val₂ (4 + v 4) = if e then 4 else 3 := by
    rw [hv4scale, show 4 + 4 * (w * c.B * c.C / (c.A * c.D)) =
      4 * (w * c.B * c.C / (c.A * c.D) + 1) by ring,
      padicValRat.mul (by norm_num) (by positivity), val₂_four]
    have he := hscaled.add (Res.nat 1)
    cases e
    · have he' : Res (w * c.B * c.C / (c.A * c.D) + 1) (6 : ℕ) := he
      rw [Res.val_even he' 3 2 (by norm_num : (6 : ℤ) = 2 ^ 1 * 3) (by decide) (by norm_num)]
      decide
    · have he' : Res (w * c.B * c.C / (c.A * c.D) + 1) (4 : ℕ) := he
      rw [Res.val_even he' 1 1 (by norm_num : (4 : ℤ) = 2 ^ 2 * 1) (by decide) (by norm_num)]
      decide
  have hshift5 : val₂ (4 + v 5) = 0 :=
    ((Res.nat 4).add hres5).val_unit (by cases e <;> decide)
  refine ⟨hres5, hres6, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hv0val
    · exact hv1val
    · exact hv2val
    · exact hv3val
    · exact hv4val
  · intro i
    fin_cases i
    · exact hshift0
    · exact hshift1
    · exact hshift2
    · exact hshift3
    · exact hshift4
    · exact hshift5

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

private theorem seven_cycle : ∀ i : Fin 36, xSeven i ≠ 0 ∧ ySeven i ≠ 0 ∧
    xSeven i * ySeven (i + 3) =
      4 * xSeven (i + 1) * ySeven (i + 2) + 2 * xSeven (i + 2) * ySeven (i + 1) ∧
    ySeven i * xSeven (i + 3) =
      4 * ySeven (i + 1) * xSeven (i + 2) + ySeven (i + 2) * xSeven (i + 1) := by
  decide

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
      exact ⟨Res.nat 1, Res.nat 3⟩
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
      rw [hx2, hy2, val₂_two, (show val₂ 3 = 0 from (Res.nat 3).val_unit (by decide))]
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
  obtain ⟨⟨hx3, hx4, hy3, hy4⟩, -⟩ := source_initial_invariants hs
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
