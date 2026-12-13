/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rooted count comparisons for the chain replacement in Conjecture 1. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GluingCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict comparisons between rooted attachment counts for the chain replacements. -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open UnicyclicMinimization

private def triangular (p : ℚ) : ℚ := p * (p + 1) / 2

/-- The gadget with two non-root vertices is a triangle and has one fewer
root-avoiding set than the generic expression. -/
private def penalty (p : ℕ) : ℚ := if p = 2 then 1 else 0

private def armRooted (l p : ℕ) : ℚ := l + 1 + triangular p

private def armAvoiding (l p : ℕ) : ℚ :=
  triangular l + (l + 1) * triangular p - penalty p

private theorem mass_le_triangular (p : ℕ) : (p : ℚ) ≤ triangular p := by
  cases p with
  | zero => norm_num [triangular]
  | succ p =>
    push_cast
    dsimp [triangular]
    have h : (0 : ℚ) ≤ p := Nat.cast_nonneg _
    nlinarith only [mul_nonneg h h, h]

private theorem three_halves_mass_le_triangular {p : ℕ} (hp : 2 ≤ p) :
    3 * (p : ℚ) / 2 ≤ triangular p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) ≤ p := Nat.cast_nonneg _
  dsimp [triangular]
  nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp')]

private theorem penalty_bounds (p : ℕ) : 0 ≤ penalty p ∧ penalty p ≤ 1 := by
  unfold penalty
  split <;> norm_num

private theorem merge_branches {u v p q : ℕ} {R : ℚ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hR : 3 ≤ R) (hRp : triangular p ≤ R - 1) (hRq : triangular q ≤ R - 1) :
    R * armRooted (u + v) (p + q) + armAvoiding (u + v) (p + q) <
      R * armRooted u p * armRooted v q + armAvoiding u p + armAvoiding v q := by
  have hu' : (1 : ℚ) ≤ u := by exact_mod_cast hu
  have hv' : (1 : ℚ) ≤ v := by exact_mod_cast hv
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hu0 : (0 : ℚ) ≤ u := by positivity
  have hv0 : (0 : ℚ) ≤ v := by positivity
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hq0 : (0 : ℚ) ≤ q := by positivity
  have hR0 : 0 ≤ R := by linarith
  have hR1 : 0 ≤ R - 1 := by linarith
  have hpx := mass_le_triangular p
  have hqy := mass_le_triangular q
  let x := triangular (p : ℚ)
  let y := triangular (q : ℚ)
  change (p : ℚ) ≤ x at hpx
  change (q : ℚ) ≤ y at hqy
  change x ≤ R - 1 at hRp
  change y ≤ R - 1 at hRq
  have hx0 : 0 ≤ x := hp0.trans hpx
  have hy0 : 0 ≤ y := hq0.trans hqy
  have hpq : (p : ℚ) * q ≤ x * y := mul_le_mul hpx hqy hq0 hx0
  have huPay : 0 ≤ (u : ℚ) * ((R - 1) * y - (p : ℚ) * q) :=
    mul_nonneg hu0 (sub_nonneg.mpr (hpq.trans (mul_le_mul_of_nonneg_right hRp hy0)))
  have hvPay : 0 ≤ (v : ℚ) * ((R - 1) * x - (p : ℚ) * q) := by
    apply mul_nonneg hv0
    rw [mul_comm (R - 1) x]
    exact sub_nonneg.mpr (hpq.trans (mul_le_mul_of_nonneg_left hRq hx0))
  have huv : (1 : ℚ) ≤ (u : ℚ) * v := by
    simpa using mul_le_mul hu' hv' (show (0 : ℚ) ≤ 1 by norm_num) hu0
  have hUV : 2 ≤ (R - 1) * ((u : ℚ) * v) := by
    have h := mul_le_mul_of_nonneg_left huv hR1
    linarith
  have hdiff :
      (R * armRooted u p * armRooted v q + armAvoiding u p + armAvoiding v q) -
        (R * armRooted (u + v) (p + q) + armAvoiding (u + v) (p + q)) =
      (R - 1) * ((u : ℚ) * v) +
        u * ((R - 1) * y - (p : ℚ) * q) + v * ((R - 1) * x - (p : ℚ) * q) +
        R * (x * y) - (1 + R) * ((p : ℚ) * q) -
        penalty p - penalty q + penalty (p + q) := by
    dsimp [armRooted, armAvoiding, x, y, triangular]
    push_cast
    ring
  apply sub_pos.mp
  rw [hdiff]
  by_cases hsmall : p = 1 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := hsmall
    norm_num [x, y, triangular, penalty] at *
    linarith only [hUV, huPay, hvPay]
  · have hxy : 3 * ((p : ℚ) * q) / 2 ≤ x * y := by
      by_cases hp2 : 2 ≤ p
      · have h := mul_le_mul (three_halves_mass_le_triangular hp2) hqy hq0 hx0
        linarith only [h]
      · have hq2 : 2 ≤ q := by omega
        have h := mul_le_mul hpx (three_halves_mass_le_triangular hq2)
          (by linarith only [hq0]) hx0
        linarith only [h]
    have hRest : 0 < R * (x * y) - (1 + R) * ((p : ℚ) * q) := by
      have h₁ := mul_le_mul_of_nonneg_left hxy hR0
      have h₂ := mul_pos (show 0 < R / 2 - 1 by linarith)
        (show 0 < (p : ℚ) * q by positivity)
      linarith only [h₁, h₂]
    linarith only [hUV, huPay, hvPay, hRest, (penalty_bounds p).2,
      (penalty_bounds q).2, (penalty_bounds (p + q)).1]

private theorem move_internal_gadget {l p d : ℕ} {R : ℚ}
    (hl : 1 ≤ l) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hR : 3 ≤ R) (hRp : triangular p ≤ R - 1) :
    R * armRooted l (p + d) + armAvoiding l (p + d) <
      R * armRooted l p * armRooted 0 d + armAvoiding l p + armAvoiding 0 d := by
  have hl' : (1 : ℚ) ≤ l := by exact_mod_cast hl
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hl0 : (0 : ℚ) ≤ l := by positivity
  have hd0 : (0 : ℚ) ≤ d := by positivity
  have hR0 : 0 ≤ R := by linarith
  let x := triangular (p : ℚ)
  let a : ℚ := (p : ℚ) + 1
  let A : ℚ := R * ((l : ℚ) + x) - l
  let B : ℚ := (R - a) * ((l : ℚ) + 1) + R * (x - a) + 1
  have hx : 1 ≤ x := (by exact_mod_cast hp : (1 : ℚ) ≤ p).trans (mass_le_triangular p)
  have hA : 5 ≤ A := by
    have h₁ := mul_nonneg (show 0 ≤ R - 1 by linarith) (sub_nonneg.mpr hl')
    have h₂ := mul_le_mul hR hx (by norm_num : (0 : ℚ) ≤ 1) hR0
    dsimp [A]
    linarith only [h₁, h₂, hR]
  have hBlarge (hp2 : 2 ≤ p) : 3 ≤ B := by
    have hp2' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
    have hxlarge : a ≤ x := by
      have h := three_halves_mass_le_triangular hp2
      change _ ≤ x at h
      dsimp [a]
      linarith only [h, hp2']
    change x ≤ R - 1 at hRp
    have h₁ := mul_le_mul (show 1 ≤ R - a by linarith) (show 2 ≤ (l : ℚ) + 1 by linarith)
      (by norm_num : (0 : ℚ) ≤ 2) (by linarith : 0 ≤ R - a)
    have h₂ := mul_nonneg hR0 (sub_nonneg.mpr hxlarge)
    dsimp [B]
    linarith only [h₁, h₂]
  have hB : 0 ≤ B := by
    by_cases hp1 : p = 1
    · have h := mul_le_mul (show 1 ≤ R - 2 by linarith) hl'
        (by norm_num : (0 : ℚ) ≤ 1) (by linarith : 0 ≤ R - 2)
      simp only [B, a, x, hp1, Nat.cast_one]
      norm_num [triangular]
      linarith only [h]
    · have h := hBlarge (by omega)
      linarith
  have hdiff :
      (R * armRooted l p * armRooted 0 d + armAvoiding l p + armAvoiding 0 d) -
        (R * armRooted l (p + d) + armAvoiding l (p + d)) =
      triangular ((d : ℚ) - 1) * A + d * B - penalty p - penalty d + penalty (p + d) := by
    dsimp [A, B, a, x, armRooted, armAvoiding, triangular]
    push_cast
    ring
  apply sub_pos.mp
  rw [hdiff]
  by_cases hd1 : d = 1
  · by_cases hp1 : p = 1
    · subst d
      subst p
      norm_num [triangular, penalty]
      linarith only [hB]
    · have h := hBlarge (by omega)
      subst d
      norm_num [triangular, show penalty 1 = 0 by decide] at ⊢
      linarith only [h, (penalty_bounds p).2, (penalty_bounds (p + 1)).1]
  · have hd2 : 2 ≤ d := by omega
    have hd2' : (2 : ℚ) ≤ d := by exact_mod_cast hd2
    have hchoose : 1 ≤ triangular ((d : ℚ) - 1) := by
      have h := mul_le_mul (show 1 ≤ (d : ℚ) - 1 by linarith) hd2'
        (by norm_num : (0 : ℚ) ≤ 2) (by linarith : 0 ≤ (d : ℚ) - 1)
      dsimp [triangular]
      linarith only [h]
    have h₁ := mul_le_mul hchoose hA (by norm_num : (0 : ℚ) ≤ 5)
      (show 0 ≤ triangular ((d : ℚ) - 1) by linarith)
    have h₂ := mul_nonneg hd0 hB
    linarith only [h₁, h₂, (penalty_bounds p).2, (penalty_bounds d).2,
      (penalty_bounds (p + d)).1]

end D5.S3.Combinatorics.Graph.CutVertexChains
