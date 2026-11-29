/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SubquadraticBalance
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Magnitude variance and weight deviation control retained sign-column means. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean budget for retained sign columns -/

namespace SimpleGraph.LpHullGap

private theorem weighted_sign_mean_bound {m : ℕ} (hm : 0 < m)
    (w x e : Fin m → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hx : ∑ i, w i * x i = 0) (he : ∀ i, e i ^ 2 = 1)
    (hex : ∀ i, e i * |x i| = x i) {μ ω : ℝ} (hμ : 0 < μ)
    (hω : (∑ i, (w i - 1 / (m : ℝ)) ^ 2) ≤ ω) :
    |(∑ i, e i) / (m : ℝ)| ≤
      Real.sqrt (∑ i, w i * (|x i| - μ) ^ 2) / μ + Real.sqrt ((m : ℝ) * ω) := by
  let s := ∑ i, w i * e i
  let b := (∑ i, e i) / (m : ℝ)
  let V := ∑ i, w i * (|x i| - μ) ^ 2
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hcenter : (∑ i, w i * e i * (μ - |x i|)) = μ * s := by
    calc
      _ = ∑ i, (μ * (w i * e i) - w i * x i) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = μ * (w i * e i) - w i * (e i * |x i|) := by ring
          _ = _ := by rw [hex i]
      _ = μ * s := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx, sub_zero]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => w i * e i * (μ - |x i|))
    (f := w) (g := fun i => w i * (|x i| - μ) ^ 2)
    (fun i _ => hw₀ i) (fun i _ => mul_nonneg (hw₀ i) (sq_nonneg _))
    (fun i _ => by rw [mul_pow, mul_pow, he i]; nlinarith [sq_nonneg (w i)])
  rw [hcenter, hw, one_mul] at hc
  have hs : |s| ≤ Real.sqrt V / μ := by
    have hh : |μ * s| ≤ Real.sqrt V :=
      Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hc)
    rw [abs_mul, abs_of_pos hμ] at hh
    exact (le_div_iff₀ hμ).mpr (by nlinarith)
  have hchange : b - s = ∑ i, (1 / (m : ℝ) - w i) * e i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [b, s]
    ring
  have hd := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => 1 / (m : ℝ) - w i) e
  have hdev : (∑ i, (1 / (m : ℝ) - w i) ^ 2) ≤ ω := by
    calc
      _ = ∑ i, (w i - 1 / (m : ℝ)) ^ 2 := Finset.sum_congr rfl fun i _ => sub_sq_comm _ _
      _ ≤ ω := hω
  have hecount : (∑ i, e i ^ 2) = (m : ℝ) := by simp [he]
  rw [← hchange, hecount] at hd
  have hd' : (b - s) ^ 2 ≤ (m : ℝ) * ω :=
    hd.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hdev hm₀.le)
  have hr : |b - s| ≤ Real.sqrt ((m : ℝ) * ω) :=
    Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hd')
  calc
    |b| = |s + (b - s)| := by congr 1; ring
    _ ≤ |s| + |b - s| := abs_add_le _ _
    _ ≤ _ := add_le_add hs hr

/-- Weighted centering and a magnitude-variance budget control the Euclidean
mass of the retained sign-column means. The sign at zero is positive.
The threshold is arbitrary and the estimate holds for every exponent at least one. -/
theorem sign_column_mean_budget {m d : ℕ} (hm : 0 < m) {p θ v ω : ℝ}
    (hp : 1 ≤ p) (hθ : 0 < θ) (w : Fin m → ℝ)
    (x : Fin m → Fin d → ℝ) (B : Fin d → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (hB : ∀ j, 0 ≤ B j)
    (hx : ∀ j, ∑ i, w i * x i j = 0) (hbound : ∀ i j, |x i j| ≤ 1)
    (hv : (∑ j, B j * (∑ i, w i * (|x i j| - ∑ k, w k * |x k j|) ^ 2)) ≤ v)
    (hω : (∑ i, (w i - 1 / (m : ℝ)) ^ 2) ≤ ω)
    (hret : (∑ j, if θ ≤ ∑ i, w i * |x i j| then
      B j * (∑ i, w i * |x i j|) ^ p else 0) ≤ 2) :
    let μ := fun j => ∑ i, w i * |x i j|
    let e := fun i j => if 0 ≤ x i j then (1 : ℤ) else -1
    let B' := fun j => if θ ≤ μ j then B j * (μ j) ^ p else 0
    let b := fun j => (∑ i, (e i j : ℝ)) / (m : ℝ)
    let z := fun j => Real.sqrt ((m : ℝ) * B' j) / 2 * b j
    (∑ j, z j ^ 2) ≤ (m : ℝ) / 4 *
      (Real.sqrt (v / θ) + Real.sqrt (2 * (m : ℝ) * ω)) ^ 2 := by
  classical
  let μ (j : Fin d) := ∑ i, w i * |x i j|
  let e (i : Fin m) (j : Fin d) : ℤ := if 0 ≤ x i j then 1 else -1
  let R (j : Fin d) := if θ ≤ μ j then B j * (μ j) ^ p else 0
  let b (j : Fin d) := (∑ i, (e i j : ℝ)) / (m : ℝ)
  let V (j : Fin d) := ∑ i, w i * (|x i j| - μ j) ^ 2
  let f (j : Fin d) := if θ ≤ μ j then Real.sqrt (R j) * Real.sqrt (V j) / μ j else 0
  let g (j : Fin d) := Real.sqrt (R j) * Real.sqrt ((m : ℝ) * ω)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hω₀ : 0 ≤ ω := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans hω
  have hμ₀ (j : Fin d) : 0 ≤ μ j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (abs_nonneg _)
  have hμ₁ (j : Fin d) : μ j ≤ 1 := by
    calc
      _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hbound i j) (hw₀ i)
      _ = 1 := by simpa using hw
  have hV (j : Fin d) : 0 ≤ V j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (sq_nonneg _)
  have hR (j : Fin d) : 0 ≤ R j := by
    dsimp [R]
    split_ifs
    · exact mul_nonneg (hB j) (Real.rpow_nonneg (hμ₀ j) _)
    · rfl
  have hv₀ : 0 ≤ v := (Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (hV j)).trans hv
  have hf₀ (j : Fin d) : 0 ≤ f j := by
    dsimp [f]
    split_ifs with hj
    · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hμ₀ j)
    · rfl
  have hg₀ (j : Fin d) : 0 ≤ g j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsign (i : Fin m) (j : Fin d) : (e i j : ℝ) ^ 2 = 1 := by
    dsimp [e]
    split_ifs <;> norm_num
  have hsignx (i : Fin m) (j : Fin d) : (e i j : ℝ) * |x i j| = x i j := by
    dsimp [e]
    split_ifs with hi
    · simp [abs_of_nonneg hi]
    · simp [abs_of_neg (lt_of_not_ge hi)]
  have hpoint (j : Fin d) : Real.sqrt (R j) * |b j| ≤ f j + g j := by
    by_cases hj : θ ≤ μ j
    · have hμ : 0 < μ j := hθ.trans_le hj
      have hh := weighted_sign_mean_bound hm w (fun i => x i j) (fun i => (e i j : ℝ))
        hw₀ hw (hx j) (fun i => hsign i j) (fun i => hsignx i j) hμ hω
      have hs := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (R j))
      simpa only [f, g, hj, ite_true, mul_add, mul_div_assoc] using hs
    · simp [R, f, g, hj]
  have hfpoint (j : Fin d) : f j ^ 2 ≤ B j * V j / θ := by
    by_cases hj : θ ≤ μ j
    · have hμ : 0 < μ j := hθ.trans_le hj
      have hpμ : (μ j) ^ p ≤ μ j := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hμ (hμ₁ j) hp
      have hscale : θ * (μ j) ^ p ≤ (μ j) ^ 2 := by
        have ht := mul_le_mul_of_nonneg_left hpμ hθ.le
        have ht' := mul_le_mul_of_nonneg_right hj (hμ₀ j)
        nlinarith
      have heq : f j ^ 2 = B j * (μ j) ^ p * V j / (μ j) ^ 2 := by
        rw [show f j = Real.sqrt (R j) * Real.sqrt (V j) / μ j by simp only [f, hj, ite_true],
          div_pow, mul_pow, Real.sq_sqrt (hR j), Real.sq_sqrt (hV j)]
        simp only [R, hj, ite_true]
      rw [heq]
      apply (div_le_div_iff₀ (sq_pos_of_pos hμ) hθ).mpr
      have hs := mul_le_mul_of_nonneg_left hscale (mul_nonneg (hB j) (hV j))
      nlinarith
    · simp only [f, hj, ite_false, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact div_nonneg (mul_nonneg (hB j) (hV j)) hθ.le
  have hf : (∑ j, f j ^ 2) ≤ v / θ := by
    calc
      _ ≤ ∑ j, B j * V j / θ := Finset.sum_le_sum fun j _ => hfpoint j
      _ = (∑ j, B j * V j) / θ := by simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ v / θ := div_le_div_of_nonneg_right hv hθ.le
  have hg : (∑ j, g j ^ 2) ≤ 2 * (m : ℝ) * ω := by
    have heq (j : Fin d) : g j ^ 2 = R j * ((m : ℝ) * ω) := by
      dsimp [g]
      rw [mul_pow, Real.sq_sqrt (hR j), Real.sq_sqrt (mul_nonneg hm₀.le hω₀)]
    simp only [heq, ← Finset.sum_mul]
    change (∑ j, R j) ≤ 2 at hret
    nlinarith [mul_le_mul_of_nonneg_right hret (mul_nonneg hm₀.le hω₀)]
  have hcross : (∑ j, f j * g j) ≤ Real.sqrt (v / θ) * Real.sqrt (2 * (m : ℝ) * ω) := by
    exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g).trans
      (mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsum : (∑ j, R j * b j ^ 2) ≤
      (Real.sqrt (v / θ) + Real.sqrt (2 * (m : ℝ) * ω)) ^ 2 := by
    have hs : (∑ j, R j * b j ^ 2) ≤ ∑ j, (f j + g j) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hh := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        (add_nonneg (hf₀ j) (hg₀ j))).mpr (hpoint j)
      simpa only [mul_pow, Real.sq_sqrt (hR j), sq_abs] using hh
    have hexpand : (∑ j, (f j + g j) ^ 2) =
        (∑ j, f j ^ 2) + 2 * (∑ j, f j * g j) + ∑ j, g j ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hexpand] at hs
    nlinarith [Real.sq_sqrt (div_nonneg hv₀ hθ.le),
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm₀.le) hω₀)]
  change (∑ j, (Real.sqrt ((m : ℝ) * R j) / 2 * b j) ^ 2) ≤ _
  have hz (j : Fin d) : (Real.sqrt ((m : ℝ) * R j) / 2 * b j) ^ 2 =
      (m : ℝ) / 4 * (R j * b j ^ 2) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hm₀.le (hR j))]
    ring
  simp only [hz, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum (div_nonneg hm₀.le (by norm_num))

end SimpleGraph.LpHullGap
