/- GID: D5/S3/Analytic/Convexity/StieltjesDoublingRange
   generality: G
   mirror-B: D5/B/S3/Analytic/Convexity/StieltjesDoublingRange
   mirror-E: none(waiver:symbolic-proof-only)
   anchors: []
   utility: none
   digest: The exact set of pairs of values of a normalised finite Stieltjes mixture at a point and at a fixed multiple of it, with its equality case. -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace D5.S3.Analytic.Convexity.StieltjesDoublingRange

open Finset

/-- Nonnegative weights `p` with sum one at positions `t i ≥ 0`, not all of the weight being
at position zero. -/
def IsMixture {k : ℕ} (p t : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 ≤ t i) ∧ 0 < ∑ i, p i * t i

/-- The reading `F(w) = ∑ i, p i / (1 + w * t i)` of a finite mixture at `w`. -/
noncomputable def reading {k : ℕ} (p t : Fin k → ℝ) (w : ℝ) : ℝ :=
  ∑ i, p i / (1 + w * t i)

section Bounds

variable {k : ℕ} {p t : Fin k → ℝ} {Λ u : ℝ}

private theorem exists_atom (h : IsMixture p t) : ∃ i, 0 < p i ∧ 0 < t i := by
  obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (g := fun i => p i * t i) (by simpa using h.2.2.2)
  have hp : 0 < p i := (h.1 i).lt_of_ne fun e => by simp [← e] at hi
  exact ⟨i, hp, pos_of_mul_pos_right hi hp.le⟩

private theorem reading_pos (h : IsMixture p t) (hu : 0 < u) : 0 < reading p t u := by
  obtain ⟨i, hp, -⟩ := exists_atom h
  have hd (j : Fin k) : 0 < 1 + u * t j := by have := h.2.2.1 j; positivity
  exact sum_pos' (fun j _ => div_nonneg (h.1 j) (hd j).le)
    ⟨i, mem_univ i, div_pos hp (hd i)⟩

/-- Readings strictly decrease. -/
private theorem reading_lt (h : IsMixture p t) {w : ℝ} (hu : 0 ≤ u) (huw : u < w) :
    reading p t w < reading p t u := by
  obtain ⟨i, hp, hti⟩ := exists_atom h
  have hd (j : Fin k) : 0 < 1 + u * t j := by have := h.2.2.1 j; positivity
  refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
  · have := mul_le_mul_of_nonneg_right huw.le (h.2.2.1 j)
    exact div_le_div_of_nonneg_left (h.1 j) (hd j) (by linarith)
  · have := mul_lt_mul_of_pos_right huw hti
    exact div_lt_div_of_pos_left hp (hd i) (by linarith)

private theorem reading_lt_one (h : IsMixture p t) (hu : 0 < u) : reading p t u < 1 := by
  simpa [reading, h.2.1] using reading_lt h le_rfl hu

private theorem den_pos (hΛ : 1 < Λ) {z : ℝ} (hz : z ≤ 1) : 0 < Λ - (Λ - 1) * z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hΛ.le) (sub_nonneg.mpr hz)]

/-- The deviation of `z ↦ z / (Λ - (Λ - 1) z)` from its tangent at `y` is a square. -/
private theorem tangent_identity (hΛ : 1 < Λ) {s y : ℝ} (hs : 0 ≤ s) (hy : y ≤ 1) :
    1 / (1 + Λ * s) = y / (Λ - (Λ - 1) * y) +
      Λ / (Λ - (Λ - 1) * y) ^ 2 * (1 / (1 + s) - y) +
      Λ * (Λ - 1) * (1 - y * (1 + s)) ^ 2 /
        ((1 + s) * (1 + Λ * s) * (Λ - (Λ - 1) * y) ^ 2) := by
  have h1 : Λ - (Λ - 1) * y ≠ 0 := (den_pos hΛ hy).ne'
  have h2 : 1 + s ≠ 0 := by positivity
  have h3 : 1 + Λ * s ≠ 0 := by positivity
  generalize hD : Λ - (Λ - 1) * y = D at h1 ⊢
  field_simp
  rw [← hD]
  ring

/-- The excess of the second reading over the value for a single position is a weighted sum
of squares. -/
private theorem excess_eq (h : IsMixture p t) (hΛ : 1 < Λ) (hu : 0 < u) :
    reading p t (Λ * u) - reading p t u / (Λ - (Λ - 1) * reading p t u) =
      ∑ i, p i * (Λ * (Λ - 1) * (1 - reading p t u * (1 + u * t i)) ^ 2 /
        ((1 + u * t i) * (1 + Λ * (u * t i)) *
          (Λ - (Λ - 1) * reading p t u) ^ 2)) := by
  set y := reading p t u with hy
  have hy1 : y ≤ 1 := (reading_lt_one h hu).le
  have e : reading p t (Λ * u) = ∑ i, (p i * (y / (Λ - (Λ - 1) * y)) +
      Λ / (Λ - (Λ - 1) * y) ^ 2 * (p i / (1 + u * t i) - p i * y) +
      p i * (Λ * (Λ - 1) * (1 - y * (1 + u * t i)) ^ 2 /
        ((1 + u * t i) * (1 + Λ * (u * t i)) * (Λ - (Λ - 1) * y) ^ 2))) := by
    refine sum_congr rfl fun i _ => ?_
    have := tangent_identity hΛ (mul_nonneg hu.le (h.2.2.1 i)) hy1
    rw [mul_assoc, div_eq_mul_one_div, this]
    ring
  have hF : ∑ i, p i / (1 + u * t i) = y := rfl
  rw [e, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, ← sum_mul,
    h.2.1, hF]
  ring

private theorem excess_term_nonneg (h : IsMixture p t) (hΛ : 1 < Λ) (hu : 0 < u) (y : ℝ)
    (i : Fin k) : 0 ≤ p i * (Λ * (Λ - 1) * (1 - y * (1 + u * t i)) ^ 2 /
        ((1 + u * t i) * (1 + Λ * (u * t i)) * (Λ - (Λ - 1) * y) ^ 2)) := by
  have := h.2.2.1 i
  have := h.1 i
  have : 0 < Λ - 1 := sub_pos.mpr hΛ
  positivity

private theorem lower_bound (h : IsMixture p t) (hΛ : 1 < Λ) (hu : 0 < u) :
    reading p t u / (Λ - (Λ - 1) * reading p t u) ≤ reading p t (Λ * u) := by
  rw [← sub_nonneg, excess_eq h hΛ hu]
  exact sum_nonneg fun i _ => excess_term_nonneg h hΛ hu _ i

private theorem lower_eq_iff (h : IsMixture p t) (hΛ : 1 < Λ) (hu : 0 < u) :
    reading p t (Λ * u) = reading p t u / (Λ - (Λ - 1) * reading p t u) ↔
      ∀ i j, 0 < p i → 0 < p j → t i = t j := by
  have hd (j : Fin k) : 0 < 1 + u * t j := by have := h.2.2.1 j; positivity
  rw [← sub_eq_zero, excess_eq h hΛ hu,
    sum_eq_zero_iff_of_nonneg fun i _ => excess_term_nonneg h hΛ hu _ i]
  constructor
  · intro h0
    have key (i : Fin k) (hp : 0 < p i) : reading p t u * (1 + u * t i) = 1 := by
      have hm : 0 < Λ - 1 := sub_pos.mpr hΛ
      have hy := den_pos hΛ (reading_lt_one h hu).le
      have h3 : 0 < 1 + Λ * (u * t i) := by have := h.2.2.1 i; positivity
      have h1 := (mul_eq_zero.mp (h0 i (mem_univ i))).resolve_left hp.ne'
      rw [div_eq_zero_iff, or_iff_left (by have := hd i; positivity), mul_eq_zero,
        or_iff_right (by positivity), sq_eq_zero_iff] at h1
      linarith
    intro i j hi hj
    have h1 := mul_left_cancel₀ (reading_pos h hu).ne' ((key i hi).trans (key j hj).symm)
    exact mul_left_cancel₀ hu.ne' (add_left_cancel h1)
  · intro hc i _
    rcases (h.1 i).eq_or_lt with hp | hp
    · rw [← hp, zero_mul]
    · have hr : reading p t u = 1 / (1 + u * t i) := by
        calc reading p t u = ∑ j, p j * (1 / (1 + u * t i)) := sum_congr rfl fun j _ => by
              rcases (h.1 j).eq_or_lt with hq | hq
              · simp [← hq]
              · rw [hc j i hq hp, mul_one_div]
          _ = _ := by rw [← sum_mul, h.2.1, one_mul]
      rw [hr, one_div_mul_cancel (hd i).ne']
      simp

end Bounds

/-- Two positive positions, with weights `1 - y` and `y`, realise every pair in the region. -/
private theorem two_atoms {Λ u y v : ℝ} (hΛ : 1 < Λ) (hu : 0 < u) (hy0 : 0 < y) (hy1 : y < 1)
    (hv : y / (Λ - (Λ - 1) * y) ≤ v) (hvy : v < y) :
    ∃ p t : Fin 2 → ℝ, IsMixture p t ∧ (∀ i, 0 < p i ∧ 0 < t i) ∧
      reading p t u = y ∧ reading p t (Λ * u) = v := by
  have ha1 {θ : ℝ} (h0 : 0 ≤ θ) : y * (1 - θ) ≤ 1 := by nlinarith
  have hb1 {θ : ℝ} (h1 : θ ≤ 1) : y + (1 - y) * θ ≤ 1 := by nlinarith
  obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ : v ∈ (fun θ : ℝ =>
      (1 - y) * (y * (1 - θ) / (Λ - (Λ - 1) * (y * (1 - θ)))) +
        y * ((y + (1 - y) * θ) / (Λ - (Λ - 1) * (y + (1 - y) * θ)))) '' Set.Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one ?_ ⟨?_, ?_⟩
    · refine ((continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)).add
        (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)))
      · exact fun θ hθ => (den_pos hΛ (ha1 hθ.1)).ne'
      · exact fun θ hθ => (den_pos hΛ (hb1 hθ.2)).ne'
    · refine le_of_eq_of_le ?_ hv
      simp only [sub_zero, mul_one, mul_zero, add_zero]
      ring
    · refine hvy.le.trans_eq ?_
      simp
  have hθ1 : θ < 1 := h1.lt_of_ne fun e => by
    subst e
    simp at hθ
    exact hvy.ne' hθ
  have ha : 0 < y * (1 - θ) := mul_pos hy0 (sub_pos.mpr hθ1)
  have ha' : y * (1 - θ) < 1 := by nlinarith
  have hb : 0 < y + (1 - y) * θ := by nlinarith
  have hb' : y + (1 - y) * θ < 1 := by nlinarith
  have hpos {z : ℝ} (h : 0 < z) (h' : z < 1) : 0 < (1 / z - 1) / u :=
    div_pos (sub_pos.mpr ((one_lt_div h).mpr h')) hu
  have hz {z : ℝ} : 1 + u * ((1 / z - 1) / u) = 1 / z := by field_simp; ring
  have hΛz {z : ℝ} (h : 0 < z) (h' : z < 1) :
      1 + Λ * u * ((1 / z - 1) / u) = (Λ - (Λ - 1) * z) / z := by field_simp; ring
  have hs := hpos ha ha'
  have hs' := hpos hb hb'
  refine ⟨![1 - y, y], ![(1 / (y * (1 - θ)) - 1) / u, (1 / (y + (1 - y) * θ) - 1) / u],
    ⟨?_, by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [Fin.forall_fin_two, hy0.le, hy1.le]
  · exact Fin.forall_fin_two.mpr ⟨hs.le, hs'.le⟩
  · rw [Fin.sum_univ_two]
    exact add_pos (mul_pos (sub_pos.mpr hy1) hs) (mul_pos hy0 hs')
  · exact Fin.forall_fin_two.mpr ⟨⟨sub_pos.mpr hy1, hs⟩, hy0, hs'⟩
  · simp only [reading, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hz,
      div_div_eq_mul_div, div_one]
    ring
  · simp only [reading, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hΛz ha ha', hΛz hb hb', div_div_eq_mul_div]
    rw [← hθ]
    simp only [mul_div_assoc]

/-- **Exact range of two readings of a finite Stieltjes mixture.** Fix `Λ > 1` and `u > 0`,
and let `F(w) = ∑ i, p i / (1 + w * t i)` range over all mixtures.

* The pairs `(F(u), F(Λ u))` are exactly the pairs `(y, v)` with `0 < y < 1` and
  `y / (Λ - (Λ - 1) y) ≤ v < y`.
* Each of these pairs is attained by two atoms with positive weights and positive positions.
* Equality `F(Λ u) = F(u) / (Λ - (Λ - 1) F(u))` holds exactly when `t` is constant on the
  atoms of positive weight. -/
theorem doubling_reading_range {Λ u : ℝ} (hΛ : 1 < Λ) (hu : 0 < u) :
    (∀ y v : ℝ,
      (∃ (k : ℕ) (p t : Fin k → ℝ), IsMixture p t ∧
        reading p t u = y ∧ reading p t (Λ * u) = v) ↔
      0 < y ∧ y < 1 ∧ y / (Λ - (Λ - 1) * y) ≤ v ∧ v < y) ∧
    (∀ y v : ℝ, 0 < y → y < 1 → y / (Λ - (Λ - 1) * y) ≤ v → v < y →
      ∃ p t : Fin 2 → ℝ, IsMixture p t ∧ (∀ i, 0 < p i ∧ 0 < t i) ∧
        reading p t u = y ∧ reading p t (Λ * u) = v) ∧
    (∀ (k : ℕ) (p t : Fin k → ℝ), IsMixture p t →
      (reading p t (Λ * u) = reading p t u / (Λ - (Λ - 1) * reading p t u) ↔
        ∀ i j, 0 < p i → 0 < p j → t i = t j)) := by
  refine ⟨fun y v => ⟨?_, ?_⟩, fun y v h0 h1 h2 h3 => two_atoms hΛ hu h0 h1 h2 h3,
    fun k p t h => lower_eq_iff h hΛ hu⟩
  · rintro ⟨k, p, t, h, rfl, rfl⟩
    exact ⟨reading_pos h hu, reading_lt_one h hu, lower_bound h hΛ hu,
      reading_lt h hu.le (lt_mul_of_one_lt_left hu hΛ)⟩
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨p, t, h, -, hr⟩ := two_atoms hΛ hu h0 h1 h2 h3
    exact ⟨2, p, t, h, hr⟩

end D5.S3.Analytic.Convexity.StieltjesDoublingRange
