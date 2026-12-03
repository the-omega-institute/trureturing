/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SubquadraticRadius
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scalar variance control and a parity obstruction for subquadratic hull radii. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.BasicRadius
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SubquadraticDefect
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.GramDefect
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The hull-radius saving between one and two -/

namespace SimpleGraph.LpHullGap

private theorem gram_square_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) :
    (∑ i, ∑ j, (∑ k, v i k * v j k) ^ 2) =
      ∑ k, ∑ l, (∑ i, v i k * v i l) ^ 2 := by
  simp_rw [pow_two, Finset.sum_mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, (v i k * v i l) * (v j k * v j l) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ i, ∑ k, ∑ j, ∑ l, (v i k * v i l) * (v j k * v j l) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, (v i k * v i l) * (v j k * v j l) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∑ i, ∑ l, ∑ j, (v i k * v i l) * (v j k * v j l) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm

/-- For a square array the two Gram products have equal squared Frobenius
error from a scalar identity. Zero columns are allowed. -/
theorem square_gram_defect_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ι → ℝ) (a : ℝ) :
    (∑ i, ∑ j, ((∑ k, v i k * v j k) - if i = j then a else 0) ^ 2) =
      ∑ k, ∑ l, ((∑ i, v i k * v i l) - if k = l then a else 0) ^ 2 := by
  have expand (g : ι → ι → ℝ) :
      (∑ i, ∑ j, (g i j - if i = j then a else 0) ^ 2) =
        (∑ i, ∑ j, g i j ^ 2) - 2 * a * (∑ i, g i i) + Fintype.card ι * a ^ 2 := by
    have he (i j : ι) :
        (g i j - if i = j then a else 0) ^ 2 =
          g i j ^ 2 - (if i = j then 2 * a * g i j else 0) +
            if i = j then a ^ 2 else 0 := by
      split_ifs <;> ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [Finset.mul_sum]
  rw [expand, expand, gram_square_sum]
  have ht : (∑ i, ∑ k, v i k * v i k) = ∑ k, ∑ i, v i k * v i k := Finset.sum_comm
  rw [ht]

private def minusCount {m : ℕ} (e : Fin m → ℤ) : ℤ :=
  ∑ i, if e i = -1 then 1 else 0

private theorem sign_dot_formula {m : ℕ} (e f : Fin m → ℤ)
    (he : ∀ i, e i = 1 ∨ e i = -1) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (∑ i, e i * f i) = (m : ℤ) - 2 * (minusCount e + minusCount f) +
      4 * (∑ i, if e i = -1 ∧ f i = -1 then (1 : ℤ) else 0) := by
  have h (i : Fin m) : e i * f i =
      1 - 2 * ((if e i = -1 then (1 : ℤ) else 0) +
        (if f i = -1 then (1 : ℤ) else 0)) +
        4 * (if e i = -1 ∧ f i = -1 then (1 : ℤ) else 0) := by
    rcases he i with h | h <;> rcases hf i with h' | h' <;> norm_num [h, h']
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [minusCount, Finset.sum_add_distrib]

private theorem sign_dot_sq_odd {m : ℕ} (hm : m % 2 = 1) (e f : Fin m → ℤ)
    (he : ∀ i, e i = 1 ∨ e i = -1) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (1 : ℝ) ≤ (∑ i, (e i : ℝ) * f i) ^ 2 := by
  have h := sign_dot_formula e f he hf
  have hmod : (m : ℤ) % 2 = 1 := by omega
  have hne : (∑ i, e i * f i) ≠ 0 := by omega
  have hsq : (1 : ℤ) ≤ (∑ i, e i * f i) ^ 2 := by
    rcases (show (∑ i, e i * f i) ≤ -1 ∨ 1 ≤ (∑ i, e i * f i) by omega) with h | h <;>
      nlinarith
  exact_mod_cast hsq

private theorem sign_dot_sq_even {m : ℕ} (hm : m % 4 = 2) (e f : Fin m → ℤ)
    (he : ∀ i, e i = 1 ∨ e i = -1) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hclass : minusCount e % 2 = minusCount f % 2) :
    (4 : ℝ) ≤ (∑ i, (e i : ℝ) * f i) ^ 2 := by
  have h := sign_dot_formula e f he hf
  have hmod : (m : ℤ) % 4 = 2 := by omega
  have hsep : (∑ i, e i * f i) ≤ -2 ∨ 2 ≤ (∑ i, e i * f i) := by omega
  have hsq : (4 : ℤ) ≤ (∑ i, e i * f i) ^ 2 := by rcases hsep with h | h <;> nlinarith
  exact_mod_cast hsq

private theorem same_class_mass {m : ℕ} (c : Fin m → Bool) :
    (m : ℝ) * (m - 2) / 2 ≤
      ∑ i, ∑ j, if i = j then 0 else if c i = c j then (1 : ℝ) else 0 := by
  let t (i : Fin m) : ℝ := if c i then 1 else -1
  have he (i j : Fin m) : (if c i = c j then (1 : ℝ) else 0) = (1 + t i * t j) / 2 := by
    cases hi : c i <;> cases hj : c j <;> norm_num [t, hi, hj]
  have hoff (i j : Fin m) :
      (if i = j then 0 else if c i = c j then (1 : ℝ) else 0) =
        (if c i = c j then (1 : ℝ) else 0) - if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [hij]
  simp_rw [hoff, he]
  simp only [Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith [sq_nonneg (∑ i, t i)]

/-- Normalized squared correlations of a square sign array have uniform
positive mass when the order is at least six and is not divisible by four. -/
theorem sign_correlation_mass {m : ℕ} (hm : 6 ≤ m) (hmod : m % 4 ≠ 0)
    (e : Fin m → Fin m → ℤ) (he : ∀ i j, e i j = 1 ∨ e i j = -1) :
    (5 / 6 : ℝ) ≤ ∑ j, ∑ k, if j = k then 0 else
      ((∑ i, (e i j : ℝ) * e i k) / m) ^ 2 := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm₆ : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (5 / 6 : ℝ) * m ^ 2 ≤
      ∑ j, ∑ k, if j = k then 0 else (∑ i, (e i j : ℝ) * e i k) ^ 2 := by
    by_cases hodd : m % 2 = 1
    · have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        Finset.sum_le_sum (s := Finset.univ) fun k _ =>
          (show (if j = k then (0 : ℝ) else 1) ≤
              if j = k then 0 else (∑ i, (e i j : ℝ) * e i k) ^ 2 by
            split_ifs
            · rfl
            · exact sign_dot_sq_odd hodd (fun i => e i j) (fun i => e i k)
                (fun i => he i j) (fun i => he i k))
      have hcount : (∑ j : Fin m, ∑ k : Fin m, if j = k then (0 : ℝ) else 1) = m * (m - 1) := by
        have hrow (j : Fin m) : (∑ k : Fin m, if j = k then (0 : ℝ) else 1) = m - 1 := by
          have h (k : Fin m) : (if j = k then (0 : ℝ) else 1) = 1 - if j = k then 1 else 0 := by
            split_ifs <;> norm_num
          simp_rw [h]
          simp [Finset.sum_sub_distrib]
        simp_rw [hrow]
        simp [mul_sub]
      rw [hcount] at hh
      nlinarith
    · have hm₂ : m % 4 = 2 := by omega
      let c (j : Fin m) : Bool := decide (minusCount (fun i => e i j) % 2 = 0)
      have hc (j k : Fin m) (h : c j = c k) :
          minusCount (fun i => e i j) % 2 = minusCount (fun i => e i k) % 2 := by
        simp only [c, decide_eq_decide] at h
        by_cases hj : minusCount (fun i => e i j) % 2 = 0
        · have hk := h.mp hj
          omega
        · have hk : minusCount (fun i => e i k) % 2 ≠ 0 := fun hk => hj (h.mpr hk)
          omega
      have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        Finset.sum_le_sum (s := Finset.univ) fun k _ =>
          (show 4 * (if j = k then 0 else if c j = c k then (1 : ℝ) else 0) ≤
              if j = k then 0 else (∑ i, (e i j : ℝ) * e i k) ^ 2 by
            by_cases hjk : j = k
            · simp [hjk]
            · simp only [ite_eq_right hjk]
              by_cases h : c j = c k
              · simpa [h] using sign_dot_sq_even hm₂ (fun i => e i j) (fun i => e i k)
                  (fun i => he i j) (fun i => he i k) (hc j k h)
              · simp [h, sq_nonneg])
      simp only [← Finset.mul_sum] at hh
      have hclass := same_class_mass c
      nlinarith
  have heq : (∑ j, ∑ k, if j = k then (0 : ℝ) else
        ((∑ i, (e i j : ℝ) * e i k) / m) ^ 2) =
      (∑ j, ∑ k, if j = k then 0 else (∑ i, (e i j : ℝ) * e i k) ^ 2) / m ^ 2 := by
    simp_rw [div_pow, Finset.sum_div, ite_div, zero_div]
  rw [heq]
  exact (le_div_iff₀ (sq_pos_of_pos hm₀)).mpr hs

/-- A square sign array with arbitrary real column scales stays a definite
squared Frobenius distance from the half-identity. -/
theorem scaled_sign_gram_defect {m : ℕ} (hm : 6 ≤ m) (hmod : m % 4 ≠ 0)
    (e : Fin m → Fin m → ℤ) (he : ∀ i j, e i j = 1 ∨ e i j = -1)
    (t : Fin m → ℝ) :
    (5 / 44 : ℝ) ≤ ∑ j, ∑ k,
      ((∑ i, (t j * e i j) * (t k * e i k)) - if j = k then 1 / 2 else 0) ^ 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let a (j : Fin m) := (m : ℝ) * t j ^ 2
  let ρ (j k : Fin m) := (∑ i, (e i j : ℝ) * e i k) / m
  let S := ∑ j, ∑ k, if j = k then 0 else ρ j k ^ 2
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hS : (5 / 6 : ℝ) ≤ S := sign_correlation_mass hm hmod e he
  have hbound := gram_defect_lower a ρ (fun j => mul_nonneg hm₀.le (sq_nonneg _))
  change S / (4 * (1 + S)) ≤ _ at hbound
  have hl : (5 / 44 : ℝ) ≤ S / (4 * (1 + S)) := by
    apply (le_div_iff₀ (by linarith : 0 < 4 * (1 + S))).mpr
    linarith
  have hdot (j k : Fin m) : (∑ i, (t j * e i j) * (t k * e i k)) =
      t j * t k * (∑ i, (e i j : ℝ) * e i k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdiag (j : Fin m) : (∑ i, (t j * e i j) * (t j * e i j)) = a j := by
    have hs (i : Fin m) : (e i j : ℝ) * e i j = 1 := by
      rcases he i j with h | h <;> norm_num [h]
    rw [hdot]
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [a]
    ring
  have hoff (j k : Fin m) : (t j * t k * (∑ i, (e i j : ℝ) * e i k)) ^ 2 =
      a j * a k * ρ j k ^ 2 := by
    dsimp [a, ρ]
    field_simp [hm₀.ne']
  have heq (j k : Fin m) :
      ((∑ i, (t j * e i j) * (t k * e i k)) - if j = k then 1 / 2 else 0) ^ 2 =
        (if j = k then (a j - 1 / 2) ^ 2 else 0) +
          if j = k then 0 else a j * a k * ρ j k ^ 2 := by
    by_cases hjk : j = k
    · subst k
      simp only [ite_true, hdiag, add_zero]
    · simp only [ite_false, hjk, sub_zero, zero_add, hdot, hoff]
  simp_rw [heq, Finset.sum_add_distrib]
  simpa using hl.trans hbound

private theorem sum_sq_triangle {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hf : (∑ i, f i ^ 2) ≤ E ^ 2) (hg : (∑ i, g i ^ 2) ≤ F ^ 2) :
    (∑ i, (f i + g i) ^ 2) ≤ (E + F) ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hp := mul_le_mul hf hg
    (Finset.sum_nonneg fun i _ => sq_nonneg (g i)) (sq_nonneg E)
  have hx : (∑ i, f i * g i) ≤ E * F :=
    le_of_sq_le_sq (by simpa [mul_pow] using hc.trans hp) (mul_nonneg hE hF)
  have he : (∑ i, (f i + g i) ^ 2) =
      (∑ i, f i ^ 2) + 2 * (∑ i, f i * g i) + ∑ i, g i ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [he]
  nlinarith

/-- The centered Gram block changes by a rank-one matrix when the column
means are restored. This bound includes the two new off-diagonal blocks. -/
theorem gram_augmentation_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι → ℝ) (z : ι → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hg : (∑ i, ∑ j, (g i j - if i = j then 1 / 2 else 0) ^ 2) ≤ E ^ 2) :
    (∑ i, ∑ j, (g i j + z i * z j - if i = j then 1 / 2 else 0) ^ 2) +
        (∑ i, z i ^ 2) ≤ (E + ∑ i, z i ^ 2) ^ 2 + ∑ i, z i ^ 2 := by
  have hr : (∑ i, ∑ j, (z i * z j) ^ 2) = (∑ i, z i ^ 2) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  have h := sum_sq_triangle
    (fun a : ι × ι => g a.1 a.2 - if a.1 = a.2 then 1 / 2 else 0)
    (fun a : ι × ι => z a.1 * z a.2) hE (Finset.sum_nonneg fun i _ => sq_nonneg (z i))
    (by simpa only [Fintype.sum_prod_type] using hg)
    (by simpa only [Fintype.sum_prod_type] using hr.le)
  simp only [Fintype.sum_prod_type] at h
  have he (i j : ι) : g i j + z i * z j - (if i = j then (1 / 2 : ℝ) else 0) =
      (g i j - if i = j then 1 / 2 else 0) + z i * z j := by ring
  simp_rw [he]
  exact add_le_add h le_rfl

private theorem binary_budget {m h E Z : ℝ} (hm : 6 ≤ m) (hh : 0 < h)
    (hh₁ : h ≤ 1 / 4) (hE₀ : 0 ≤ E) (hZ₀ : 0 ≤ Z)
    (hE : E ≤ (m / (97 / 100)) *
        Real.sqrt (2 * (h / (280 * m ^ 2)) / ((67 / 100) ^ 2 * (1 / 4) * h)) +
      m ^ 2 * (h / (280 * m ^ 2)) / (2 * (1 / 4) * h * (97 / 100) * (1 - 67 / 100) ^ 2) +
      m ^ 2 * (h / (280 * m ^ 2)) / (2 * (97 / 100) ^ 2))
    (hZ : Z ≤ m / 4 *
        (Real.sqrt ((h / (280 * m ^ 2)) / ((1 / 4) * h * (67 / 100))) +
          Real.sqrt (2 * m * (h / (280 * m ^ 2)))) ^ 2) :
    (E + Z) ^ 2 + Z < 5 / 44 := by
  have hm₀ : 0 < m := by linarith
  have hm₂ : 0 < m ^ 2 := sq_pos_of_pos hm₀
  have hroot : Real.sqrt (2 * (h / (280 * m ^ 2)) /
      ((67 / 100) ^ 2 * (1 / 4) * h)) ≤ (521 / 2000) * (97 / 100) / m := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have he : 2 * (h / (280 * m ^ 2)) / ((67 / 100) ^ 2 * (1 / 4) * h) =
        (2 / (280 * (67 / 100) ^ 2 * (1 / 4))) / m ^ 2 := by
      field_simp [hm₀.ne', hh.ne']
    rw [he]
    simpa only [div_pow] using div_le_div_of_nonneg_right
      (show (2 / (280 * (67 / 100) ^ 2 * (1 / 4)) : ℝ) ≤
        ((521 / 2000) * (97 / 100)) ^ 2 by norm_num) hm₂.le
  have hE' : E ≤ 329 / 1000 := by
    have hs := mul_le_mul_of_nonneg_left hroot (div_nonneg hm₀.le (by norm_num : (0 : ℝ) ≤ 97 / 100))
    have he : (m / (97 / 100)) * ((521 / 2000) * (97 / 100) / m) = (521 / 2000 : ℝ) := by
      field_simp [hm₀.ne']
    rw [he] at hs
    have hsecond : m ^ 2 * (h / (280 * m ^ 2)) /
        (2 * (1 / 4) * h * (97 / 100) * (1 - 67 / 100) ^ 2) =
        (1 / (560 * (1 / 4) * (97 / 100) * (1 - 67 / 100) ^ 2) : ℝ) := by
      field_simp [hm₀.ne', hh.ne']
      ring
    have hthird : m ^ 2 * (h / (280 * m ^ 2)) / (2 * (97 / 100) ^ 2) =
        h / (560 * (97 / 100) ^ 2) := by
      field_simp [hm₀.ne']
      ring
    rw [hsecond, hthird] at hE
    norm_num at hE
    linarith
  have hroot₁ : Real.sqrt ((h / (280 * m ^ 2)) / ((1 / 4) * h * (67 / 100))) ≤
      (147 / 1000) / m := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have he : (h / (280 * m ^ 2)) / ((1 / 4) * h * (67 / 100)) =
        (1 / (280 * (1 / 4) * (67 / 100))) / m ^ 2 := by
      field_simp [hm₀.ne', hh.ne']
    rw [he, div_pow]
    exact div_le_div_of_nonneg_right (by norm_num) hm₂.le
  have hroot₂ : Real.sqrt (2 * m * (h / (280 * m ^ 2))) ≤ (43 / 1000) / Real.sqrt m := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have he : 2 * m * (h / (280 * m ^ 2)) = (h / 140) / m := by
      field_simp [hm₀.ne']
      ring
    rw [he, div_pow, Real.sq_sqrt hm₀.le]
    exact div_le_div_of_nonneg_right (by linarith) hm₀.le
  have hsqrt : (2449 / 1000 : ℝ) ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by norm_num) hm₀.le).mpr
    nlinarith
  have hnorm : Real.sqrt m *
      (Real.sqrt ((h / (280 * m ^ 2)) / ((1 / 4) * h * (67 / 100))) +
        Real.sqrt (2 * m * (h / (280 * m ^ 2)))) ≤ 207 / 2000 := by
    have h₁ := mul_le_mul_of_nonneg_left hroot₁ (Real.sqrt_nonneg m)
    have h₂ := mul_le_mul_of_nonneg_left hroot₂ (Real.sqrt_nonneg m)
    have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm₀
    have he₁ : Real.sqrt m * ((147 / 1000) / m) = (147 / 1000) / Real.sqrt m := by
      field_simp [hs.ne', hm₀.ne']
      nlinarith [Real.sq_sqrt hm₀.le]
    have he₂ : Real.sqrt m * ((43 / 1000) / Real.sqrt m) = (43 / 1000 : ℝ) := by
      field_simp [hs.ne']
    rw [he₁] at h₁
    rw [he₂] at h₂
    have hdiv : (147 / 1000 : ℝ) / Real.sqrt m ≤ (147 / 1000) / (2449 / 1000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt
    linarith
  have hZ' : Z ≤ 27 / 10000 := by
    have hbase : 0 ≤ Real.sqrt m *
        (Real.sqrt ((h / (280 * m ^ 2)) / ((1 / 4) * h * (67 / 100))) +
          Real.sqrt (2 * m * (h / (280 * m ^ 2)))) := by positivity
    have hsq := (sq_le_sq₀ hbase (by norm_num : (0 : ℝ) ≤ 207 / 2000)).mpr hnorm
    rw [mul_pow, Real.sq_sqrt hm₀.le] at hsq
    nlinarith
  have hs : 0 ≤ E + Z := add_nonneg hE₀ hZ₀
  have hb : E + Z ≤ 3317 / 10000 := by linarith
  nlinarith

/-- Quantitative parity obstruction at the subquadratic saving budget.
The error premise is on the row Gram product, so a separate rank or spectral
argument is unnecessary. All column scales, including zero, are admitted. -/
theorem subquadratic_binary_obstruction {m : ℕ} (hm : 6 ≤ m) (hmod : m % 4 ≠ 0)
    (e : Fin m → Fin m → ℤ) (he : ∀ i j, e i j = 1 ∨ e i j = -1)
    (t : Fin m → ℝ) {h E Z : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1 / 4)
    (hE₀ : 0 ≤ E) (hZ₀ : 0 ≤ Z)
    (hE : E ≤ ((m : ℝ) / (97 / 100)) *
        Real.sqrt (2 * (h / (280 * (m : ℝ) ^ 2)) / ((67 / 100) ^ 2 * (1 / 4) * h)) +
      (m : ℝ) ^ 2 * (h / (280 * (m : ℝ) ^ 2)) /
        (2 * (1 / 4) * h * (97 / 100) * (1 - 67 / 100) ^ 2) +
      (m : ℝ) ^ 2 * (h / (280 * (m : ℝ) ^ 2)) / (2 * (97 / 100) ^ 2))
    (hZ : Z ≤ (m : ℝ) / 4 *
        (Real.sqrt ((h / (280 * (m : ℝ) ^ 2)) / ((1 / 4) * h * (67 / 100))) +
          Real.sqrt (2 * m * (h / (280 * (m : ℝ) ^ 2)))) ^ 2)
    (herr : (∑ i, ∑ j,
        ((∑ k, (t k * e i k) * (t k * e j k)) - if i = j then 1 / 2 else 0) ^ 2) ≤
          (E + Z) ^ 2 + Z) : False := by
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hbudget := binary_budget hm' hh hh₁ hE₀ hZ₀ hE hZ
  have hlower := scaled_sign_gram_defect hm hmod e he t
  have heq := square_gram_defect_eq (fun i k => t k * (e i k : ℝ)) (1 / 2)
  rw [heq] at herr
  linarith

open private pair_product_sum from
  D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ScalarPairCost

private theorem normalized_scalar_defect {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (w x : ι → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hx : ∑ i, w i * x i = 0) (hbound : ∀ i, |x i| ≤ 1) :
    (p - 1) * (2 - p) / 4 *
        (∑ i, w i * (|x i| - ∑ j, w j * |x j|) ^ 2) ≤
      (2 : ℝ) ^ (-p) * (∑ i, ∑ j, w i * w j * |x i - x j| ^ p) -
        (1 / 2) * ∑ i, w i * |x i| ^ p := by
  let μ := ∑ i, w i * |x i|
  let y (i : ι) := |x i| - μ
  have hy : ∑ i, w i * y i = 0 := by
    simp [y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, μ]
  have hvar := pair_product_sum w y y hw hy
  have he (i j : ι) : (y i - y j) * (y i - y j) = (|x i| - |x j|) ^ 2 := by
    dsimp [y]
    ring
  simp only [he, ← pow_two] at hvar
  have h := scalar_pair_cost_defect hp hp₂ (by norm_num : (0 : ℝ) < 1) w x hw₀ hw hx hbound
  simp only [Real.one_rpow, mul_one, hvar] at h
  have hscale := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-p))
  have h₁ : (2 : ℝ) ^ (-p) * 2 ^ (p - 3) = 1 / 8 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -p + (p - 3) = -3 by ring]
    norm_num
  have h₂ : (2 : ℝ) ^ (-p) * 2 ^ (p - 1) = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -p + (p - 1) = -1 by ring]
    norm_num
  change (p - 1) * (2 - p) / 4 * (∑ i, w i * y i ^ 2) ≤ _
  have he₁ : (2 : ℝ) ^ (-p) *
      ((p - 1) * (2 - p) * 2 ^ (p - 3) * (2 * ∑ i, w i * y i ^ 2)) =
        (p - 1) * (2 - p) / 4 * (∑ i, w i * y i ^ 2) := by
    calc
      _ = (p - 1) * (2 - p) * ((2 : ℝ) ^ (-p) * 2 ^ (p - 3)) *
          (2 * ∑ i, w i * y i ^ 2) := by ring
      _ = _ := by rw [h₁]; ring
  have he₂ : (2 : ℝ) ^ (-p) *
      ((∑ i, ∑ j, w i * w j * |x i - x j| ^ p) - 2 ^ (p - 1) * ∑ i, w i * |x i| ^ p) =
        (2 : ℝ) ^ (-p) * (∑ i, ∑ j, w i * w j * |x i - x j| ^ p) -
          (1 / 2) * ∑ i, w i * |x i| ^ p := by
    rw [mul_sub, ← mul_assoc, h₂]
  rw [he₁, he₂] at hscale
  exact hscale

/-- Near equality forces all site weights close to uniform and controls the
sum of the coordinate magnitude variances. Coordinates are normalized to
the unit interval before applying the scalar defect. -/
theorem near_extremal_scalar_control {m d : ℕ} (hm : 6 ≤ m) {p : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (w : Fin m → ℝ)
    (x : Fin m → Fin d → ℝ) (B : Fin d → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (hB : ∀ j, 0 ≤ B j)
    (hx : ∀ j, ∑ i, w i * x i j = 0) (hbound : ∀ i j, |x i j| ≤ 1)
    (hpair : (2 : ℝ) ^ (-p) *
        (∑ j, B j * (∑ i, ∑ k, w i * w k * |x i j - x k j| ^ p)) ≤ 1 - ∑ i, w i ^ 2)
    (hnear : 1 - 1 / (m : ℝ) -
        (1 / 2) * (∑ j, B j * (∑ i, w i * |x i j| ^ p)) ≤
          (p - 1) * (2 - p) / (280 * (m : ℝ) ^ 2)) :
    (∀ i, (97 / 100 : ℝ) / m ≤ w i) ∧
      (p - 1) * (2 - p) / 4 *
          (∑ j, B j * (∑ i, w i * (|x i j| - ∑ k, w k * |x k j|) ^ 2)) ≤
        (p - 1) * (2 - p) / (280 * (m : ℝ) ^ 2) ∧
      (∑ i, (w i - 1 / (m : ℝ)) ^ 2) ≤ (p - 1) * (2 - p) / (280 * (m : ℝ) ^ 2) ∧
      (1 - ∑ i, w i ^ 2) -
          (2 : ℝ) ^ (-p) *
            (∑ j, B j * (∑ i, ∑ k, w i * w k * |x i j - x k j| ^ p)) ≤
        (p - 1) * (2 - p) / (280 * (m : ℝ) ^ 2) ∧
      (∑ j, B j * (∑ i, w i * |x i j| ^ p)) ≤ 2 := by
  let h := (p - 1) * (2 - p)
  let τ := h / (280 * (m : ℝ) ^ 2)
  let V := ∑ j, B j * (∑ i, w i * (|x i j| - ∑ k, w k * |x k j|) ^ 2)
  let P := (2 : ℝ) ^ (-p) *
    (∑ j, B j * (∑ i, ∑ k, w i * w k * |x i j - x k j| ^ p))
  let L := (1 / 2 : ℝ) * (∑ j, B j * (∑ i, w i * |x i j| ^ p))
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh : 0 < h := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hp₂)
  have hh₁ : h ≤ 1 / 4 := by dsimp [h]; nlinarith [sq_nonneg (p - 3 / 2)]
  have hV : 0 ≤ V := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hB j) (Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (sq_nonneg _))
  have hdefect : h / 4 * V ≤ P - L := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left
        (normalized_scalar_defect hp hp₂ w (fun i => x i j) hw₀ hw (hx j) (fun i => hbound i j)) (hB j)
    dsimp [P, L, V, h]
    simpa only [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub,
      mul_assoc, mul_left_comm, mul_comm] using hs
  have hweight : (∑ i, w i ^ 2) - 1 / (m : ℝ) ≤ τ := by
    change P ≤ 1 - ∑ i, w i ^ 2 at hpair
    change 1 - 1 / (m : ℝ) - L ≤ τ at hnear
    have hn := mul_nonneg (div_nonneg hh.le (by norm_num : (0 : ℝ) ≤ 4)) hV
    linarith
  have huniform : 1 / (m : ℝ) ≤ ∑ i, w i ^ 2 := by
    have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun _ => (1 : ℝ))
    simp only [mul_one, hw, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    exact (div_le_iff₀ hm₀).mpr hs
  have hvariance : h / 4 * V ≤ τ := by
    change P ≤ 1 - ∑ i, w i ^ 2 at hpair
    change 1 - 1 / (m : ℝ) - L ≤ τ at hnear
    linarith
  have heq : (∑ i, (w i - 1 / (m : ℝ)) ^ 2) = (∑ i, w i ^ 2) - 1 / (m : ℝ) := by
    have he (i : Fin m) : (w i - 1 / (m : ℝ)) ^ 2 =
        w i ^ 2 - (2 / (m : ℝ)) * w i + 1 / (m : ℝ) ^ 2 := by ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hw, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm₀.ne']
    ring
  have hLle : L ≤ P := by
    linarith only [hdefect, mul_nonneg (div_nonneg hh.le (by norm_num : (0 : ℝ) ≤ 4)) hV]
  have hgap : (1 - ∑ i, w i ^ 2) - P ≤ τ := by
    change 1 - 1 / (m : ℝ) - L ≤ τ at hnear
    linarith
  have hLcap : (∑ j, B j * (∑ i, w i * |x i j| ^ p)) ≤ 2 := by
    change P ≤ 1 - ∑ i, w i ^ 2 at hpair
    have hw₂ : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change L ≤ P at hLle
    dsimp [L] at hLle
    linarith
  refine ⟨?_, hvariance, heq.le.trans hweight, hgap, hLcap⟩
  intro i
  have hi := (Finset.single_le_sum (fun j _ => sq_nonneg (w j - 1 / (m : ℝ)))
    (Finset.mem_univ i)).trans (heq.le.trans hweight)
  have hs := mul_le_mul_of_nonneg_left hi (sq_nonneg (m : ℝ))
  have he₁ : (m : ℝ) ^ 2 * (w i - 1 / (m : ℝ)) ^ 2 = ((m : ℝ) * w i - 1) ^ 2 := by
    field_simp [hm₀.ne']
  have he₂ : (m : ℝ) ^ 2 * τ = h / 280 := by
    dsimp [τ]
    field_simp [hm₀.ne']
  rw [he₁, he₂] at hs
  have ha : |(m : ℝ) * w i - 1| ≤ 3 / 100 :=
    abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  exact (div_le_iff₀ hm₀).mpr (by linarith [(abs_le.mp ha).1])

/-- The binary columns retained at magnitude threshold `67/100` have total
powered weight at most two and total unpowered weight at most `2/(67/100)^2`. -/
theorem retained_coordinate_mass {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (w : ι → ℝ) (x : ι → κ → ℝ) (B : κ → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (hB : ∀ j, 0 ≤ B j)
    (hx : ∀ i j, |x i j| ≤ 1)
    (hcost : (∑ j, B j * (∑ i, w i * |x i j| ^ p)) ≤ 2) :
    let μ := fun j => ∑ i, w i * |x i j|
    ((∑ j, if 67 / 100 ≤ μ j then B j * (μ j) ^ p else 0) ≤ 2) ∧
      ((∑ j, if 67 / 100 ≤ μ j then B j else 0) ≤ 2 / (67 / 100 : ℝ) ^ 2) := by
  classical
  dsimp only
  let μ (j : κ) := ∑ i, w i * |x i j|
  have hμ₀ (j : κ) : 0 ≤ μ j := Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (abs_nonneg _)
  have hμ₁ (j : κ) : μ j ≤ 1 := by
    calc
      _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hx i j) (hw₀ i)
      _ = 1 := by simpa using hw
  have hjensen (j : κ) : (μ j) ^ p ≤ ∑ i, w i * |x i j| ^ p := by
    simpa only [smul_eq_mul] using (convexOn_rpow hp).map_sum_le
      (t := Finset.univ) (w := w) (p := fun i => |x i j|)
      (fun i _ => hw₀ i) hw (fun i _ => by change 0 ≤ |x i j|; exact abs_nonneg _)
  have hret : (∑ j, if 67 / 100 ≤ μ j then B j * (μ j) ^ p else 0) ≤ 2 := by
    apply (Finset.sum_le_sum (s := Finset.univ) (g := fun j => B j * (∑ i, w i * |x i j| ^ p)) ?_).trans hcost
    intro j _
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hjensen j) (hB j)
    · exact mul_nonneg (hB j)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (Real.rpow_nonneg (abs_nonneg _) _))
  refine ⟨hret, ?_⟩
  have hmass : (67 / 100 : ℝ) ^ 2 * (∑ j, if 67 / 100 ≤ μ j then B j else 0) ≤
      ∑ j, if 67 / 100 ≤ μ j then B j * (μ j) ^ p else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    split_ifs with hj
    · have hpos : 0 < μ j := by linarith
      have hsq : (67 / 100 : ℝ) ^ 2 ≤ (μ j) ^ 2 :=
        (sq_le_sq₀ (by norm_num) (hμ₀ j)).mpr hj
      have hpow : (μ j) ^ 2 ≤ (μ j) ^ p := by
        simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_ge hpos (hμ₁ j) hp₂
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hsq.trans hpow) (hB j)
    · simp
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < (67 / 100) ^ 2)).mpr (by linarith)

/-- A normalized coordinate discarded below magnitude `67/100` spends a
fixed amount of the magnitude-variance budget, since some label attains one. -/
theorem discarded_coordinate_mass {m d : ℕ} (hm : 0 < m)
    (w : Fin m → ℝ) (x : Fin m → Fin d → ℝ) (B : Fin d → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hB : ∀ j, 0 ≤ B j)
    (hwmin : ∀ i, (97 / 100 : ℝ) / m ≤ w i)
    (hmax : ∀ j, B j = 0 ∨ ∃ i, |x i j| = 1) {v : ℝ}
    (hv : (∑ j, B j * (∑ i, w i * (|x i j| - ∑ k, w k * |x k j|) ^ 2)) ≤ v) :
    (∑ j, if (∑ i, w i * |x i j|) < 67 / 100 then B j else 0) ≤
      (m : ℝ) * v / ((97 / 100) * (1 - 67 / 100) ^ 2) := by
  classical
  let μ (j : Fin d) := ∑ i, w i * |x i j|
  let V (j : Fin d) := ∑ i, w i * (|x i j| - μ j) ^ 2
  let K := (97 / 100 : ℝ) / m * (1 - 67 / 100) ^ 2
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : 0 < K := by dsimp [K]; positivity
  have hV (j : Fin d) : 0 ≤ V j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (sq_nonneg _)
  have hpoint (j : Fin d) : K * (if μ j < 67 / 100 then B j else 0) ≤ B j * V j := by
    by_cases hj : μ j < 67 / 100
    · simp only [ite_true, hj]
      rcases hmax j with hz | ⟨i, hi⟩
      · simp [hz]
      · have hsq : (1 - 67 / 100 : ℝ) ^ 2 ≤ (1 - μ j) ^ 2 := by
          apply (sq_le_sq₀ (by norm_num) (by linarith)).mpr
          linarith
        have hs : w i * (1 - μ j) ^ 2 ≤ V j := by
          rw [← hi]
          exact Finset.single_le_sum (f := fun k => w k * (|x k j| - μ j) ^ 2)
            (fun k _ => mul_nonneg (hw₀ k) (sq_nonneg _)) (Finset.mem_univ i)
        have hl : K ≤ V j := by
          have ht := mul_le_mul (hwmin i) hsq (by norm_num : (0 : ℝ) ≤ (1 - 67 / 100) ^ 2) (hw₀ i)
          exact ht.trans hs
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hl (hB j)
    · simp only [ite_false, hj, mul_zero]
      exact mul_nonneg (hB j) (hV j)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpoint j
  rw [← Finset.mul_sum] at hs
  change (∑ j, B j * V j) ≤ v at hv
  calc
    _ ≤ v / K := (le_div_iff₀ hK).mpr (by linarith)
    _ = _ := by dsimp [K]; field_simp [hm₀.ne']

end SimpleGraph.LpHullGap
