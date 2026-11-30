/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SubquadraticDistance
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Binary approximation of normalized subquadratic distance matrices. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SubquadraticRadius
import Mathlib.Analysis.Calculus.MeanValue

/-! # Binary approximation of subquadratic distances -/

namespace SimpleGraph.LpHullGap

/-- The sign used in the binary approximation; zero has positive sign. -/
noncomputable def binarySign (a : ℝ) : ℤ := if 0 ≤ a then 1 else -1

/-- The normalized powered distance matrix. -/
noncomputable def normalizedDistance {m d : ℕ} (p : ℝ)
    (x : Fin m → Fin d → ℝ) (B : Fin d → ℝ) (i k : Fin m) : ℝ :=
  (2 : ℝ) ^ (-p) * ∑ j, B j * |x i j - x k j| ^ p

/-- The binary distance matrix after discarding small mean magnitudes. -/
noncomputable def binaryDistance {m d : ℕ} (p : ℝ)
    (x : Fin m → Fin d → ℝ) (B μ : Fin d → ℝ) (i k : Fin m) : ℝ :=
  ∑ j, if binarySign (x i j) = binarySign (x k j) then 0 else
    if 67 / 100 ≤ μ j then B j * μ j ^ p else 0

/-- On the unit interval every power between one and two is two-Lipschitz. -/
theorem unit_interval_power_error {p a b : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    |a ^ p - b ^ p| ≤ 2 * |a - b| := by
  have hd (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) (Set.Icc 0 1) t :=
    (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖p * t ^ (p - 1)‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
    have ht' : t ^ (p - 1) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by linarith)
    nlinarith [Real.rpow_nonneg ht.1 (p - 1)]
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc 0 1)
      (show b ∈ Set.Icc (0 : ℝ) 1 from ⟨hb, hb₁⟩)
      (show a ∈ Set.Icc (0 : ℝ) 1 from ⟨ha, ha₁⟩)

/-- Replacing both magnitudes by a common unit-interval mean changes the
normalized powered distance by at most the sum of the magnitude errors. -/
theorem binary_coordinate_power_error {p a b μ : ℝ}
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) :
    |(2 : ℝ) ^ (-p) * |a - b| ^ p -
      (if binarySign a = binarySign b then 0 else μ ^ p)| ≤
      |(|a| - μ)| + |(|b| - μ)| := by
  let t := |a - b| / 2
  have ht : 0 ≤ t := div_nonneg (abs_nonneg _) (by norm_num)
  have ht₁ : t ≤ 1 := by
    have h := abs_sub a b
    dsimp [t]
    linarith
  have hscale : (2 : ℝ) ^ (-p) * |a - b| ^ p = t ^ p := by
    rw [Real.rpow_neg_eq_inv_rpow, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) (abs_nonneg _)]
    congr 1
    dsimp [t]
    ring
  rw [hscale]
  have hgeom :
      |t - (if binarySign a = binarySign b then 0 else μ)| ≤
        (|(|a| - μ)| + |(|b| - μ)|) / 2 := by
    have htriangle := abs_add_le (|a| - μ) (|b| - μ)
    have hdiff := abs_sub (|a| - μ) (|b| - μ)
    by_cases ha₀ : 0 ≤ a <;> by_cases hb₀ : 0 ≤ b
    · simp only [binarySign, ite_eq_left ha₀, ite_eq_left hb₀, ite_true, sub_zero,
        abs_of_nonneg ht, abs_of_nonneg ha₀, abs_of_nonneg hb₀] at *
      dsimp [t] at *
      simpa only [sub_sub_sub_cancel_right] using (div_le_div_of_nonneg_right hdiff (by norm_num : (0 : ℝ) ≤ 2))
    · have hb' : b < 0 := lt_of_not_ge hb₀
      simp only [binarySign, ite_eq_left ha₀, ite_eq_right hb₀]
      norm_num only [Int.reduceNeg, Int.reduceEq, ite_false]
      rw [abs_of_nonneg ha₀, abs_of_neg hb'] at htriangle ⊢
      have he : t - μ = ((a - μ) + (-b - μ)) / 2 := by
        dsimp [t]
        rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
        ring
      rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right htriangle (by norm_num)
    · have ha' : a < 0 := lt_of_not_ge ha₀
      simp only [binarySign, ite_eq_right ha₀, ite_eq_left hb₀]
      norm_num only [Int.reduceNeg, Int.reduceEq, ite_false]
      rw [abs_of_neg ha', abs_of_nonneg hb₀] at htriangle ⊢
      have he : t - μ = ((-a - μ) + (b - μ)) / 2 := by
        dsimp [t]
        rw [abs_of_nonpos (by linarith : a - b ≤ 0)]
        ring
      rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right htriangle (by norm_num)
    · have ha' : a < 0 := lt_of_not_ge ha₀
      have hb' : b < 0 := lt_of_not_ge hb₀
      simp only [binarySign, ite_eq_right ha₀, ite_eq_right hb₀, ite_true, sub_zero,
        abs_of_nonneg ht, abs_of_neg ha', abs_of_neg hb'] at *
      dsimp [t] at *
      have he : |a - b| = |(-a - μ) - (-b - μ)| := by
        rw [show (-a - μ) - (-b - μ) = -(a - b) by ring, abs_neg]
      rw [he]
      exact div_le_div_of_nonneg_right hdiff (by norm_num)
  have hz₀ : 0 ≤ (if binarySign a = binarySign b then 0 else μ) := by split_ifs <;> positivity
  have hz₁ : (if binarySign a = binarySign b then 0 else μ) ≤ 1 := by split_ifs <;> linarith
  have h := unit_interval_power_error hp hp₂ ht ht₁ hz₀ hz₁
  have hp₀ : p ≠ 0 := by linarith
  have he : (if binarySign a = binarySign b then (0 : ℝ) else μ) ^ p =
      if binarySign a = binarySign b then 0 else μ ^ p := by
    split_ifs <;> simp [Real.zero_rpow hp₀]
  rw [he] at h
  linarith

open private sum_sq_triangle from
  D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SubquadraticRadius

private theorem weighted_absolute_sum_sq {ι : Type*} [Fintype ι]
    (b y : ι → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (∑ j, b j * |y j|) ^ 2 ≤ (∑ j, b j) * ∑ j, b j * y j ^ 2 := by
  simpa only [Finset.mem_univ, forall_true_left, Finset.sum_const_zero,
    Finset.sum_ite_irrel, ite_true] using
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset ι)
      (r := fun j => b j * |y j|) (f := b) (g := fun j => b j * y j ^ 2)
      (fun j _ => hb j) (fun j _ => mul_nonneg (hb j) (sq_nonneg _))
      (fun j _ => by rw [mul_pow, sq_abs]; ring_nf; rfl)

private theorem matrix_sq_triangle {m : ℕ} (f g : Fin m → Fin m → ℝ)
    {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hf : (∑ i, ∑ k, f i k ^ 2) ≤ E ^ 2)
    (hg : (∑ i, ∑ k, g i k ^ 2) ≤ F ^ 2) :
    (∑ i, ∑ k, (f i k + g i k) ^ 2) ≤ (E + F) ^ 2 := by
  simpa only [Fintype.sum_prod_type] using
    sum_sq_triangle (fun a : Fin m × Fin m => f a.1 a.2)
      (fun a : Fin m × Fin m => g a.1 a.2) hE hF
      (by simpa only [Fintype.sum_prod_type] using hf)
      (by simpa only [Fintype.sum_prod_type] using hg)

/-- The Frobenius error of the retained binary approximation is
controlled by the magnitude variance, discarded mass, and diameter loss. -/
theorem binary_distance_approximation {m d : ℕ} {p v τ : ℝ}
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (w : Fin m → ℝ)
    (x : Fin m → Fin d → ℝ) (B : Fin d → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (hB : ∀ j, 0 ≤ B j)
    (hwmin : ∀ i, (97 / 100 : ℝ) / m ≤ w i)
    (hx : ∀ i j, |x i j| ≤ 1)
    (hv : (∑ j, B j * ∑ i, w i *
      (|x i j| - ∑ k, w k * |x k j|) ^ 2) ≤ v)
    (hret : (∑ j, if 67 / 100 ≤ (∑ i, w i * |x i j|) then B j else 0) ≤
      2 / (67 / 100 : ℝ) ^ 2)
    (hdrop : (∑ j, if (∑ i, w i * |x i j|) < 67 / 100 then B j else 0) ≤
      (m : ℝ) * v / ((97 / 100) * (1 - 67 / 100) ^ 2))
    (hdiam : ∀ i k, normalizedDistance p x B i k ≤ 1)
    (hloss : (∑ i, ∑ k, if i = k then 0 else
      w i * w k * (1 - normalizedDistance p x B i k)) ≤ τ) :
    Real.sqrt (∑ i, ∑ k, (binaryDistance p x B (fun j => ∑ a, w a * |x a j|) i k -
      (if i = k then 0 else 1)) ^ 2) ≤
      (2 * (m : ℝ) / (97 / 100) *
          Real.sqrt ((2 / (67 / 100 : ℝ) ^ 2) * v) +
        (m : ℝ) ^ 2 * v / ((97 / 100) * (1 - 67 / 100) ^ 2) +
        (m : ℝ) ^ 2 * τ / (97 / 100) ^ 2) := by
  classical
  have hm : 0 < m := by
    by_contra hm
    have hm' : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    simp at hw
  let c : ℝ := 97 / 100
  let T : ℝ := 2 / (67 / 100 : ℝ) ^ 2
  let μ (j : Fin d) := ∑ i, w i * |x i j|
  let b (j : Fin d) := if 67 / 100 ≤ μ j then B j else 0
  let y (i : Fin m) (j : Fin d) := |x i j| - μ j
  let A (i : Fin m) := ∑ j, b j * |y i j|
  let Q (i : Fin m) := ∑ j, b j * y i j ^ 2
  let z (i k : Fin m) (j : Fin d) := (2 : ℝ) ^ (-p) * |x i j - x k j| ^ p
  let R (i k : Fin m) := ∑ j, b j * z i k j
  let F (i k : Fin m) := ∑ j, (B j - b j) * z i k j
  let C := binaryDistance p x B μ
  let D := normalizedDistance p x B
  let J (i k : Fin m) : ℝ := if i = k then 0 else 1
  let L := ∑ j, (B j - b j)
  let E := 2 * (m : ℝ) / c * Real.sqrt (T * v)
  let G := (m : ℝ) ^ 2 * v / (c * (1 - 67 / 100) ^ 2)
  let H := (m : ℝ) ^ 2 * τ / c ^ 2
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < c := by norm_num [c]
  have hT : 0 ≤ T := by norm_num [T]
  have hb (j : Fin d) : 0 ≤ b j := by dsimp [b]; split_ifs; exact hB j; exact le_refl 0
  have hbB (j : Fin d) : b j ≤ B j := by dsimp [b]; split_ifs <;> simp [hB]
  have hQ (i : Fin m) : 0 ≤ Q i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hb j) (sq_nonneg _)
  have hA (i : Fin m) : 0 ≤ A i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hb j) (abs_nonneg _)
  have hv₀ : 0 ≤ v := (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hB j) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw₀ i) (sq_nonneg _))).trans hv
  have hμ (j : Fin d) : 0 ≤ μ j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (abs_nonneg _)
  have hμ₁ (j : Fin d) : μ j ≤ 1 := by
    calc
      _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hx i j) (hw₀ i)
      _ = 1 := by simpa using hw
  have hbmass : (∑ j, b j) ≤ T := hret
  have hAQ (i : Fin m) : A i ^ 2 ≤ T * Q i :=
    (weighted_absolute_sum_sq b (y i) hb).trans
      (mul_le_mul_of_nonneg_right hbmass (hQ i))
  have hQweighted : (∑ i, w i * Q i) ≤ v := by
    calc
      _ = ∑ j, b j * ∑ i, w i * y i j ^ 2 := by
        simp_rw [Q, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ j, B j * ∑ i, w i * y i j ^ 2 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hbB j)
          (Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (sq_nonneg _))
      _ ≤ v := hv
  have hQsum : (∑ i, Q i) ≤ (m : ℝ) / c * v := by
    have hmin : c / (m : ℝ) * (∑ i, Q i) ≤ v := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hwmin i) (hQ i)).trans hQweighted
    have hh := mul_le_mul_of_nonneg_left hmin (div_nonneg hm₀.le hc.le)
    have he : (m : ℝ) / c * (c / m * (∑ i, Q i)) = ∑ i, Q i := by
      field_simp [hc.ne', hm₀.ne']
    rw [he] at hh
    exact hh
  have hAsum : (∑ i, A i ^ 2) ≤ T * ((m : ℝ) / c * v) := by
    calc
      _ ≤ ∑ i, T * Q i := Finset.sum_le_sum fun i _ => hAQ i
      _ = T * ∑ i, Q i := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hQsum hT
  have hz₀ (i k : Fin m) (j : Fin d) : 0 ≤ z i k j := by
    dsimp [z]
    positivity
  have hz₁ (i k : Fin m) (j : Fin d) : z i k j ≤ 1 := by
    have he : z i k j = (|x i j - x k j| / 2) ^ p := by
      dsimp [z]
      rw [Real.rpow_neg_eq_inv_rpow, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) (abs_nonneg _)]
      congr 1
      ring
    rw [he]
    apply Real.rpow_le_one (by positivity) ?_ (by linarith)
    have h := abs_sub (x i j) (x k j)
    linarith [hx i j, hx k j]
  have hC (i k : Fin m) : C i k =
      ∑ j, b j * (if binarySign (x i j) = binarySign (x k j) then 0 else μ j ^ p) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [b]
    split_ifs <;> simp
  have hRC (i k : Fin m) : |R i k - C i k| ≤ A i + A k := by
    rw [hC]
    dsimp only [R]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |b j * z i k j -
          b j * (if binarySign (x i j) = binarySign (x k j) then 0 else μ j ^ p)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, b j * (|y i j| + |y k j|) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, abs_mul, abs_of_nonneg (hb j)]
        exact mul_le_mul_of_nonneg_left
          (binary_coordinate_power_error hp hp₂ (hx i j) (hx k j) (hμ j) (hμ₁ j)) (hb j)
      _ = A i + A k := by simp [A, mul_add, Finset.sum_add_distrib]
  have hRsum : (∑ i, ∑ k, (R i k - C i k) ^ 2) ≤ E ^ 2 := by
    have hpoint (i k : Fin m) : (R i k - C i k) ^ 2 ≤ 2 * A i ^ 2 + 2 * A k ^ 2 := by
      have hsq := (sq_le_sq₀ (abs_nonneg _) (add_nonneg (hA i) (hA k))).mpr (hRC i k)
      rw [sq_abs] at hsq
      nlinarith [sq_nonneg (A i - A k)]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun k _ => hpoint i k
    have he : (∑ i : Fin m, ∑ k : Fin m, (2 * A i ^ 2 + 2 * A k ^ 2)) =
        4 * (m : ℝ) * ∑ i, A i ^ 2 := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [he] at hs
    have hs' := mul_le_mul_of_nonneg_left hAsum (by positivity : 0 ≤ 4 * (m : ℝ))
    have hEeq : E ^ 2 = 4 * (m : ℝ) ^ 2 / c ^ 2 * (T * v) := by
      dsimp [E]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hT hv₀)]
      ring
    rw [hEeq]
    have he' : 4 * (m : ℝ) * (T * ((m : ℝ) / c * v)) =
        c * (4 * (m : ℝ) ^ 2 / c ^ 2 * (T * v)) := by
      field_simp [hc.ne']
    rw [he'] at hs'
    have hn : 0 ≤ 4 * (m : ℝ) ^ 2 / c ^ 2 * (T * v) := by positivity
    have hc₁ : c ≤ 1 := by norm_num [c]
    nlinarith

  have hL₀ : 0 ≤ L := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hbB j)
  have hL : L ≤ (m : ℝ) * v / (c * (1 - 67 / 100) ^ 2) := by
    have he : L = ∑ j, if μ j < 67 / 100 then B j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [b]
      by_cases h : 67 / 100 ≤ μ j
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    rw [he]
    exact hdrop
  have hF₀ (i k : Fin m) : 0 ≤ F i k := Finset.sum_nonneg fun j _ =>
    mul_nonneg (sub_nonneg.mpr (hbB j)) (hz₀ i k j)
  have hF (i k : Fin m) : F i k ≤ L := by
    calc
      _ ≤ ∑ j, (B j - b j) * 1 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hz₁ i k j) (sub_nonneg.mpr (hbB j))
      _ = L := by simp [L]
  have hE₀ : 0 ≤ E := by dsimp [E]; positivity
  have hG₀ : 0 ≤ G := by dsimp [G]; positivity
  have hFsum : (∑ i, ∑ k, F i k ^ 2) ≤ G ^ 2 := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun k _ =>
        (sq_le_sq₀ (hF₀ i k) hL₀).mpr (hF i k)
    have he : (∑ _i : Fin m, ∑ _k : Fin m, L ^ 2) = ((m : ℝ) * L) ^ 2 := by
      simp
      ring
    rw [he] at hs
    have hLG : (m : ℝ) * L ≤ G := by
      have h := mul_le_mul_of_nonneg_left hL hm₀.le
      convert h using 1
      dsimp [G]
      ring
    exact hs.trans ((sq_le_sq₀ (mul_nonneg hm₀.le hL₀) hG₀).mpr hLG)
  have hD (i k : Fin m) : D i k = R i k + F i k := by
    dsimp [D, normalizedDistance, R, F, z]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hDdiag (i : Fin m) : D i i = 0 := by
    dsimp [D, normalizedDistance]
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  let K (i k : Fin m) := J i k - D i k
  have hK₀ (i k : Fin m) : 0 ≤ K i k := by
    by_cases hik : i = k
    · subst k
      simp [K, J, hDdiag]
    · dsimp [K, J]
      rw [ite_eq_right hik]
      exact sub_nonneg.mpr (hdiam i k)
  have hKweighted : (∑ i, ∑ k, w i * w k * K i k) ≤ τ := by
    convert hloss using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : i = k
    · subst k
      simp [K, J, hDdiag]
    · simp [K, J, hik, D]
  have hτ₀ : 0 ≤ τ := (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hw₀ i) (hw₀ k)) (hK₀ i k)).trans hKweighted
  have hH₀ : 0 ≤ H := by dsimp [H]; positivity
  have hKtotal : (∑ i, ∑ k, K i k) ≤ H := by
    have hmin : (c / (m : ℝ)) ^ 2 * (∑ i, ∑ k, K i k) ≤ τ := by
      simp_rw [Finset.mul_sum]
      apply le_trans (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun k _ => ?_) hKweighted
      apply mul_le_mul_of_nonneg_right ?_ (hK₀ i k)
      simpa only [pow_two] using (mul_le_mul (hwmin i) (hwmin k)
        (div_nonneg hc.le hm₀.le) (hw₀ i))
    have hs : (∑ i, ∑ k, K i k) ≤ τ / (c / (m : ℝ)) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos (div_pos hc hm₀))).mpr (by nlinarith only [hmin])
    have he : τ / (c / (m : ℝ)) ^ 2 = H := by
      dsimp [H]
      field_simp [hc.ne', hm₀.ne']
    rwa [he] at hs
  have hKsum : (∑ i, ∑ k, K i k ^ 2) ≤ H ^ 2 := by
    have hs := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun a : Fin m × Fin m => K a.1 a.2)
      (fun a _ => hK₀ a.1 a.2)
    simp only [Fintype.sum_prod_type] at hs
    exact hs.trans ((sq_le_sq₀
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hK₀ i k) hH₀).mpr hKtotal)
  have hfirst : (∑ i, ∑ k, ((C i k - R i k) + -F i k) ^ 2) ≤ (E + G) ^ 2 := by
    apply matrix_sq_triangle _ _ hE₀ hG₀
    · simpa only [sub_sq_comm] using hRsum
    · simpa only [neg_sq] using hFsum
  have hlast := matrix_sq_triangle
    (fun i k => (C i k - R i k) + -F i k) (fun i k => -K i k)
    (add_nonneg hE₀ hG₀) hH₀ hfirst (by simpa only [neg_sq] using hKsum)
  have he (i k : Fin m) :
      C i k - J i k = ((C i k - R i k) + -F i k) + -K i k := by
    dsimp [K]
    rw [hD]
    ring
  have hsq : (∑ i, ∑ k, (C i k - J i k) ^ 2) ≤ (E + G + H) ^ 2 := by
    simp_rw [he]
    exact hlast
  change Real.sqrt (∑ i, ∑ k, (C i k - J i k) ^ 2) ≤ E + G + H
  exact (Real.sqrt_le_iff).mpr ⟨add_nonneg (add_nonneg hE₀ hG₀) hH₀, hsq⟩

end SimpleGraph.LpHullGap
