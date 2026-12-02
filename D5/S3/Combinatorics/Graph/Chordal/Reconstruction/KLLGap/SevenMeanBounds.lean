/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenMeanBounds
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The pair energy controls both the centroid Gram error and the within-cluster spread. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameMean

/-! # Energy bounds for dimension-seven cluster centroids -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

private theorem sum_weighted_pair {I J : Type*} [Fintype I] [Fintype J]
    (w : J → I → ℝ) (f : I → I → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, w a i * w b j * f i j) =
      ∑ i, ∑ j, (∑ a, w a i) * (∑ b, w b j) * f i j := by
  rw [show (∑ a, ∑ b, ∑ i, ∑ j, w a i * w b j * f i j) =
      ∑ ab : J × J, ∑ ij : I × I, w ab.1 ij.1 * w ab.2 ij.2 * f ij.1 ij.2 by
    simp only [Fintype.sum_prod_type]]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_mul, sum_mul]
  apply sum_congr rfl fun a _ => ?_
  rw [← sum_mul, ← mul_sum]

/-- The Gram matrix of the cluster means is close to the reference Gram
matrix. Each input is assigned total weight at most its original weight. -/
theorem seven_mean_gram_bound {I : Type*} [Fintype I]
    (x : I → Fin 7 → ℝ) (τ : I → ℝ) (w : Fin 28 → I → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (hw : ∀ a i, 0 ≤ w a i)
    (htotal : ∀ i, (∑ a, w a i) ≤ τ i)
    (hmin : ∀ a, (71/2000 : ℝ) ≤ ∑ i, w a i)
    (H : Fin 28 → Fin 28 → ℝ) (Q : I → I → ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (hpair : ∀ a b i j, 0 < w a i → 0 < w b j →
      (86/100 : ℝ) * (dot (x i) (x j) - H a b)^2 ≤ Q i j) :
    let Y := fun a => frameMean (fun i => w a i / (∑ j, w a j)) x
    (86/100 : ℝ) * (71/2000)^2 *
      (∑ a, ∑ b, (dot (Y a) (Y b) - H a b)^2) ≤
      ∑ i, ∑ j, τ i * τ j * Q i j := by
  dsimp only
  let W (a : Fin 28) := ∑ i, w a i
  let p (a : Fin 28) (i : I) := w a i / W a
  let Y (a : Fin 28) := frameMean (p a) x
  have hW (a : Fin 28) : 0 < W a := lt_of_lt_of_le (by norm_num) (hmin a)
  have hp (a : Fin 28) (i : I) : 0 ≤ p a i := div_nonneg (hw a i) (hW a).le
  have hps (a : Fin 28) : ∑ i, p a i = 1 := by
    simp only [p, ← sum_div]
    change W a / W a = 1
    exact div_self (hW a).ne'
  have hpoint (a b : Fin 28) :
      (86/100 : ℝ) * (71/2000)^2 * (dot (Y a) (Y b) - H a b)^2 ≤
        ∑ i, ∑ j, w a i * w b j * Q i j := by
    have h := dot_frameMean_error (p a) (p b) x (hp a) (hp b) (hps a) (hps b) (H a b)
    have hm : (71/2000 : ℝ)^2 ≤ W a * W b := by
      rw [pow_two]
      exact mul_le_mul (hmin a) (hmin b) (by norm_num) (hW a).le
    calc
      _ ≤ (86/100 : ℝ) * (W a * W b) * (dot (Y a) (Y b) - H a b)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (sq_nonneg _)
      _ ≤ (86/100 : ℝ) * (W a * W b) *
          (∑ i, ∑ j, p a i * p b j * (dot (x i) (x j) - H a b)^2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = ∑ i, ∑ j, w a i * w b j *
          ((86/100 : ℝ) * (dot (x i) (x j) - H a b)^2) := by
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          unfold p
          field_simp [(hW a).ne', (hW b).ne']
      _ ≤ _ := by
        apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases ha : w a i = 0
        · simp [ha]
        by_cases hb : w b j = 0
        · simp [hb]
        exact mul_le_mul_of_nonneg_left
          (hpair a b i j (lt_of_le_of_ne (hw a i) (Ne.symm ha))
            (lt_of_le_of_ne (hw b j) (Ne.symm hb))) (mul_nonneg (hw a i) (hw b j))
  change (86/100 : ℝ) * (71/2000)^2 * (∑ a, ∑ b, (dot (Y a) (Y b) - H a b)^2) ≤ _
  simp only [mul_sum]
  apply (sum_le_sum (fun a _ => sum_le_sum (fun b _ => hpoint a b))).trans
  rw [sum_weighted_pair]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul (htotal i) (htotal j)
        (sum_nonneg fun a _ => hw a j) (hτ i)) (hQ i j)

/-- The weighted squared distance to any collection of reference columns is
bounded by the within-cluster loss and the squared centroid displacement. -/
theorem seven_mean_distance_bound {I : Type*} [Fintype I]
    (x : I → Fin 7 → ℝ) (τ : I → ℝ) (w : Fin 28 → I → ℝ)
    (hu : ∀ i, dot (x i) (x i) = 1)
    (hτ : ∀ i, 0 ≤ τ i) (hw : ∀ a i, 0 ≤ w a i)
    (htotal : ∀ i, (∑ a, w a i) ≤ τ i)
    (hmin : ∀ a, (71/2000 : ℝ) ≤ ∑ i, w a i)
    (hmax : ∀ a, (∑ i, w a i) ≤ 73/2000)
    (Z : Fin 28 → Fin 7 → ℝ) (Q : I → I → ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (hpair : ∀ a i j, 0 < w a i → 0 < w a j →
      (94/100 : ℝ) * (1 - dot (x i) (x j)) ≤ Q i j) :
    let Y := fun a => frameMean (fun i => w a i / (∑ j, w a j)) x
    (∑ a, ∑ i, w a i * dot (x i-Z a) (x i-Z a)) ≤
      (∑ i, ∑ j, τ i * τ j * Q i j) / ((94/100 : ℝ)*(71/2000)) +
        (73/2000 : ℝ) * (∑ a, dot (Y a-Z a) (Y a-Z a)) := by
  dsimp only
  let W (a : Fin 28) := ∑ i, w a i
  let p (a : Fin 28) (i : I) := w a i / W a
  let Y (a : Fin 28) := frameMean (p a) x
  let D : ℝ := (94/100 : ℝ)*(71/2000)
  have hD : 0 < D := by norm_num [D]
  have hW (a : Fin 28) : 0 < W a := lt_of_lt_of_le (by norm_num) (hmin a)
  have hps (a : Fin 28) : ∑ i, p a i = 1 := by
    simp only [p, ← sum_div]
    change W a / W a = 1
    exact div_self (hW a).ne'
  have hpoint (a : Fin 28) :
      (∑ i, w a i * dot (x i-Z a) (x i-Z a)) ≤
        (∑ i, ∑ j, w a i * w a j * Q i j) / D +
          (73/2000 : ℝ) * dot (Y a-Z a) (Y a-Z a) := by
    have hvar := congrArg (fun r : ℝ => W a * r)
      (frameMean_variance (p a) x (Z a) (hps a) hu)
    change _ = W a * (_ + dot (Y a-Z a) (Y a-Z a)) at hvar
    simp only [mul_add, mul_sum] at hvar
    have hl (i : I) : W a * (p a i * dot (x i-Z a) (x i-Z a)) =
        w a i * dot (x i-Z a) (x i-Z a) := by
      dsimp [p]
      field_simp [(hW a).ne']
    have he (i j : I) : W a * (p a i * p a j * (1 - dot (x i) (x j))) =
        w a i * w a j * ((1 - dot (x i) (x j)) / W a) := by
      dsimp [p]
      field_simp [(hW a).ne']
    simp only [hl, he] at hvar
    rw [hvar, sum_div]
    apply add_le_add
    · apply sum_le_sum fun i _ => ?_
      rw [sum_div]
      apply sum_le_sum fun j _ => ?_
      by_cases ha : w a i = 0
      · simp [ha]
      by_cases hb : w a j = 0
      · simp [hb]
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw a i) (hw a j))
      have h := hpair a i j (lt_of_le_of_ne (hw a i) (Ne.symm ha))
        (lt_of_le_of_ne (hw a j) (Ne.symm hb))
      have ht : 0 ≤ 1 - dot (x i) (x j) :=
        sub_nonneg.mpr ((le_abs_self _).trans (dot_abs_le_one _ _ (hu i) (hu j)))
      apply (div_le_div_iff₀ (hW a) hD).mpr
      calc
        (1-dot (x i) (x j)) * D ≤ ((94/100 : ℝ)*(1-dot (x i) (x j))) * W a := by
          have hh := mul_le_mul_of_nonneg_right (hmin a)
            (mul_nonneg (show 0 ≤ (94/100:ℝ) by norm_num) ht)
          change (71/2000 : ℝ) * ((94/100 : ℝ)*(1-dot (x i) (x j))) ≤
            W a * ((94/100 : ℝ)*(1-dot (x i) (x j))) at hh
          unfold D
          nlinarith only [hh]
        _ ≤ _ := mul_le_mul_of_nonneg_right h (hW a).le
    · exact mul_le_mul_of_nonneg_right (hmax a)
        (sum_nonneg fun k _ => mul_self_nonneg ((Y a-Z a) k))
  change _ ≤ _ + (73/2000 : ℝ) * (∑ a, dot (Y a-Z a) (Y a-Z a))
  apply (sum_le_sum (fun a _ => hpoint a)).trans
  simp only [sum_add_distrib, ← sum_div, ← mul_sum]
  apply add_le_add_left (div_le_div_of_nonneg_right _ hD.le)
  have hfa (a : Fin 28) : (∑ i, ∑ j, w a i * w a j * Q i j) ≤
      ∑ b, ∑ i, ∑ j, w a i * w b j * Q i j :=
    single_le_sum (fun b _ => sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw a i) (hw b j)) (hQ i j)) (mem_univ a)
  apply (sum_le_sum (fun a _ => hfa a)).trans
  rw [sum_weighted_pair]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul (htotal i) (htotal j)
        (sum_nonneg fun a _ => hw a j) (hτ i)) (hQ i j)

end KLLChordalGap
