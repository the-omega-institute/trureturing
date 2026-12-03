/- GID: D5/S3/Geometry/ProbabilityTransport/WindowAdaptiveStability
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/WindowAdaptiveStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform bounded-error joint recovery with one adaptive reading per rate. -/

module

public import D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.Enum
import D5.S3.Geometry.ProbabilityTransport.ThreeClockDelayStability

/-! Geometric thresholds concentrate the two-reading calibration at a cell with sufficient mass. -/

set_option autoImplicit false

public section

noncomputable section

open scoped BigOperators Matrix
open Finset
open D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
  (coeff coeff_eq_zero active_arg_pos read_eq paired_command_bounds)
open D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability

namespace D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveStability

variable {n : ℕ}

private theorem abs_sinh_ge_abs (z : ℝ) : |z| ≤ |Real.sinh z| := by
  rw [Real.abs_sinh, Real.self_le_sinh_iff]
  exact abs_nonneg _

private theorem sinh_diff_ge (u v : ℝ) : |u - v| ≤ |Real.sinh u - Real.sinh v| := by
  wlog huv : v ≤ u generalizing u v
  · rw [abs_sub_comm u v, abs_sub_comm (Real.sinh u) (Real.sinh v)]
    exact this v u (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr huv), abs_of_nonneg (sub_nonneg.mpr (Real.sinh_le_sinh.mpr huv))]
  linarith [Real.sinh_sub_id_strictMono.monotone huv]

private theorem diag_coeff {rate : Fin n → ℝ} {b x : ℝ} (i : Fin n) (k : Fin 2)
    (hb : 0 < b) (hx : |x| ≤ b) (hr : ∀ j, 0 < rate j) (horder : StrictAnti rate) :
    coeff rate (pairedCommand rate b (i, k)) x i =
      (Real.log 2 / Real.sqrt 2) * Real.sinh ((((k.val : ℝ) + 2) * b + x) * rate i) := by
  rw [coeff, max_eq_right (active_arg_pos k hb hx hr horder (le_refl i)).le]
  unfold pairedCommand activation
  congr 2
  field_simp [(hr i).ne']
  ring

private theorem diag_slope {rate : Fin n → ℝ} {b x y : ℝ} (i : Fin n)
    (hb : 0 < b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hr : ∀ j, 0 < rate j) (horder : StrictAnti rate) :
    (Real.log 2 / Real.sqrt 2) * rate i * |x - y| ≤
      |coeff rate (pairedCommand rate b (i, 0)) x i -
        coeff rate (pairedCommand rate b (i, 0)) y i| := by
  rw [diag_coeff i 0 hb hx hr horder, diag_coeff i 0 hb hy hr horder, ← mul_sub, abs_mul,
    abs_of_pos gain_positive, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ gain_positive.le
  have h := sinh_diff_ge (((((0 : Fin 2).val : ℝ) + 2) * b + x) * rate i)
    (((((0 : Fin 2).val : ℝ) + 2) * b + y) * rate i)
  have heq : (((((0 : Fin 2).val : ℝ) + 2) * b + x) * rate i) -
      (((((0 : Fin 2).val : ℝ) + 2) * b + y) * rate i) = rate i * (x - y) := by ring
  rwa [heq, abs_mul, abs_of_pos (hr i)] at h

private theorem diag_det_lower {rate : Fin n → ℝ} {b x y : ℝ} (i : Fin n)
    (hb : 0 < b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hr : ∀ j, 0 < rate j) (horder : StrictAnti rate) :
    (Real.log 2 / Real.sqrt 2)^2 * Real.sinh (b * rate i) * rate i * |x - y| ≤
      |coeff rate (pairedCommand rate b (i, 0)) x i * coeff rate (pairedCommand rate b (i, 1)) y i -
        coeff rate (pairedCommand rate b (i, 1)) x i * coeff rate (pairedCommand rate b (i, 0)) y i| := by
  rw [diag_coeff i 0 hb hx hr horder, diag_coeff i 1 hb hy hr horder,
    diag_coeff i 1 hb hx hr horder, diag_coeff i 0 hb hy hr horder]
  let g := Real.log 2 / Real.sqrt 2
  let u := (2 * b + x) * rate i
  let v := (2 * b + y) * rate i
  let d := b * rate i
  have hx' : (3 * b + x) * rate i = u + d := by dsimp [u, d]; ring
  have hy' : (3 * b + y) * rate i = v + d := by dsimp [v, d]; ring
  have hd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr (mul_pos hb (hr i))
  have heq :
      (g * Real.sinh u) * (g * Real.sinh (v + d)) -
        (g * Real.sinh (u + d)) * (g * Real.sinh v) =
      g^2 * (Real.sinh u * Real.sinh (v + d) - Real.sinh (u + d) * Real.sinh v) := by ring
  norm_num [show ((0 : Fin 2).val : ℝ) = 0 by norm_num, show ((1 : Fin 2).val : ℝ) = 1 by norm_num]
  change g^2 * Real.sinh d * rate i * |x - y| ≤
    |(g * Real.sinh u) * (g * Real.sinh ((3 * b + y) * rate i)) -
      (g * Real.sinh ((3 * b + x) * rate i)) * (g * Real.sinh v)|
  have hdet : Real.sinh u * Real.sinh (v + d) - Real.sinh (u + d) * Real.sinh v =
      Real.sinh d * Real.sinh (u - v) := by
    simpa only [zero_add, sub_zero, add_comm d v, add_comm d u] using
      D5.S3.Geometry.ProbabilityTransport.ThreeClockDelayStability.sinh_determinant 0 d u v
  rw [hx', hy', heq, hdet, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg g), abs_of_pos hd]
  calc
    g ^ 2 * Real.sinh d * rate i * |x - y| = g ^ 2 * (Real.sinh d * |u - v|) := by
      have hrs : u - v = rate i * (x - y) := by dsimp [u, v]; ring
      rw [hrs, abs_mul, abs_of_pos (hr i)]
      ring
    _ ≤ g ^ 2 * (Real.sinh d * |Real.sinh (u - v)|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sinh_ge_abs _) hd.le) (sq_nonneg g)

private theorem gain_ge_quarter : (1 / 4 : ℝ) ≤ Real.log 2 / Real.sqrt 2 := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith [Real.log_two_gt_d9]

private theorem explicit_rows {rate : Fin n → ℝ} {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hrange : ∀ j, (1 / 2 : ℝ) ≤ rate j ∧ rate j ≤ 1)
    (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4*b ≤ activation rate j - activation rate i)
    (hwindow : ∀ i k x, |x| ≤ b → pairedCommand rate b (i, k) + x ≤ Real.log 3) :
    Function.Injective (pairedCommand rate b) ∧
    (∀ i k j x, |x| ≤ b →
      0 ≤ coeff rate (pairedCommand rate b (i,k)) x j ∧
        coeff rate (pairedCommand rate b (i,k)) x j ≤ 2) ∧
    (∀ i k j x y, |x| ≤ b → |y| ≤ b →
      |coeff rate (pairedCommand rate b (i,k)) x j -
        coeff rate (pairedCommand rate b (i,k)) y j| ≤ 2 * |x-y|) ∧
    (∀ i x, |x| ≤ b → b/64 ≤ coeff rate (pairedCommand rate b (i,0)) x i) ∧
    (∀ i x y, |x| ≤ b → |y| ≤ b → (b/64)*|x-y| ≤
      |coeff rate (pairedCommand rate b (i,0)) x i -
        coeff rate (pairedCommand rate b (i,0)) y i|) ∧
    (∀ i x y, |x| ≤ b → |y| ≤ b → (b/64)*|x-y| ≤
      |coeff rate (pairedCommand rate b (i,0)) x i * coeff rate (pairedCommand rate b (i,1)) y i -
        coeff rate (pairedCommand rate b (i,1)) x i * coeff rate (pairedCommand rate b (i,0)) y i|) := by
  let g := Real.log 2 / Real.sqrt 2
  have hr (j) : 0 < rate j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hrange j).1
  obtain ⟨hinjective, hvals, hlip⟩ :=
    paired_command_bounds hb (fun j => ⟨hr j, (hrange j).2⟩) hgap hwindow
  refine ⟨hinjective, hvals, hlip, ?_, ?_, ?_⟩
  · intro i x hx
    have hprod : b / 2 ≤ ((2 : ℝ) * b + x) * rate i := by
      have hmul := mul_le_mul_of_nonneg_left (hrange i).1 hb.le
      have hmono := mul_le_mul_of_nonneg_right (show b ≤ 2 * b + x by
        linarith [(abs_le.mp hx).1]) (hr i).le
      linarith
    have hs : b / 2 ≤ Real.sinh (((2 : ℝ) * b + x) * rate i) :=
      hprod.trans (Real.self_le_sinh_iff.mpr (by linarith))
    rw [diag_coeff i 0 hb hx hr horder]
    norm_num
    calc
      b / 64 ≤ (1/4 : ℝ) * (b/2) := by linarith
      _ ≤ g * Real.sinh ((2*b+x)*rate i) := mul_le_mul gain_ge_quarter hs
        (by linarith) gain_positive.le
  · intro i x y hx hy
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg (x-y))).trans
      (diag_slope i hb hx hy hr horder)
    calc
      b / 64 ≤ (1/4 : ℝ) * (1/2) := by linarith
      _ ≤ g * rate i := mul_le_mul gain_ge_quarter (hrange i).1 (by norm_num) gain_positive.le
  · intro i x y hx hy
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg (x-y))).trans
      (diag_det_lower i hb hx hy hr horder)
    have hs : b / 2 ≤ Real.sinh (b * rate i) := by
      have hmul := mul_le_mul_of_nonneg_left (hrange i).1 hb.le
      have hmono := Real.self_le_sinh_iff.mpr (mul_nonneg hb.le (hr i).le)
      linarith
    calc
      b / 64 = (1/4 : ℝ)^2 * (b/2) * (1/2) := by ring
      _ ≤ g^2 * Real.sinh (b * rate i) * rate i := by
        have hp : (1/4 : ℝ)^2 ≤ g^2 := pow_le_pow_left₀ (by norm_num) gain_ge_quarter 2
        have hm := mul_le_mul hp hs (by linarith) (sq_nonneg g)
        exact mul_le_mul hm (hrange i).1 (by norm_num)
          (mul_nonneg (sq_nonneg g) (Real.sinh_nonneg_iff.mpr (mul_nonneg hb.le (hr i).le)))

private theorem unclipped_lipschitz (b t s : ℝ) : ∃ L ≥ 0,
    ∀ x y : ℝ, |x| ≤ b → |y| ≤ b →
      |(Real.log 2 / Real.sqrt 2) * Real.sinh ((t + x) * s - Real.log 2) -
        (Real.log 2 / Real.sqrt 2) * Real.sinh ((t + y) * s - Real.log 2)| ≤ L * |x - y| := by
  let f (x : ℝ) := (Real.log 2 / Real.sqrt 2) * Real.sinh ((t + x) * s - Real.log 2)
  have hf : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (show (1 : WithTop ℕ∞) ≠ 0 by norm_num)
    (convex_Icc (-b) b) isCompact_Icc
  refine ⟨L, L.2, fun x y hx hy => ?_⟩
  have h := hL.dist_le_mul x (abs_le.mp hx) y (abs_le.mp hy)
  simpa only [Real.dist_eq, f] using h

private theorem row_lipschitz {rate : Fin n → ℝ} {b : ℝ} (hb : 0 < b)
    (hr : ∀ j, 0 < rate j) (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i)
    (i j : Fin n) (k : Fin 2) : ∃ L ≥ 0,
    ∀ x y : ℝ, |x| ≤ b → |y| ≤ b →
      |coeff rate (pairedCommand rate b (i, k)) x j -
        coeff rate (pairedCommand rate b (i, k)) y j| ≤ L * |x - y| := by
  by_cases hji : j ≤ i
  · obtain ⟨L, hL, h⟩ := unclipped_lipschitz b (pairedCommand rate b (i,k)) (rate j)
    refine ⟨L, hL, fun x y hx hy => ?_⟩
    rw [coeff, coeff, max_eq_right (active_arg_pos k hb hx hr horder hji).le,
      max_eq_right (active_arg_pos k hb hy hr horder hji).le]
    exact h x y hx hy
  · refine ⟨0, le_rfl, fun x y hx hy => ?_⟩
    rw [coeff_eq_zero k hb hx hr hgap (lt_of_not_ge hji),
      coeff_eq_zero k hb hy hr hgap (lt_of_not_ge hji)]
    simp

private theorem uniform_rows {rate : Fin (n + 1) → ℝ} {b : ℝ} (hb : 0 < b)
    (hr : ∀ j, 0 < rate j) (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i) :
    ∃ B ≥ 1, ∃ m > 0,
      (∀ i k j x, |x| ≤ b → 0 ≤ coeff rate (pairedCommand rate b (i,k)) x j ∧
        coeff rate (pairedCommand rate b (i,k)) x j ≤ B) ∧
      (∀ i k j x y, |x| ≤ b → |y| ≤ b →
        |coeff rate (pairedCommand rate b (i,k)) x j -
          coeff rate (pairedCommand rate b (i,k)) y j| ≤ B * |x-y|) ∧
      (∀ i x, |x| ≤ b → m ≤ coeff rate (pairedCommand rate b (i,0)) x i) ∧
      (∀ i x y, |x| ≤ b → |y| ≤ b → m * |x-y| ≤
        |coeff rate (pairedCommand rate b (i,0)) x i - coeff rate (pairedCommand rate b (i,0)) y i|) ∧
      (∀ i x y, |x| ≤ b → |y| ≤ b → m * |x-y| ≤
        |coeff rate (pairedCommand rate b (i,0)) x i * coeff rate (pairedCommand rate b (i,1)) y i -
          coeff rate (pairedCommand rate b (i,1)) x i * coeff rate (pairedCommand rate b (i,0)) y i|) := by
  classical
  let gain := Real.log 2 / Real.sqrt 2
  let r (a : (Fin (n+1) × Fin 2) × Fin (n+1)) (x : ℝ) :=
    coeff rate (pairedCommand rate b a.1) x a.2
  have hrow (a : (Fin (n+1) × Fin 2) × Fin (n+1)) : ∃ L ≥ 0,
      ∀ x y : ℝ, |x| ≤ b → |y| ≤ b → |r a x - r a y| ≤ L * |x-y| :=
    row_lipschitz hb hr horder hgap a.1.1 a.2 a.1.2
  choose L hL hLip using hrow
  obtain ⟨B, hB⟩ := Finite.exists_le (fun a => max 1 (max (L a) (r a 0 + L a * b)))
  have hB1 : 1 ≤ B := (le_max_left _ _).trans (hB ((0,0),0))
  let q (i : Fin (n+1)) := min (r ((i,0),i) (-b))
    (min (gain * rate i) (gain^2 * Real.sinh (b * rate i) * rate i))
  have hq (i : Fin (n+1)) : 0 < q i := by
    have hx : |-b| ≤ b := by rw [abs_neg, abs_of_pos hb]
    have hc : 0 < r ((i,0),i) (-b) := by
      change 0 < coeff rate (pairedCommand rate b (i,0)) (-b) i
      exact D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget.own_coeff_pos i 0 hb hx hr horder
    have hs := Real.sinh_pos_iff.mpr (mul_pos hb (hr i))
    exact lt_min hc (lt_min (mul_pos gain_positive (hr i))
      (mul_pos (mul_pos (pow_pos gain_positive _) hs) (hr i)))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  have hmin (j : Fin (n+1)) : q i ≤ q j := hi j (Finset.mem_univ _)
  refine ⟨B, hB1, q i, hq i, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k l x hx
    let a := ((j,k),l)
    change 0 ≤ r a x ∧ r a x ≤ B
    constructor
    · exact mul_nonneg gain_positive.le (Real.sinh_nonneg_iff.mpr (le_max_left 0 _))
    · have h := hLip a x 0 hx (by simpa using hb.le)
      rw [sub_zero] at h
      have he := (le_abs_self (r a x - r a 0)).trans
        (h.trans (mul_le_mul_of_nonneg_left hx (hL a)))
      have hupper : r a x ≤ r a 0 + L a * b := by linarith
      exact hupper.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hB a)))
  · intro j k l x y hx hy
    let a := ((j,k),l)
    exact (hLip a x y hx hy).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (hB a))) (abs_nonneg _))
  · intro j x hx
    have hmin' := (hmin j).trans (min_le_left _ _)
    refine hmin'.trans ?_
    change coeff rate (pairedCommand rate b (j,0)) (-b) j ≤
      coeff rate (pairedCommand rate b (j,0)) x j
    have hneg : |-b| ≤ b := by rw [abs_neg, abs_of_pos hb]
    rw [diag_coeff j 0 hb hneg hr horder, diag_coeff j 0 hb hx hr horder]
    exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr
      (mul_le_mul_of_nonneg_right (add_le_add_right (abs_le.mp hx).1 _) (hr j).le)) gain_positive.le
  · intro j x y hx hy
    exact (mul_le_mul_of_nonneg_right ((hmin j).trans ((min_le_right _ _).trans
      (min_le_left _ _))) (abs_nonneg _)).trans (diag_slope j hb hx hy hr horder)
  · intro j x y hx hy
    exact (mul_le_mul_of_nonneg_right ((hmin j).trans ((min_le_right _ _).trans
      (min_le_right _ _))) (abs_nonneg _)).trans (diag_det_lower j hb hx hy hr horder)


private theorem abs_weighted_sum_le {ι : Type*} (s : Finset ι) (a v : ι → ℝ) {B : ℝ}
    (hB : ∀ j ∈ s, |a j| ≤ B) : |∑ j ∈ s, a j * v j| ≤ B * ∑ j ∈ s, |v j| := by
  calc
    |∑ j ∈ s, a j * v j| ≤ ∑ j ∈ s, |a j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, B * |v j| := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hB j hj) (abs_nonneg _)
    _ = B * ∑ j ∈ s, |v j| := (mul_sum _ _ _).symm

private def triangularFactor (n : ℕ) (m B : ℝ) : ℝ :=
  (1 + (1 + B * n) / m) ^ n

private theorem triangular_bound_explicit (m B : ℝ) (hm : 0 < m) (hB : 0 ≤ B) :
    1 ≤ triangularFactor n m B ∧ ∀ (a : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (k : ℕ) (ε : ℝ),
      (∀ i, m ≤ a i i) → (∀ i j, |a i j| ≤ B) → (∀ i j, i < j → a i j = 0) →
      0 ≤ ε → (∀ i, i.val < k → |∑ j, a i j * v j| ≤ ε) →
      ∀ i, i.val < k → |v i| ≤ triangularFactor n m B * ε := by
  let D := 1 + (1 + B * n) / m
  have hD : 1 ≤ D := le_add_of_nonneg_right (div_nonneg (by positivity) hm.le)
  have hmD : 1 + B * n ≤ m * D := by
    dsimp [D]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hm.ne']
    exact le_add_of_nonneg_left hm.le
  refine ⟨one_le_pow₀ hD, ?_⟩
  intro a v k ε hdiag hupper hzero hε hread i hi
  suffices hrec : ∀ l : Fin n, l.val < k → |v l| ≤ D ^ (l.val + 1) * ε by
    exact (hrec i hi).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD i.isLt) hε)
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro hl
    have hrest : (∑ j ∈ Iio l, |v j|) ≤ n * (D ^ l.val * ε) := by
      calc
        _ ≤ ∑ _j ∈ Iio l, D ^ l.val * ε := by
          apply sum_le_sum
          intro j hj
          have hjl : j < l := mem_Iio.mp hj
          exact (ih j hjl (lt_trans hjl hl)).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hD hjl) hε)
        _ = ((Iio l).card : ℝ) * (D ^ l.val * ε) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          gcongr
          exact_mod_cast (Finset.card_le_univ (s := Iio l)).trans_eq (Fintype.card_fin n)
    have hfull : ∑ j, a l j * v j = (∑ j ∈ Iio l, a l j * v j) + a l l * v l := by
      rw [add_comm (∑ j ∈ Iio l, a l j * v j), ← sum_insert (f := fun j => a l j * v j) (show l ∉ Iio l by simp)]
      apply (sum_subset (subset_univ _ ) ?_).symm
      intro j _ hj
      simp only [mem_insert, mem_Iio, not_or] at hj
      have hlj : l < j := lt_of_le_of_ne (le_of_not_gt hj.2) (fun h => hj.1 h.symm)
      simp [hzero l j hlj]
    have hrow : m * |v l| ≤ ε + B * (n * (D ^ l.val * ε)) := by
      calc
        _ ≤ a l l * |v l| := mul_le_mul_of_nonneg_right (hdiag l) (abs_nonneg _)
        _ = |a l l * v l| := by rw [abs_mul, abs_of_nonneg (hm.le.trans (hdiag l))]
        _ = |(∑ j, a l j * v j) - (∑ j ∈ Iio l, a l j * v j)| := by rw [hfull, add_sub_cancel_left]
        _ ≤ |∑ j, a l j * v j| + |∑ j ∈ Iio l, a l j * v j| := abs_sub _ _
        _ ≤ _ := add_le_add (hread l hl)
          ((abs_weighted_sum_le (Iio l) (a l) v (fun j _ => hupper l j)).trans
            (mul_le_mul_of_nonneg_left hrest hB))
    have hbase : ε ≤ D ^ l.val * ε := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hD) hε
    apply le_of_mul_le_mul_left _ hm
    calc
      m * |v l| ≤ ε + B * (n * (D ^ l.val * ε)) := hrow
      _ ≤ (1 + B * n) * (D ^ l.val * ε) := by nlinarith
      _ ≤ m * D * (D ^ l.val * ε) := mul_le_mul_of_nonneg_right hmD (by positivity)
      _ = m * (D ^ (l.val + 1) * ε) := by rw [pow_succ]; ring

private theorem triangular_bound (m B : ℝ) (hm : 0 < m) (hB : 0 ≤ B) :
    ∃ T ≥ 1, ∀ (a : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (k : ℕ) (ε : ℝ),
      (∀ i, m ≤ a i i) → (∀ i j, |a i j| ≤ B) → (∀ i j, i < j → a i j = 0) →
      0 ≤ ε → (∀ i, i.val < k → |∑ j, a i j * v j| ≤ ε) →
      ∀ i, i.val < k → |v i| ≤ T * ε := by
  exact ⟨triangularFactor n m B, triangular_bound_explicit m B hm hB⟩

private theorem observation_difference {ι : Type*} (s : Finset ι) (a b p q : ι → ℝ)
    {B δ : ℝ} (hp : ∀ j, 0 ≤ p j) (hB : ∀ j ∈ s, |b j| ≤ B)
    (hL : ∀ j ∈ s, |a j - b j| ≤ B * δ) :
    |∑ j ∈ s, (a j * p j - b j * q j)| ≤
      B * (∑ j ∈ s, |p j - q j|) + B * δ * ∑ j ∈ s, p j := by
  have hd (j : ι) : a j * p j - b j * q j = b j * (p j - q j) + (a j - b j) * p j := by ring
  simp_rw [hd, sum_add_distrib]
  have hpert : |∑ j ∈ s, (a j - b j) * p j| ≤ B * δ * ∑ j ∈ s, p j := by
    simpa only [abs_of_nonneg (hp _)] using
      (abs_weighted_sum_le s (fun j => a j - b j) p hL)
  exact (abs_add_le _ _).trans (add_le_add (abs_weighted_sum_le s b (fun j => p j - q j) hB) hpert)

private theorem prefix_difference_explicit (m B : ℝ) (hm : 0 < m) (hB : 0 ≤ B) :
    1 ≤ triangularFactor n m B ∧ ∀ (a b : Fin n → Fin n → ℝ) (p q : Fin n → ℝ) (k : ℕ) (E δ : ℝ),
      (∀ i, m ≤ b i i) → (∀ i j, |b i j| ≤ B) → (∀ i j, i < j → a i j = 0 ∧ b i j = 0) →
      (∀ i, 0 ≤ p i) → 0 ≤ E → 0 ≤ δ →
      (∀ i j, |a i j - b i j| ≤ B * δ) →
      (∀ i, i.val < k → |(∑ j, a i j * p j) - (∑ j, b i j * q j)| ≤ E) →
      ∀ i, i.val < k → |p i - q i| ≤ triangularFactor n m B * (E + B * δ * ∑ j ∈ univ.filter (fun j => j.val < k), p j) := by
  obtain ⟨hT,hSolve⟩ := triangular_bound_explicit (n := n) m B hm hB
  refine ⟨hT,?_⟩
  intro a b p q k E δ hdiag hupper hzero hp hE hδ hL hRead
  let s := univ.filter (fun j : Fin n => j.val < k)
  apply hSolve b (fun j => p j - q j) k (E + B * δ * ∑ j ∈ s, p j) hdiag hupper
    (fun i j hij => (hzero i j hij).2)
  · exact add_nonneg hE (mul_nonneg (mul_nonneg hB hδ) (sum_nonneg (fun j _ => hp j)))
  · intro i hi
    have hsplit : (∑ j, b i j * (p j - q j)) =
        ((∑ j, a i j * p j) - (∑ j, b i j * q j)) - ∑ j, (a i j - b i j) * p j := by
      simp_rw [mul_sub, sub_mul, sum_sub_distrib]
      abel
    have htruncate : (∑ j, (a i j - b i j) * p j) = ∑ j ∈ s, (a i j - b i j) * p j := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro j _ hj
      have hj' : k ≤ j.val := by simpa [s] using hj
      have hij : i < j := hi.trans_le hj'
      simp [(hzero i j hij).1, (hzero i j hij).2]
    rw [hsplit, htruncate]
    have hpert : |∑ j ∈ s, (a i j - b i j) * p j| ≤ B * δ * ∑ j ∈ s, p j := by
      have h := abs_weighted_sum_le s (fun j => a i j - b i j) p (fun j _ => hL i j)
      simpa only [abs_of_nonneg (hp _)] using h
    exact (abs_sub _ _).trans (add_le_add (hRead i hi) hpert)

private theorem prefix_difference (m B : ℝ) (hm : 0 < m) (hB : 0 ≤ B) :
    ∃ T ≥ 1, ∀ (a b : Fin n → Fin n → ℝ) (p q : Fin n → ℝ) (k : ℕ) (E δ : ℝ),
      (∀ i, m ≤ b i i) → (∀ i j, |b i j| ≤ B) → (∀ i j, i < j → a i j = 0 ∧ b i j = 0) →
      (∀ i, 0 ≤ p i) → 0 ≤ E → 0 ≤ δ →
      (∀ i j, |a i j - b i j| ≤ B * δ) →
      (∀ i, i.val < k → |(∑ j, a i j * p j) - (∑ j, b i j * q j)| ≤ E) →
      ∀ i, i.val < k → |p i - q i| ≤ T * (E + B * δ * ∑ j ∈ univ.filter (fun j => j.val < k), p j) := by
  exact ⟨triangularFactor n m B, prefix_difference_explicit m B hm hB⟩

private theorem paired_residual {a₀ a₁ b₀ b₁ p q B m δ R : ℝ}
    (hp : 0 ≤ p) (hB : 0 ≤ B) (hb₀ : |b₀| ≤ B) (hb₁ : |b₁| ≤ B)
    (hdet : m * δ ≤ |a₀*b₁ - a₁*b₀|)
    (h₀ : |a₀*p - b₀*q| ≤ R) (h₁ : |a₁*p - b₁*q| ≤ R) : m * p * δ ≤ 2 * B * R := by
  have hid : p * (a₀*b₁ - a₁*b₀) = b₁ * (a₀*p - b₀*q) - b₀ * (a₁*p - b₁*q) := by ring
  have habs : |p * (a₀*b₁ - a₁*b₀)| = p * |a₀*b₁ - a₁*b₀| := by rw [abs_mul, abs_of_nonneg hp]
  calc
    _ = p * (m * δ) := by ring
    _ ≤ p * |a₀*b₁ - a₁*b₀| := mul_le_mul_of_nonneg_left hdet hp
    _ = |p * (a₀*b₁ - a₁*b₀)| := habs.symm
    _ ≤ |b₁ * (a₀*p - b₀*q)| + |b₀ * (a₁*p - b₁*q)| := by rw [hid]; exact abs_sub _ _
    _ ≤ B * R + B * R := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hb₁ h₀ (abs_nonneg _) hB) (mul_le_mul hb₀ h₁ (abs_nonneg _) hB)
    _ = _ := by ring

private theorem last_residual {a b p q B m δ : ℝ}
    (hp : 0 ≤ p) (hb : |b| ≤ B) (hs : m * δ ≤ |a-b|) :
    m * p * δ ≤ |a*p - b*q| + B * |p-q| := by
  have hid : p * (a-b) = (a*p - b*q) - b*(p-q) := by ring
  calc
    _ = p * (m * δ) := by ring
    _ ≤ p * |a-b| := mul_le_mul_of_nonneg_left hs hp
    _ = |p * (a-b)| := by rw [abs_mul, abs_of_nonneg hp]
    _ ≤ |a*p - b*q| + |b*(p-q)| := by rw [hid]; exact abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) _

private theorem sum_match_last {p q : Fin (n+1) → ℝ} {k : Fin (n+1)} (hk : k.val = n)
    (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1) :
    |p k - q k| ≤ ∑ j ∈ univ.filter (fun j => (j : Fin (n+1)).val < k.val), |p j - q j| := by
  let s := univ.filter (fun j : Fin (n+1) => j.val < k.val)
  have hnk : k ∉ s := by simp [s]
  have hUnion : insert k s = univ := by
    ext j
    simp only [mem_insert, mem_filter, mem_univ, true_and, iff_true, s]
    rcases lt_or_eq_of_le (show j.val ≤ k.val by omega) with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)
  have hsum : p k - q k = -∑ j ∈ s, (p j - q j) := by
    have h : ∑ j, (p j - q j) = 0 := by rw [sum_sub_distrib, hp1, hq1, sub_self]
    rw [← hUnion, sum_insert hnk] at h
    linarith
  rw [hsum, abs_neg]
  exact abs_sum_le_sum_abs _ _


private def crossing (threshold : ℕ → ℝ) (entry : ℝ × ℕ) : Bool :=
  decide (threshold entry.2 < entry.1)

private def firstCrossing (threshold : ℕ → ℝ) (history : List ℝ) : Option ℕ :=
  history.zipIdx.findIdx? (crossing threshold)

private theorem no_crossing_iff {threshold : ℕ → ℝ} {history : List ℝ} :
    firstCrossing threshold history = none ↔
      ∀ j (hj : j < history.length), history[j] ≤ threshold j := by
  rw [firstCrossing, List.findIdx?_eq_none_iff, List.forall_mem_zipIdx']
  simp [crossing, not_lt]

private theorem first_crossing_iff {threshold : ℕ → ℝ} {history : List ℝ} {k : ℕ} :
    firstCrossing threshold history = some k ↔
      ∃ hk : k < history.length, threshold k < history[k] ∧
        ∀ j (hj : j < k), history[j]'(hj.trans hk) ≤ threshold j := by
  simp [firstCrossing, List.findIdx?_eq_some_iff_getElem, crossing, not_lt]

private def noisyRow (threshold : ℕ → ℝ) (history : List ℝ) : Fin (n + 1) × Fin 2 :=
  let index : ℕ × Fin 2 := match firstCrossing threshold history with
    | none => (history.length, 0)
    | some k => if history.length = k + 1 then (k,1) else (history.length-1,0)
  (⟨index.1 % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩, index.2)

private theorem no_crossing_at_take {threshold : ℕ → ℝ} {h : List ℝ} {k l : ℕ}
    (hl : l ≤ k) (hk : k ≤ h.length)
    (hbefore : ∀ j (hj : j < k), h[j]'(hj.trans_le hk) ≤ threshold j) :
    firstCrossing threshold (h.take l) = none := by
  rw [no_crossing_iff]
  intro j hj
  have hjl : j < l := hj.trans_le (List.length_take_le _ _)
  simpa using hbefore j (hjl.trans_le hl)

private theorem first_crossing_at_take {threshold : ℕ → ℝ} {h : List ℝ} {k l : ℕ}
    (hkl : k < l) (hl : l ≤ h.length)
    (hhit : threshold k < h[k]'(hkl.trans_le hl))
    (hbefore : ∀ j (hj : j < k), h[j]'(hj.trans (hkl.trans_le hl)) ≤ threshold j) :
    firstCrossing threshold (h.take l) = some k := by
  rw [first_crossing_iff]
  have hlen : (h.take l).length = l := by simp [List.length_take, min_eq_left hl]
  refine ⟨by omega, ?_, ?_⟩
  · simpa using hhit
  · intro j hj
    simpa using hbefore j hj

private theorem rows_for_history {threshold : ℕ → ℝ} {h : List ℝ}
    (hlen : h.length = n + 1) :
    ∃ (k : Fin (n + 1)),
      (∀ j (hj : j < k.val), h[j]'(by omega) ≤ threshold j) ∧
      (∀ j : Fin (n + 1), j ≤ k → noisyRow threshold (h.take j.val) = (j,0)) ∧
      (k.val = n ∨ (k.val < n ∧ threshold k.val < h[k.val]'(by omega) ∧
        noisyRow threshold (h.take (k.val+1)) = (k,1) ∧
        ∀ j : Fin (n + 1), k < j → j.val < n →
          noisyRow threshold (h.take (j.val+1)) = (j,0))) := by
  have hn : n ≤ h.length := by omega
  have htake : (h.take n).length = n := by simp [List.length_take, min_eq_left hn]
  cases hc : firstCrossing threshold (h.take n) with
  | none =>
    let k : Fin (n+1) := ⟨n, by omega⟩
    have hs := no_crossing_iff.mp hc
    have hbefore (j : ℕ) (hj : j < n) : h[j]'(hj.trans_le hn) ≤ threshold j := by
      have hrow := hs j (by omega)
      rw [List.getElem_take] at hrow
      exact hrow
    refine ⟨k, hbefore, ?_, Or.inl rfl⟩
    intro j hj
    have hf := no_crossing_at_take (threshold := threshold) (show j.val ≤ n from hj) hn hbefore
    have hlen' : (h.take j.val).length = j.val := by simp [List.length_take, min_eq_left (by omega : j.val ≤ h.length)]
    simp [noisyRow, hf, hlen', Nat.mod_eq_of_lt j.isLt]
  | some i =>
    obtain ⟨hi, hhit, hprev⟩ := first_crossing_iff.mp hc
    have hi' : i < n := htake ▸ hi
    let k : Fin (n+1) := ⟨i, by omega⟩
    have hhit' : threshold i < h[i]'(hi'.trans_le hn) := by simpa using hhit
    have hbefore (j : ℕ) (hj : j < i) : h[j]'(hj.trans (hi'.trans_le hn)) ≤ threshold j := by
      simpa using hprev j hj
    refine ⟨k, hbefore, ?_, Or.inr ⟨hi', hhit', ?_, ?_⟩⟩
    · intro j hj
      have hf := no_crossing_at_take (threshold := threshold) (show j.val ≤ i from hj)
        (hi'.le.trans hn) hbefore
      have hlen' : (h.take j.val).length = j.val := by simp [List.length_take, min_eq_left (by omega : j.val ≤ h.length)]
      simp [noisyRow, hf, hlen', Nat.mod_eq_of_lt j.isLt]
    · have hf := first_crossing_at_take (by omega : i < i+1) (show i+1 ≤ h.length by omega) hhit' hbefore
      have hlen' : (h.take (i+1)).length = i+1 := by simp [List.length_take, min_eq_left (by omega : i+1 ≤ h.length)]
      simp [noisyRow, hf, hlen', Nat.mod_eq_of_lt k.isLt, k]
    · intro j hj hjn
      have hki : i < j.val := hj
      have hf := first_crossing_at_take (by omega : i < j.val+1)
        (show j.val+1 ≤ h.length by omega) hhit' hbefore
      have hlen' : (h.take (j.val+1)).length = j.val+1 := by
        simp [List.length_take, min_eq_left (by omega : j.val+1 ≤ h.length)]
      simp [noisyRow, hf, hlen', Nat.mod_eq_of_lt j.isLt, show j.val ≠ i by omega]

private theorem noisyRow_injective {n : ℕ} {threshold : ℕ → ℝ} {h : List ℝ}
    (hlen : h.length = n+1) :
    Function.Injective (fun j : Fin (n+1) => noisyRow (n := n) threshold (h.take j.val)) := by
  obtain ⟨k,_,hbefore,hcase⟩ := rows_for_history (n := n) (threshold := threshold) hlen
  rcases hcase with hk | ⟨hkn,_,hpaired,hafter⟩
  · intro i j he
    change noisyRow (n := n) threshold (h.take i.val) = noisyRow (n := n) threshold (h.take j.val) at he
    have hi : i ≤ k := by change i.val ≤ k.val; omega
    have hj : j ≤ k := by change j.val ≤ k.val; omega
    rw [hbefore i hi, hbefore j hj] at he
    exact congrArg Prod.fst he
  · let position (index : Fin (n+1) × Fin 2) : ℕ :=
      index.1.val + if index.2 = 1 ∨ k < index.1 then 1 else 0
    have hinv (i : Fin (n+1)) : position (noisyRow threshold (h.take i.val)) = i.val := by
      by_cases hi : i ≤ k
      · rw [hbefore i hi]
        have hki : ¬ k < i := not_lt_of_ge hi
        simp [position, hki]
      · by_cases hs : i.val = k.val+1
        · rw [hs, hpaired]
          simp [position]
        · have hlt : k.val < i.val := (lt_of_not_ge hi : k < i)
          let p : Fin (n+1) := ⟨i.val-1, by omega⟩
          have hp : k < p := by change k.val < p.val; dsimp [p]; omega
          have hpn : p.val < n := by dsimp [p]; omega
          have he : i.val = p.val+1 := by dsimp [p]; omega
          rw [he, hafter p hp hpn]
          simp [position, hp]
    intro i j h
    exact Fin.ext ((hinv i).symm.trans ((congrArg position h).trans (hinv j)))

private theorem sum_at_cell {r p : Fin (n+1) → ℝ} {k : Fin (n+1)} (hz : ∀ j, k < j → r j = 0) :
    (∑ j, r j * p j) = ∑ j ∈ univ.filter (fun j : Fin (n+1) => j.val < k.val), r j * p j + r k * p k := by
  let s := univ.filter (fun j : Fin (n+1) => j.val < k.val)
  change (∑ j, r j * p j) = (∑ j ∈ s, r j * p j) + r k * p k
  have hnk : k ∉ s := by simp [s]
  rw [add_comm (∑ j ∈ s, r j * p j), ← sum_insert (f := fun j => r j * p j) hnk]
  apply (sum_subset (subset_univ _) ?_).symm
  intro j _ hj
  simp only [mem_insert, s, mem_filter, mem_univ, true_and, not_or, not_lt] at hj
  exact (by rw [hz j (lt_of_le_of_ne hj.2 (fun h => hj.1 h.symm)), zero_mul])

private theorem cell_mass_observation_le {a p : Fin (n+1) → ℝ} (k : Fin (n+1))
    {m : ℝ} (ha : ∀ j, 0 ≤ a j) (hp : ∀ j, 0 ≤ p j) (hm : m ≤ a k) :
    m * p k ≤ ∑ j, a j * p j :=
  (mul_le_mul_of_nonneg_right hm (hp k)).trans
    (single_le_sum (fun j _ => mul_nonneg (ha j) (hp j)) (mem_univ k))

private theorem fit_difference {a b z η : ℝ} (ha : |a-z| ≤ η) (hb : |b-z| ≤ η) :
    |a-b| ≤ 2*η := by
  rw [show a-b = (a-z)-(b-z) by ring]
  exact (abs_sub _ _).trans (by linarith)

private theorem sum_prefix_bound {u : Fin (n+1) → ℝ} {k : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ i, i.val < k → u i ≤ L) :
    (∑ i ∈ univ.filter (fun i : Fin (n+1) => i.val < k), u i) ≤ (n+1 : ℕ) * L := by
  let s := univ.filter (fun i : Fin (n+1) => i.val < k)
  calc
    _ ≤ ∑ _i ∈ s, L := sum_le_sum (fun i hi => hu i (mem_filter.mp hi).2)
    _ = (s.card : ℝ)*L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hL
      exact_mod_cast (Finset.card_le_univ (s := s)).trans_eq (Fintype.card_fin (n+1))

/-- A uniform stability constant for the threshold scan with certified row bounds. -/
@[expose] def stabilityConstant (size : ℕ) (b B m : ℝ) : ℝ :=
  let N : ℝ := size
  let T := (1 + (1+B*N)/m)^size
  let H := B * (1+B*N*T)
  let J := 2*B*(1+H) + 2*H + 1
  let R := 1 + (2*N/m)*(4*B + 4*B*J/m)
  let c := (R^(size-1))⁻¹
  let L := 8*B*J/(m*c)
  L + N*T*(2+B*L) + 4*(1+2*b)/c

set_option maxHeartbeats 800000 in
private theorem threshold_scan_bound_explicit (row : Fin (n+1) × Fin 2 → ℝ → Fin (n+1) → ℝ)
    {b B m : ℝ} (hb : 0 < b) (hB : 1 ≤ B) (hm : 0 < m)
    (hvals : ∀ i k j x, |x|≤b → 0 ≤ row (i,k) x j ∧ row (i,k) x j ≤ B)
    (hlip : ∀ i k j x y, |x|≤b → |y|≤b → |row (i,k) x j - row (i,k) y j| ≤ B*|x-y|)
    (hdiag : ∀ i x, |x|≤b → m ≤ row (i,0) x i)
    (hslope : ∀ i x y, |x|≤b → |y|≤b → m*|x-y| ≤ |row (i,0) x i-row (i,0) y i|)
    (hdet : ∀ i x y, |x|≤b → |y|≤b → m*|x-y| ≤
      |row (i,0) x i * row (i,1) y i - row (i,1) x i * row (i,0) y i|)
    (hzero : ∀ i k j x, |x|≤b → i < j → row (i,k) x j = 0) :
    ∃ (threshold : ℕ → ℝ), 0 < stabilityConstant (n+1) b B m ∧
      ∀ (h : List ℝ), h.length = n+1 → ∀ (p q : Fin (n+1) → ℝ) (x y η : ℝ),
      (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) → (∑ j,p j)=1 → (∑ j,q j)=1 →
      |x|≤b → |y|≤b → 0 ≤ η →
      (∀ l (hl : l < h.length), |row (noisyRow threshold (h.take l)) x ⬝ᵥ p - h[l]| ≤ η) →
      (∀ l (hl : l < h.length), |row (noisyRow threshold (h.take l)) y ⬝ᵥ q - h[l]| ≤ η) →
      |x-y| ≤ stabilityConstant (n+1) b B m * η ∧ ∀ j, |p j-q j| ≤ stabilityConstant (n+1) b B m * η := by
  classical
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let T := triangularFactor (n+1) m B
  obtain ⟨hT,ht⟩ := prefix_difference_explicit (n := n+1) m B hm hB0.le
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  let N : ℝ := (n+1 : ℕ)
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  let H := B * (1+B*N*T)
  let J := 2*B*(1+H) + 2*H + 1
  let R := 1 + (2*N/m)*(4*B + 4*B*J/m)
  have hH : 0 < H := by dsimp [H]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hR : 1 ≤ R := by dsimp [R]; exact le_add_of_nonneg_right (by positivity)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let c := (R^n)⁻¹
  let threshold (j : ℕ) := c*R^j
  have hc : 0 < c := inv_pos.mpr (pow_pos hR0 n)
  have hthresh (j : ℕ) : c ≤ threshold j := by
    simpa [threshold] using mul_le_mul_of_nonneg_left (one_le_pow₀ (n := j) hR) hc.le
  have hthresh_le (j : ℕ) (hj : j ≤ n) : threshold j ≤ 1 := by
    dsimp [threshold, c]
    rw [← inv_mul_cancel₀ (pow_pos hR0 n).ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hj) (by positivity)
  have hstep (j k : ℕ) (hj : j < k) : R*threshold j ≤ threshold k := by
    dsimp [threshold]
    rw [← mul_assoc, mul_comm R c, mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hj) hc.le
  let A := 2*N/m
  have hA : 0 < A := by dsimp [A]; positivity
  have hR₁ : 4*B*A ≤ R := by
    dsimp [R,A]
    nlinarith [mul_nonneg (div_nonneg (by positivity : 0 ≤ 4*B*J) hm.le)
      (div_nonneg (by positivity : 0 ≤ 2*N) hm.le)]
  have hR₂ : 4*B*J/m*A ≤ R := by
    dsimp [R,A]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 4*B)
      (div_nonneg (by positivity : 0 ≤ 2*N) hm.le)]
  let L := 8*B*J/(m*c)
  have hL : 0 < L := by dsimp [L]; positivity
  let C := L + N*T*(2+B*L) + 4*(1+2*b)/c
  have hC : 0 < C := by dsimp [C]; positivity
  have hCeq : stabilityConstant (n+1) b B m = C := by
    simp only [stabilityConstant, N, T, triangularFactor, H, J, R, c, L, C, Nat.add_sub_cancel]
  rw [hCeq]
  refine ⟨threshold,hC,?_⟩
  intro h hlen p q x y η hp hq hp1 hq1 hx hy hη hpFit hqFit
  have hp_le (j) : p j ≤ 1 := hp1 ▸ single_le_sum (fun i _ => hp i) (mem_univ j)
  have hq_le (j) : q j ≤ 1 := hq1 ▸ single_le_sum (fun i _ => hq i) (mem_univ j)
  by_cases hnoise : c ≤ 4*η
  · have hsmall : 1+2*b ≤ (4*(1+2*b)/c)*η := by
      have he := mul_le_mul_of_nonneg_left hnoise (show 0 ≤ 1+2*b by positivity)
      rw [show 4*(1+2*b)/c*η = ((1+2*b)*(4*η))/c by ring]
      exact (le_div_iff₀ hc).mpr he
    have hCa : (4*(1+2*b)/c)*η ≤ C*η := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by dsimp [L]; positivity)) hη
    refine ⟨?_, fun j => ?_⟩
    · exact (abs_sub _ _).trans (by linarith [hx,hy,hsmall,hCa])
    · exact (abs_le.mpr ⟨by linarith [hp j, hq_le j],by linarith [hq j,hp_le j]⟩ : |p j-q j| ≤ 1).trans
        (by linarith [hsmall,hCa])
  · obtain ⟨k,hBefore,hFirst,hBranch⟩ := rows_for_history (threshold := threshold) hlen
    let s := univ.filter (fun j : Fin (n+1) => j.val < k.val)
    let σ := ∑ j ∈ s, p j
    let E := 2*η
    let δ := |x-y|
    have hσ : 0 ≤ σ := sum_nonneg (fun j _ => hp j)
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hδ : 0 ≤ δ := abs_nonneg _
    have hfit (l : ℕ) (hl : l < h.length) :
        |(∑ j, row (noisyRow threshold (h.take l)) x j * p j) -
          (∑ j, row (noisyRow threshold (h.take l)) y j * q j)| ≤ E :=
      fit_difference (hpFit l hl) (hqFit l hl)
    have hfirstDiff (j : Fin (n+1)) (hj : j ≤ k) :
        |(∑ l, row (j,0) x l * p l)-(∑ l, row (j,0) y l * q l)| ≤ E := by
      have hh := hfit j.val (by omega)
      rwa [hFirst j hj] at hh
    have hprevBound (j : Fin (n+1)) (hj : j.val < k.val) :
        p j ≤ 2*threshold k.val/(m*R) := by
      have hmass := cell_mass_observation_le j (fun i => (hvals j 0 i x hx).1) hp (hdiag j x hx)
      have hread := hpFit j.val (by omega)
      rw [hFirst j (le_of_lt hj), dotProduct] at hread
      have hsum : (∑ i, row (j,0) x i * p i) ≤ threshold j.val + η := by
        linarith [(abs_le.mp hread).2,hBefore j.val hj]
      have hlocal : m*p j ≤ 2*threshold j.val := by
        linarith [hthresh j.val]
      apply (le_div_iff₀ (mul_pos hm hR0)).mpr
      have hmul := mul_le_mul_of_nonneg_left hlocal hR0.le
      nlinarith [hstep j.val k.val hj]
    have hσ_bound : R*σ ≤ A*threshold k.val := by
      have hbnd := sum_prefix_bound (n := n) (u := p) (k := k.val)
        (show 0 ≤ 2*threshold k.val/(m*R) by have := hthresh k.val; positivity) hprevBound
      change σ ≤ N * (2 * threshold k.val / (m * R)) at hbnd
      calc
        R*σ ≤ R*(N*(2*threshold k.val/(m*R))) := mul_le_mul_of_nonneg_left hbnd hR0.le
        _ = A*threshold k.val := by dsimp [A]; field_simp [hm.ne',hR0.ne']
    have hsmall₁ : 4*B*σ ≤ threshold k.val := by
      apply le_of_mul_le_mul_left _ hA
      calc
        A*(4*B*σ) = (4*B*A)*σ := by ring
        _ ≤ R*σ := mul_le_mul_of_nonneg_right hR₁ hσ
        _ ≤ _ := hσ_bound
    have hsmall₂ : 4*B*J*σ ≤ m*threshold k.val := by
      suffices h : (4*B*J/m)*σ ≤ threshold k.val by
        rw [div_mul_eq_mul_div] at h
        exact (div_le_iff₀ hm).mp h |>.trans_eq (mul_comm _ _)
      apply le_of_mul_le_mul_left _ hA
      calc
        A*((4*B*J/m)*σ) = (4*B*J/m*A)*σ := by ring
        _ ≤ R*σ := mul_le_mul_of_nonneg_right hR₂ hσ
        _ ≤ _ := hσ_bound
    have hrow_abs (i : Fin (n+1)) (a : Fin 2) (j : Fin (n+1)) : |row (i,a) y j| ≤ B := by
      rw [abs_of_nonneg (hvals i a j y hy).1]
      exact (hvals i a j y hy).2
    have hcoeff_diff (i : Fin (n+1)) (a : Fin 2) (j : Fin (n+1)) :
        |row (i,a) x j-row (i,a) y j| ≤ B*δ := hlip i a j x y hx hy
    have husePrefix {l : ℕ}
        (hread : ∀ i : Fin (n+1), i.val < l →
          |(∑ j, row (i,0) x j * p j)-(∑ j,row (i,0) y j*q j)| ≤ E) :=
      ht (fun i => row (i,0) x) (fun i => row (i,0) y) p q l E δ
        (fun i => hdiag i y hy) (fun i j => hrow_abs i 0 j)
        (fun i j hij => ⟨hzero i 0 j x hx hij,hzero i 0 j y hy hij⟩)
        hp hE hδ (fun i j => hcoeff_diff i 0 j) hread
    have hmassBefore : (∑ j ∈ s, |p j-q j|) ≤ N*T*(E+B*δ*σ) := by
      have hval := husePrefix (l := k.val) (fun i hi => hfirstDiff i (le_of_lt hi))
      have hbound := sum_prefix_bound (n := n) (u := fun i => |p i-q i|)
        (k := k.val) (L := T*(E+B*δ*σ)) (by positivity) hval
      convert hbound using 1
      ring
    let U := E+σ*δ
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hEU : E ≤ U := by dsimp [U]; exact le_add_of_nonneg_right (mul_nonneg hσ hδ)
    have hbase : E+B*δ*σ ≤ B*U := by
      dsimp [U]
      have := mul_le_mul_of_nonneg_right hB hE
      linarith only [this]
    have hmassNumerator : B*(N*T*(E+B*δ*σ)) ≤ (H-B)*U := by
      calc
        _ ≤ B*(N*T*(B*U)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbase (by positivity)) hB0.le
        _ = _ := by dsimp [H]; ring
    have hprevious (a : Fin 2) :
        |(∑ j ∈ s, row (k,a) x j*p j)-(∑ j ∈ s,row (k,a) y j*q j)| ≤ H*(E+σ*δ) := by
      rw [← sum_sub_distrib]
      have h := observation_difference s (row (k,a) x) (row (k,a) y) p q hp
        (fun j _ => hrow_abs k a j) (fun j _ => hcoeff_diff k a j)
      refine h.trans ?_
      change B * (∑ j ∈ s, |p j-q j|) + B*δ*σ ≤ H*(E+σ*δ)
      calc
        _ ≤ B * (N*T*(E+B*δ*σ)) + B*δ*σ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hmassBefore hB0.le) _
        _ ≤ (H-B)*U+B*U := by
          apply add_le_add hmassNumerator
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by change δ*σ ≤ E+σ*δ; nlinarith only [hE]) hB0.le
        _ = _ := by dsimp [U]; ring
    have hown (a : Fin 2)
        (hrow : |(∑ j, row (k,a) x j*p j)-(∑ j,row (k,a) y j*q j)| ≤ E) :
        |row (k,a) x k*p k-row (k,a) y k*q k| ≤ E + H*(E+σ*δ) := by
      rw [sum_at_cell (p := p) (k := k) (fun j hj => hzero k a j x hx hj),
        sum_at_cell (p := q) (k := k) (fun j hj => hzero k a j y hy hj)] at hrow
      change |((∑ j ∈ s, row (k,a) x j*p j)+row (k,a) x k*p k) -
        ((∑ j ∈ s,row (k,a) y j*q j)+row (k,a) y k*q k)| ≤ E at hrow
      set u := ∑ j ∈ s, row (k,a) x j*p j
      set v := ∑ j ∈ s, row (k,a) y j*q j
      rw [show row (k,a) x k*p k-row (k,a) y k*q k =
        (u+row (k,a) x k*p k-(v+row (k,a) y k*q k))-(u-v) by ring]
      exact (abs_sub _ _).trans (add_le_add hrow (hprevious a))
    have hbound : threshold k.val ≤ 2*B*p k ∧ m*p k*δ ≤ J*(E+σ*δ) := by
      rcases hBranch with hLast | ⟨hkn,hhit,hSecond,hAfter⟩
      · have hnorm : σ+p k = 1 := by
          have hz (j : Fin (n+1)) (hj : k < j) : (1 : ℝ) = 0 := by exfalso; omega
          simpa only [σ,s,one_mul] using (sum_at_cell (r := fun _ => (1:ℝ)) (p := p) (k := k) hz).symm.trans
            (by simpa only [one_mul] using hp1)
        have hlast := sum_match_last hLast hp1 hq1
        have hval : |p k-q k| ≤ N*T*(E+B*δ*σ) := hlast.trans hmassBefore
        have hσ' : σ ≤ 1/4 := by
          have he : 4*σ ≤ 4*B*σ := by
            nlinarith only [mul_nonneg (show 0 ≤ B-1 by linarith only [hB]) hσ]
          linarith only [he,hsmall₁,hthresh_le k.val (by omega)]
        have hpk' : 3/4 ≤ p k := by linarith
        constructor
        · nlinarith only [mul_nonneg (show 0 ≤ B-1 by linarith only [hB]) (hp k),
            hthresh_le k.val (by omega), hpk']
        · refine (last_residual (q := q k) (hp k) (hrow_abs k 0 k) (hslope k x y hx hy)).trans ?_
          have h₀ := hown 0 (hfirstDiff k le_rfl)
          calc
            _ ≤ (E+H*(E+σ*δ))+B*(N*T*(E+B*δ*σ)) :=
              add_le_add h₀ (mul_le_mul_of_nonneg_left hval hB0.le)
            _ ≤ (U+H*U)+(H-B)*U := add_le_add (add_le_add_left hEU _) hmassNumerator
            _ ≤ J*(E+σ*δ) := by
              change (U+H*U)+(H-B)*U ≤ J*U
              rw [show (U+H*U)+(H-B)*U = (1+2*H-B)*U by ring]
              exact mul_le_mul_of_nonneg_right (by dsimp [J]; nlinarith only [hB0,hH]) hU
      · have hpNow := hpFit k.val (by omega)
        rw [hFirst k le_rfl, dotProduct,
          sum_at_cell (p := p) (k := k) (fun j hj => hzero k 0 j x hx hj)] at hpNow
        have hUpper : (∑ j ∈ s, row (k,0) x j*p j) ≤ B*σ := by
          change (∑ j ∈ s, row (k,0) x j*p j) ≤ B*(∑ j ∈ s, p j)
          rw [mul_sum]
          exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hvals k 0 j x hx).2 (hp j))
        have hpLower : threshold k.val ≤ 2*B*p k := by
          have hu := mul_le_mul_of_nonneg_right (hvals k 0 k x hx).2 (hp k)
          linarith [(abs_le.mp hpNow).1,hhit,hUpper,hu,hthresh k.val,hsmall₁]
        constructor
        · exact hpLower
        · have h₂ := hfit (k.val+1) (by omega)
          rw [hSecond] at h₂
          have hpair := paired_residual (hp k) hB0.le (hrow_abs k 0 k) (hrow_abs k 1 k)
            (hdet k x y hx hy) (hown 0 (hfirstDiff k le_rfl)) (hown 1 h₂)
          refine hpair.trans ?_
          change 2*B*(E+H*U) ≤ J*U
          calc
            _ ≤ 2*B*(U+H*U) := mul_le_mul_of_nonneg_left (add_le_add_left hEU _) (by positivity)
            _ = (2*B*(1+H))*U := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [J]; linarith only [hH]) hU
    have hAbsorb : J*σ ≤ m*p k/2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 4*B by positivity)
      have hpiv := mul_le_mul_of_nonneg_left hbound.1 hm.le
      nlinarith only [hsmall₂,hpiv]
    have hδraw : m*p k/2*δ ≤ J*E := by
      have he := mul_le_mul_of_nonneg_right hAbsorb hδ
      nlinarith only [he,hbound.2]
    have hδBound : δ ≤ L*η := by
      have hpiv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hthresh k.val).trans hbound.1) hm.le) hδ
      have hraw := mul_le_mul_of_nonneg_left hδraw (show 0 ≤ 4*B by positivity)
      dsimp [L]
      rw [show 8*B*J/(m*c)*η = (8*B*J*η)/(m*c) by ring]
      apply (le_div_iff₀ (mul_pos hm hc)).mpr
      dsimp [E] at hraw
      nlinarith only [hpiv,hraw]
    have hfirstAll (j : Fin (n+1)) (hj : j.val < n) :
        |(∑ l, row (j,0) x l*p l)-(∑ l,row (j,0) y l*q l)| ≤ E := by
      by_cases hle : j ≤ k
      · exact hfirstDiff j hle
      · rcases hBranch with heq | ⟨_,_,_,hAfter⟩
        · exfalso
          have hjk : k < j := lt_of_not_ge hle
          omega
        · have hread := hfit (j.val+1) (by omega)
          rwa [hAfter j (lt_of_not_ge hle) hj] at hread
    let sAll := univ.filter (fun j : Fin (n+1) => j.val < n)
    have hσAll : (∑ j ∈ sAll, p j) ≤ 1 := by
      rw [← hp1]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp j)
    have hMassEach (j : Fin (n+1)) (hj : j.val < n) : |p j-q j| ≤ T*(2+B*L)*η := by
      have hread := husePrefix (l := n) hfirstAll j hj
      change |p j-q j| ≤ T*(E+B*δ*∑ i ∈ sAll,p i) at hread
      calc
        _ ≤ T*(E+B*δ*∑ i ∈ sAll,p i) := hread
        _ ≤ T*(E+B*δ) := by
          apply mul_le_mul_of_nonneg_left _ hT0.le
          have ha := mul_le_mul_of_nonneg_left hσAll (show 0 ≤ B*δ by positivity)
          linarith only [ha]
        _ ≤ T*(E+B*(L*η)) := mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left hδBound hB0.le) _) hT0.le
        _ = _ := by dsimp [E]; ring
    have hMassCap : N*(T*(2+B*L)*η) ≤ C*η := by
      rw [show N*(T*(2+B*L)*η) = (N*T*(2+B*L))*η by ring]
      apply mul_le_mul_of_nonneg_right _ hη
      dsimp [C]
      linarith only [hL,show 0 < 4*(1+2*b)/c by positivity]
    refine ⟨hδBound.trans (mul_le_mul_of_nonneg_right ?_ hη), fun j => ?_⟩
    · dsimp [C]
      exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
    · by_cases hj : j.val < n
      · apply (hMassEach j hj).trans
        exact (le_mul_of_one_le_left (by positivity) hN).trans hMassCap
      · have hlast : j.val = n := by omega
        have hmatch := sum_match_last hlast hp1 hq1
        rw [hlast] at hmatch
        exact hmatch.trans ((sum_prefix_bound (n := n) (k := n) (by positivity) hMassEach).trans hMassCap)

private theorem threshold_scan_bound (row : Fin (n+1) × Fin 2 → ℝ → Fin (n+1) → ℝ)
    {b B m : ℝ} (hb : 0 < b) (hB : 1 ≤ B) (hm : 0 < m)
    (hvals : ∀ i k j x, |x|≤b → 0 ≤ row (i,k) x j ∧ row (i,k) x j ≤ B)
    (hlip : ∀ i k j x y, |x|≤b → |y|≤b → |row (i,k) x j - row (i,k) y j| ≤ B*|x-y|)
    (hdiag : ∀ i x, |x|≤b → m ≤ row (i,0) x i)
    (hslope : ∀ i x y, |x|≤b → |y|≤b → m*|x-y| ≤ |row (i,0) x i-row (i,0) y i|)
    (hdet : ∀ i x y, |x|≤b → |y|≤b → m*|x-y| ≤
      |row (i,0) x i * row (i,1) y i - row (i,1) x i * row (i,0) y i|)
    (hzero : ∀ i k j x, |x|≤b → i < j → row (i,k) x j = 0) :
    ∃ (threshold : ℕ → ℝ) (C : ℝ), 0 < C ∧
      ∀ (h : List ℝ), h.length = n+1 → ∀ (p q : Fin (n+1) → ℝ) (x y η : ℝ),
      (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) → (∑ j,p j)=1 → (∑ j,q j)=1 →
      |x|≤b → |y|≤b → 0 ≤ η →
      (∀ l (hl : l < h.length), |row (noisyRow threshold (h.take l)) x ⬝ᵥ p - h[l]| ≤ η) →
      (∀ l (hl : l < h.length), |row (noisyRow threshold (h.take l)) y ⬝ᵥ q - h[l]| ≤ η) →
      |x-y| ≤ C*η ∧ ∀ j, |p j-q j| ≤ C*η := by
  obtain ⟨threshold, hC, hStable⟩ :=
    threshold_scan_bound_explicit row hb hB hm hvals hlip hdiag hslope hdet hzero
  exact ⟨threshold, stabilityConstant (n+1) b B m, hC, hStable⟩

/-- A single policy and constant control all tables compatible with one noisy history. -/
theorem exists_noisy_scan (rate : Fin (n+1) → ℝ) (b : ℝ)
    (hb : 0 < b) (hr : ∀ j, 0 < rate j)
    (hgap : ∀ i j, i < j → 4*b ≤ activation rate j - activation rate i) :
    ∃ (step : List ℝ → ℝ) (C : ℝ), 0 < C ∧
      (∀ history, ∃ i : Fin (n+1) × Fin 2, step history = pairedCommand rate b i) ∧
      ∀ (h : List ℝ), h.length = n+1 → ∀ (p q : Fin (n+1) → ℝ) (x y η : ℝ),
      (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) → (∑ j,p j)=1 → (∑ j,q j)=1 →
      |x|≤b → |y|≤b → 0 ≤ η →
      (∀ l (hl : l < h.length), |finiteMean rate p x (step (h.take l)) - h[l]| ≤ η) →
      (∀ l (hl : l < h.length), |finiteMean rate q y (step (h.take l)) - h[l]| ≤ η) →
      |x-y| ≤ C*η ∧ ∀ j, |p j-q j| ≤ C*η := by
  have horder : StrictAnti rate := by
    intro i j hij
    by_contra! h
    have hle : activation rate j ≤ activation rate i :=
      div_le_div_of_nonneg_left log_positive.le (hr i) h
    linarith [hgap i j hij]
  obtain ⟨B,hB,m,hm,hvals,hlip,hdiag,hslope,hdet⟩ := uniform_rows hb hr horder hgap
  let row (a : Fin (n+1) × Fin 2) (x : ℝ) := coeff rate (pairedCommand rate b a) x
  obtain ⟨threshold,C,hC,hStable⟩ := threshold_scan_bound row hb hB hm hvals hlip hdiag hslope hdet
    (fun i k j x hx hij => coeff_eq_zero k hb hx hr hgap hij)
  let step (history : List ℝ) := pairedCommand rate b (noisyRow threshold history)
  refine ⟨step,C,hC,fun history => ⟨noisyRow threshold history,rfl⟩,?_⟩
  intro h hlen p q x y η hp hq hp1 hq1 hx hy hη hpFit hqFit
  exact hStable h hlen p q x y η hp hq hp1 hq1 hx hy hη
    (fun l hl => by simpa only [row,read_eq,step] using hpFit l hl)
    (fun l hl => by simpa only [row,read_eq,step] using hqFit l hl)

/-- Rows bounded in the first-prime window give an explicit stability constant and distinct commands. -/
theorem exists_explicit_noisy_scan (rate : Fin (n+1) → ℝ) (b : ℝ)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hrange : ∀ j, (1/2 : ℝ) ≤ rate j ∧ rate j ≤ 1)
    (hgap : ∀ i j, i < j → 4*b ≤ activation rate j - activation rate i)
    (hwindow : ∀ (a : Fin (n+1) × Fin 2) x, |x| ≤ b →
      pairedCommand rate b a + x ≤ Real.log 3) :
    let C := stabilityConstant (n+1) b 2 (b/64)
    ∃ (step : List ℝ → ℝ), 0 < C ∧
      (∀ history, ∃ i : Fin (n+1) × Fin 2, step history = pairedCommand rate b i) ∧
      (∀ (h : List ℝ), h.length = n+1 →
        Function.Injective (fun j : Fin (n+1) => step (h.take j.val))) ∧
      ∀ (h : List ℝ), h.length = n+1 → ∀ (p q : Fin (n+1) → ℝ) (x y η : ℝ),
      (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) → (∑ j,p j)=1 → (∑ j,q j)=1 →
      |x|≤b → |y|≤b → 0 ≤ η →
      (∀ l (hl : l < h.length), |finiteMean rate p x (step (h.take l)) - h[l]| ≤ η) →
      (∀ l (hl : l < h.length), |finiteMean rate q y (step (h.take l)) - h[l]| ≤ η) →
      |x-y| ≤ C*η ∧ ∀ j, |p j-q j| ≤ C*η := by
  have hr (j) : 0 < rate j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hrange j).1
  have horder : StrictAnti rate := by
    intro i j hij
    by_contra! h
    have hle : activation rate j ≤ activation rate i :=
      div_le_div_of_nonneg_left log_positive.le (hr i) h
    linarith [hgap i j hij]
  obtain ⟨hinjective, hvals, hlip, hdiag, hslope, hdet⟩ :=
    explicit_rows hb hb1 hrange horder hgap (fun i k x hx => hwindow (i,k) x hx)
  let row (a : Fin (n+1) × Fin 2) (x : ℝ) := coeff rate (pairedCommand rate b a) x
  obtain ⟨threshold, hC, hStable⟩ :=
    threshold_scan_bound_explicit row hb (by norm_num) (by positivity : 0 < b/64)
      hvals hlip hdiag hslope hdet (fun i k j x hx hij => coeff_eq_zero k hb hx hr hgap hij)
  let step (history : List ℝ) := pairedCommand rate b (noisyRow threshold history)
  refine ⟨step, hC, fun history => ⟨noisyRow threshold history, rfl⟩,
    fun h hlen => hinjective.comp (noisyRow_injective hlen), ?_⟩
  intro h hlen p q x y η hp hq hp1 hq1 hx hy hη hpFit hqFit
  exact hStable h hlen p q x y η hp hq hp1 hq1 hx hy hη
    (fun l hl => by simpa only [row,read_eq,step] using hpFit l hl)
    (fun l hl => by simpa only [row,read_eq,step] using hqFit l hl)

end D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveStability
