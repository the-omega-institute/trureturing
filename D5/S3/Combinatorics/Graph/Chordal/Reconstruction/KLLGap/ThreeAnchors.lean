/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/ThreeAnchors
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two separated anchors capture small quartic row energies in dimension three. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
import Mathlib.LinearAlgebra.CrossProduct
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameContacts

namespace KLLChordalGap

open Finset
open scoped BigOperators

private theorem weighted_exists_le {I : Type*} {S : Finset I} (w f : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {B : ℝ} (hpos : 0 < ∑ i ∈ S, w i)
    (hmean : (∑ i ∈ S, w i * f i) ≤ B * ∑ i ∈ S, w i) :
    ∃ i ∈ S, f i ≤ B := by
  by_contra! h
  have hex : ∃ i ∈ S, 0 < w i := by
    by_contra! hneg
    exact (not_lt_of_ge (sum_nonpos hneg)) hpos
  obtain ⟨i, hi, hwi⟩ := hex
  have hlt : (∑ i ∈ S, w i * B) < ∑ i ∈ S, w i * f i :=
    sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (h j hj).le (hw j hj))
      ⟨i, hi, mul_lt_mul_of_pos_left (h i hi) hwi⟩
  rw [← sum_mul, mul_comm] at hlt
  exact hlt.not_ge hmean

/-- Small mean quartic energy gives two anchors of small row energy. The
directional second moment keeps the second anchor away from the parallel cap. -/
theorem exists_dim_three_anchor_pair {I : Type*} [Fintype I]
    (u : I → Fin 3 → ℝ) (τ : I → ℝ) (hτ : ∀ i, 0 ≤ τ i) (hτ₁ : ∑ i, τ i = 1)
    (hu : ∀ i, dot (u i) (u i) = 1)
    (hsecond : ∀ i, ∑ j, τ j * (dot (u i) (u j))^2 ≤ 1 / 2)
    {e : ℝ}
    (henergy : (∑ i, ∑ j, τ i * τ j * kllQ 3 |dot (u i) (u j)|) ≤ e) :
    ∃ i j, |dot (u i) (u j)| ≤ 3 / 4 ∧
      (∑ k, τ k * kllQ 3 |dot (u i) (u k)|) ≤ e ∧
      (∑ k, τ k * kllQ 3 |dot (u j) (u k)|) +
        kllQ 3 |dot (u i) (u j)| ≤ 18 * e := by
  classical
  let Q (i j : I) := kllQ 3 |dot (u i) (u j)|
  let R (i : I) := ∑ j, τ j * Q i j
  have hQ (i j : I) : 0 ≤ Q i j :=
    kllQ_nonneg 3 (abs_nonneg _) (dot_abs_le_one _ _ (hu i) (hu j))
  have hR (i : I) : 0 ≤ R i := sum_nonneg fun j _ => mul_nonneg (hτ j) (hQ i j)
  have hRmean : (∑ i, τ i * R i) ≤ e := by
    unfold R Q
    simp only [mul_sum, ← mul_assoc]
    exact henergy
  have he : 0 ≤ e := (sum_nonneg fun i _ => mul_nonneg (hτ i) (hR i)).trans hRmean
  obtain ⟨i, _, hi⟩ := weighted_exists_le (S := univ) τ R (fun i _ => hτ i)
    (B := e) (by simp [hτ₁]) (by simpa [hτ₁] using hRmean)
  let S := univ.filter fun j => |dot (u i) (u j)| ≤ 3 / 4
  let T := univ.filter fun j => ¬ |dot (u i) (u j)| ≤ 3 / 4
  have hST : (∑ j ∈ S, τ j) + (∑ j ∈ T, τ j) = 1 := by
    unfold S T
    rw [sum_filter_add_sum_filter_not, hτ₁]
  have hT : (9 / 16 : ℝ) * (∑ j ∈ T, τ j) ≤ 1 / 2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ T, τ j * (dot (u i) (u j)) ^ 2 := by
        apply sum_le_sum
        intro j hj
        rw [mul_comm (9 / 16 : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (hτ j)
        have hj' : (3 / 4 : ℝ) < |dot (u i) (u j)| := lt_of_not_ge (mem_filter.mp hj).2
        nlinarith only [sq_abs (dot (u i) (u j)),
          mul_nonneg (sub_nonneg.mpr hj'.le)
            (show 0 ≤ |dot (u i) (u j)| + 3 / 4 by positivity)]
      _ ≤ ∑ j, τ j * (dot (u i) (u j)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
          mul_nonneg (hτ j) (sq_nonneg _)
      _ ≤ _ := hsecond i
  have hS : (1 / 9 : ℝ) ≤ ∑ j ∈ S, τ j := by linarith only [hT, hST]
  have hcost : (∑ j ∈ S, τ j * (R j + Q i j)) ≤ 18 * e * ∑ j ∈ S, τ j := by
    calc
      _ ≤ ∑ j, τ j * (R j + Q i j) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
          mul_nonneg (hτ j) (add_nonneg (hR j) (hQ i j))
      _ = (∑ j, τ j * R j) + R i := by simp only [R, mul_add, sum_add_distrib]
      _ ≤ 2 * e := by linarith only [hRmean, hi]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) he)
        nlinarith only [h]
  obtain ⟨j, hj, hjE⟩ := weighted_exists_le τ (fun j => R j + Q i j)
    (fun j _ => hτ j) (lt_of_lt_of_le (by norm_num) hS) hcost
  exact ⟨i, j, (mem_filter.mp hj).2, hi, hjE⟩

private abbrev Vec3 := Fin 3 → ℝ
theorem coords_le_one (u : Vec3) (hu : dot u u = 1) (a : Fin 3) : |u a| ≤ 1 := by
  have h := single_le_sum (f := fun b => (u b)^2) (fun b _ => sq_nonneg (u b)) (mem_univ a)
  have hsum : (∑ b, (u b)^2) = 1 := by simpa [dot, pow_two] using hu
  rw [hsum] at h
  by_contra! hc
  nlinarith only [h, sq_abs (u a),
    mul_pos (sub_pos.mpr hc) (show 0 < |u a| + 1 by positivity)]

section ExactThree

open scoped Matrix

theorem dot_comm3 (u v : Vec3) : dot u v = dot v u := by simp [dot, mul_comm]

theorem dot_mul3 (r : ℝ) (u v : Vec3) : dot u (r • v) = r * dot u v := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring

theorem dot_add3 (u v w : Vec3) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem dot_neg3 (u v : Vec3) : dot u (-v) = -dot u v := by
  simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib]

theorem dot_sub3 (u v w : Vec3) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem cross_nonzero_of_unit {u v : Vec3}
    (hu : dot u u = 1) (hv : dot v v = 1) :
    dot (u ⨯₃ v) (u ⨯₃ v) = 1 - (dot u v)^2 := by
  have hcross := cross_dot_cross u v u v
  change dot _ _ = dot u u * dot v v - dot u v * dot v u at hcross
  rw [hu, hv, dot_comm3 v u] at hcross
  simpa only [one_mul, pow_two] using hcross

theorem cross_frame_expansion (u v x : Vec3) :
    (dot (u ⨯₃ v) (u ⨯₃ v)) • x =
      (dot v v * dot u x - dot u v * dot v x) • u +
      (dot u u * dot v x - dot u v * dot u x) • v +
      dot (u ⨯₃ v) x • (u ⨯₃ v) := by
  funext i
  fin_cases i <;> simp [dot, Fin.sum_univ_three, cross_apply, Pi.smul_apply] <;> ring

theorem kllS_three_sq : kllS 3 ^ 2 = 1 / 5 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold kllS
  norm_num only [Nat.cast_ofNat, show (3 + 2 : ℝ) = 5 by norm_num]
  rw [inv_pow, hs]
  norm_num

theorem kllS_three_lt_one : kllS 3 < 1 := by
  have h := kllS_three_sq
  by_contra! hs
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ kllS 3 + 1 by linarith)]

/-- Unit directions with both anchor projections on the equiangular band
have only two possible normal coordinates for each choice of signs. -/
theorem dim_three_exact_normal_coordinate (u v x : Vec3)
    (hu : dot u u = 1) (hv : dot v v = 1) (hx : dot x x = 1)
    (hc : dot u v = kllS 3) :
    dot (u ⨯₃ v) x ^ 2 =
      1 - (kllS 3)^2 - (dot u x)^2 - (dot v x)^2 +
        2 * kllS 3 * dot u x * dot v x := by
  have hs := kllS_three_lt_one
  have hsn := kllS_pos 3
  have hcross := cross_nonzero_of_unit hu hv
  have he := congrArg (dot x) (cross_frame_expansion u v x)
  simp only [dot_add3, dot_mul3, hu, hv, hx, mul_one] at he
  rw [hcross, hc, dot_comm3 x u, dot_comm3 x v, dot_comm3 x (u ⨯₃ v)] at he
  nlinarith only [he]

/-- For two positively oriented equiangular anchors, the three projections
onto those anchors and their cross product determine a vector. -/
theorem dim_three_eq_of_anchor_coordinates (u v x y : Vec3)
    (hu : dot u u = 1) (hv : dot v v = 1) (hc : dot u v = kllS 3)
    (hux : dot u x = dot u y) (hvx : dot v x = dot v y)
    (hcx : dot (u ⨯₃ v) x = dot (u ⨯₃ v) y) : x = y := by
  have he := cross_frame_expansion u v x
  rw [hux, hvx, hcx, ← cross_frame_expansion] at he
  have hcross := cross_nonzero_of_unit hu hv
  have hne : dot (u ⨯₃ v) (u ⨯₃ v) ≠ 0 := by rw [hcross, hc, kllS_three_sq]; norm_num
  funext a
  have hh := congrFun he a
  change (dot (u ⨯₃ v) (u ⨯₃ v)) * x a = (dot (u ⨯₃ v) (u ⨯₃ v)) * y a at hh
  exact mul_left_cancel₀ hne hh

noncomputable def icoUnit (i : Fin 6) : Vec3 :=
  (Real.sqrt (Real.goldenRatio + 2))⁻¹ • icosahedralColumn i

theorem ico_scale_identity : Real.goldenRatio / (Real.goldenRatio + 2) = kllS 3 := by
  have hh := Real.goldenRatio_sq
  have hg := Real.goldenRatio_pos
  have hL : 0 < Real.goldenRatio + 2 := by positivity
  have hp : 0 < Real.goldenRatio / (Real.goldenRatio + 2) := div_pos hg hL
  have hsq : (Real.goldenRatio / (Real.goldenRatio + 2))^2 = (1 : ℝ) / 5 := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hL.ne') (by norm_num : (5 : ℝ) ≠ 0)]
    nlinarith only [hh]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans kllS_three_sq.symm)).resolve_right
    (fun h => by rw [h] at hp; exact (neg_pos.mp hp).not_gt (kllS_pos 3))

private theorem icoUnit_dot (i j : Fin 6) :
    dot (icoUnit i) (icoUnit j) =
      dot (icosahedralColumn i) (icosahedralColumn j) / (Real.goldenRatio + 2) := by
  have hL : 0 < Real.goldenRatio + 2 := by positivity
  have hs : 0 < Real.sqrt (Real.goldenRatio + 2) := Real.sqrt_pos.2 hL
  have hsq := Real.sq_sqrt hL.le
  unfold icoUnit
  rw [dot_mul3, dot_comm3 (_ • icosahedralColumn i), dot_mul3,
    dot_comm3 (icosahedralColumn j), ← mul_assoc, ← pow_two, inv_pow, hsq, div_eq_inv_mul]

theorem icoUnit_unit (i : Fin 6) : dot (icoUnit i) (icoUnit i) = 1 := by
  rw [icoUnit_dot, icosahedralColumn_self, div_self (by positivity)]

private theorem icoUnit_anchor : dot (icoUnit 0) (-icoUnit 1) = kllS 3 := by
  rw [dot_neg3, icoUnit_dot]
  have he : dot (icosahedralColumn 0) (icosahedralColumn 1) = -Real.goldenRatio := by
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three, ← pow_two, Real.goldenRatio_sq]
  rw [he, neg_div, neg_neg, ico_scale_identity]

noncomputable def moveAnchors (u v : Vec3) (x : Vec3) : Vec3 :=
  ((dot x U - s * dot x V) / C) • u +
    ((dot x V - s * dot x U) / C) • v +
      (dot (U ⨯₃ V) x / C) • (u ⨯₃ v)
where
  U := icoUnit 0
  V := -icoUnit 1
  s := kllS 3
  C := 1 - s^2

theorem moveAnchors_self (u v : Vec3) (hu : dot u u = 1) (hv : dot v v = 1)
    (hc : dot u v = kllS 3) (x : Vec3) :
    dot u (moveAnchors u v x) = dot (icoUnit 0) x ∧
      dot v (moveAnchors u v x) = dot (-icoUnit 1) x ∧
      dot (u ⨯₃ v) (moveAnchors u v x) = dot (icoUnit 0 ⨯₃ (-icoUnit 1)) x := by
  have H : dot (u ⨯₃ v) (u ⨯₃ v) = 1 - (kllS 3)^2 :=
    (cross_nonzero_of_unit hu hv).trans (by rw [hc])
  have hu0 : dot u (u ⨯₃ v) = 0 := dot_self_cross u v
  have hv0 : dot v (u ⨯₃ v) = 0 := dot_cross_self u v
  have hcu := dot_comm3 (u ⨯₃ v) u
  have hcv := dot_comm3 (u ⨯₃ v) v
  rw [hu0] at hcu
  rw [hv0] at hcv
  have hC : (1 : ℝ) - (kllS 3)^2 ≠ 0 := by rw [kllS_three_sq]; norm_num
  unfold moveAnchors
  simp only [moveAnchors.C, moveAnchors.U, moveAnchors.V, moveAnchors.s,
    dot_add3, dot_mul3, hu, hv, hc, dot_comm3 v u, hu0, hv0, hcu, hcv, H, mul_zero,
    mul_one, add_zero, zero_add]
  constructor
  · rw [dot_comm3 x (icoUnit 0)]
    field_simp
    ring
  constructor
  · rw [dot_comm3 x (-icoUnit 1)]
    field_simp
    ring
  · field_simp


theorem moveAnchors_dot (u v : Vec3) (hu : dot u u = 1) (hv : dot v v = 1)
    (hc : dot u v = kllS 3) (x y : Vec3) :
    dot (moveAnchors u v x) (moveAnchors u v y) = dot x y := by
  have hmove := moveAnchors_self u v hu hv hc x
  have hmove' := moveAnchors_self u v hu hv hc y
  have hV : dot (-icoUnit 1) (-icoUnit 1) = 1 := by
    rw [dot_neg3, dot_comm3 (-icoUnit 1), dot_neg3, neg_neg, icoUnit_unit]
  have hC : dot (icoUnit 0 ⨯₃ (-icoUnit 1)) (icoUnit 0 ⨯₃ (-icoUnit 1)) =
      1 - (kllS 3)^2 := by
    rw [cross_nonzero_of_unit (icoUnit_unit 0) hV, icoUnit_anchor]
  have hC0 : (1 : ℝ) - (kllS 3)^2 ≠ 0 := by rw [kllS_three_sq]; norm_num
  have hsource := congrArg (dot x) (cross_frame_expansion (icoUnit 0) (-icoUnit 1) y)
  simp only [dot_add3, dot_mul3, hC, hV, icoUnit_unit, icoUnit_anchor, one_mul] at hsource
  have ht : dot (moveAnchors u v x) (moveAnchors u v y) =
      ((dot y (icoUnit 0) - kllS 3 * dot y (-icoUnit 1)) / (1 - (kllS 3)^2)) *
        dot x (icoUnit 0) +
      ((dot y (-icoUnit 1) - kllS 3 * dot y (icoUnit 0)) / (1 - (kllS 3)^2)) *
        dot x (-icoUnit 1) +
      (dot (icoUnit 0 ⨯₃ (-icoUnit 1)) y / (1 - (kllS 3)^2)) *
        dot x (icoUnit 0 ⨯₃ (-icoUnit 1)) := by
    conv_lhs =>
      arg 2
      unfold moveAnchors
    simp only [moveAnchors.C, moveAnchors.U, moveAnchors.V, moveAnchors.s, dot_add3, dot_mul3]
    rw [dot_comm3 (moveAnchors u v x) u, dot_comm3 (moveAnchors u v x) v,
      dot_comm3 (moveAnchors u v x) (u ⨯₃ v), hmove.1, hmove.2.1, hmove.2.2,
      dot_comm3 (icoUnit 0) x, dot_comm3 (-icoUnit 1) x,
      dot_comm3 (icoUnit 0 ⨯₃ (-icoUnit 1)) x]
  rw [ht]
  field_simp
  rw [dot_comm3 y (icoUnit 0), dot_comm3 y (-icoUnit 1)]
  linear_combination -hsource

theorem moveAnchors_neg (u v x : Vec3) : moveAnchors u v (-x) = -moveAnchors u v x := by
  have neg (a : Vec3) : dot (-x) a = -dot x a := by rw [dot_comm3, dot_neg3, dot_comm3 a x]
  unfold moveAnchors
  simp only [neg, dot_neg3]
  apply funext
  intro i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  ring

theorem moveAnchors_first (u v : Vec3) (hu : dot u u = 1) (hv : dot v v = 1)
    (hc : dot u v = kllS 3) : moveAnchors u v (icoUnit 0) = u := by
  obtain ⟨h₁, h₂, h₃⟩ := moveAnchors_self u v hu hv hc (icoUnit 0)
  apply dim_three_eq_of_anchor_coordinates u v _ _ hu hv hc
  · rw [h₁, icoUnit_unit, hu]
  · rw [h₂, dot_comm3 (-icoUnit 1), icoUnit_anchor, dot_comm3 v u, hc]
  · rw [h₃, dot_comm3 _ (icoUnit 0), dot_comm3 _ u]
    exact (dot_self_cross _ _).trans (dot_self_cross _ _).symm

theorem moveAnchors_second (u v : Vec3) (hu : dot u u = 1) (hv : dot v v = 1)
    (hc : dot u v = kllS 3) : moveAnchors u v (-icoUnit 1) = v := by
  obtain ⟨h₁, h₂, h₃⟩ := moveAnchors_self u v hu hv hc (-icoUnit 1)
  apply dim_three_eq_of_anchor_coordinates u v _ _ hu hv hc
  · rw [h₁, icoUnit_anchor, hc]
  · rw [h₂, dot_neg3, dot_comm3 (-icoUnit 1), dot_neg3, neg_neg, icoUnit_unit, hv]
  · rw [h₃, dot_comm3 _ (-icoUnit 1), dot_comm3 _ v]
    exact (dot_cross_self _ _).trans (dot_cross_self _ _).symm

private theorem icoUnit_second_unit : dot (-icoUnit 1) (-icoUnit 1) = 1 := by
  rw [dot_neg3, dot_comm3 (-icoUnit 1), dot_neg3, neg_neg, icoUnit_unit]

theorem icoUnit_four (negSecond negNormal : Bool) :
    ∃ i : Fin 6, ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      dot (icoUnit 0) (sign • icoUnit i) = kllS 3 ∧
      dot (-icoUnit 1) (sign • icoUnit i) = (if negSecond then -kllS 3 else kllS 3) ∧
      (if negNormal then dot (icoUnit 0 ⨯₃ (-icoUnit 1)) (sign • icoUnit i) < 0
        else 0 ≤ dot (icoUnit 0 ⨯₃ (-icoUnit 1)) (sign • icoUnit i)) := by
  have hphi : 0 < Real.goldenRatio := Real.goldenRatio_pos
  let b := (Real.sqrt (Real.goldenRatio + 2))⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have p2 : dot (icosahedralColumn 0) (icosahedralColumn 2) = Real.goldenRatio := by
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three]
  have p3 : dot (icosahedralColumn 0) (icosahedralColumn 3) = -Real.goldenRatio := by
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three]
  have p4 : dot (icosahedralColumn 0) (icosahedralColumn 4) = Real.goldenRatio := by
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three]
  have p5 : dot (icosahedralColumn 0) (icosahedralColumn 5) = -Real.goldenRatio := by
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three]
  have q2 : dot (icosahedralColumn 1) (icosahedralColumn 2) = -Real.goldenRatio := by
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three]
  have q3 : dot (icosahedralColumn 1) (icosahedralColumn 3) = Real.goldenRatio := by
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three]
  have q4 : dot (icosahedralColumn 1) (icosahedralColumn 4) = Real.goldenRatio := by
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three]
  have q5 : dot (icosahedralColumn 1) (icosahedralColumn 5) = -Real.goldenRatio := by
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three]
  have hx (z : Vec3) : dot (icoUnit 0 ⨯₃ (-icoUnit 1)) z = 2 * b^2 * Real.goldenRatio * z 0 := by
    change dot ((b • icosahedralColumn 0) ⨯₃ (-(b • icosahedralColumn 1))) z = _
    simp only [icosahedralColumn, dot, cross_apply, Fin.sum_univ_three, Pi.smul_apply,
      smul_eq_mul, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    ring
  have hz (i : Fin 6) : icoUnit i 0 = b * icosahedralColumn i 0 := rfl
  have hr2 : 0 ≤ 2 * b ^ 2 * Real.goldenRatio * (b * Real.goldenRatio) := by positivity
  have hr4 : 0 ≤ 2 * b ^ 2 * Real.goldenRatio * (b * 1) := by positivity
  have hr3 : 2 * b ^ 2 * Real.goldenRatio * (-1 * (b * Real.goldenRatio)) < 0 := by
    apply mul_neg_of_pos_of_neg (by positivity)
    rw [neg_one_mul]
    exact neg_lt_zero.mpr (mul_pos hb hphi)
  have hr5 : 2 * b ^ 2 * Real.goldenRatio * (-1 * (b * 1)) < 0 := by
    apply mul_neg_of_pos_of_neg (by positivity)
    rw [neg_one_mul]
    exact neg_lt_zero.mpr (mul_pos hb zero_lt_one)
  cases negSecond <;> cases negNormal
  · refine ⟨2, 1, Or.inl rfl, ?_, ?_, ?_⟩
    · rw [one_smul, icoUnit_dot, p2]
      exact ico_scale_identity
    · rw [one_smul, dot_comm3, dot_neg3, dot_comm3 (icoUnit 2), icoUnit_dot, q2, neg_div,
        neg_neg]
      exact ico_scale_identity
    · simp only [Bool.false_eq_true, ite_false, one_smul, hx, hz]
      simpa [icosahedralColumn] using hr2
  · refine ⟨3, -1, Or.inr rfl, ?_, ?_, ?_⟩
    · rw [neg_one_smul, dot_neg3, icoUnit_dot, p3, neg_div, neg_neg]
      exact ico_scale_identity
    · rw [neg_one_smul, dot_neg3, dot_comm3, dot_neg3, dot_comm3 (icoUnit 3),
        icoUnit_dot, q3, neg_neg]
      exact ico_scale_identity
    · simp only [ite_true, hx, Pi.smul_apply, smul_eq_mul, hz]
      simpa [icosahedralColumn] using hr3
  · refine ⟨4, 1, Or.inl rfl, ?_, ?_, ?_⟩
    · rw [one_smul, icoUnit_dot, p4]
      exact ico_scale_identity
    · rw [one_smul, dot_comm3, dot_neg3, dot_comm3 (icoUnit 4), icoUnit_dot, q4,
        ico_scale_identity]
      rfl
    · simp only [Bool.false_eq_true, ite_false, one_smul, hx, hz]
      simpa [icosahedralColumn] using hr4
  · refine ⟨5, -1, Or.inr rfl, ?_, ?_, ?_⟩
    · rw [neg_one_smul, dot_neg3, icoUnit_dot, p5, neg_div, neg_neg]
      exact ico_scale_identity
    · rw [neg_one_smul, dot_neg3, dot_comm3, dot_neg3, dot_comm3 (icoUnit 5),
        icoUnit_dot, q5, neg_neg, neg_div, ico_scale_identity]
      rfl
    · simp only [ite_true, hx, Pi.smul_apply, smul_eq_mul, hz]
      simpa [icosahedralColumn] using hr5


theorem icoUnit_pair (i j : Fin 6) (h : i ≠ j) :
    |dot (icoUnit i) (icoUnit j)| = kllS 3 := by
  rcases icosahedralColumn_pair i j h with hp | hn
  · rw [icoUnit_dot, hp, abs_of_pos (by positivity), ico_scale_identity]
  · rw [icoUnit_dot, hn, neg_div, abs_neg, abs_of_pos (by positivity), ico_scale_identity]

theorem moveAnchors_frame (u v : Vec3) (hu : dot u u = 1) (hv : dot v v = 1)
    (hc : dot u v = kllS 3) (z : Vec3) :
    (∑ j, dot z (moveAnchors u v (icoUnit j)) • moveAnchors u v (icoUnit j)) = (2 : ℝ) • z := by
  let L := Real.goldenRatio + 2
  let b := (Real.sqrt L)⁻¹
  have hb2 : b^2 * L = 1 := by
    have hp : 0 < L := by dsimp [L]; positivity
    dsimp only [b]
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hrep : ∀ x : Vec3, ∃ y, x = moveAnchors u v y := by
    intro x
    have hC : (1 : ℝ) - (kllS 3)^2 ≠ 0 := by rw [kllS_three_sq]; norm_num
    let y := (((dot x u - kllS 3 * dot x v) / (1 - (kllS 3)^2)) • icoUnit 0) +
      (((dot x v - kllS 3 * dot x u) / (1 - (kllS 3)^2)) • (-icoUnit 1)) +
      ((dot (u ⨯₃ v) x / (1 - (kllS 3)^2)) • (icoUnit 0 ⨯₃ (-icoUnit 1)))
    refine ⟨y, ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := moveAnchors_self u v hu hv hc y
    have hc₁ : dot (icoUnit 0) (icoUnit 0 ⨯₃ (-icoUnit 1)) = 0 := dot_self_cross _ _
    have hc₂ : dot (-icoUnit 1) (icoUnit 0 ⨯₃ (-icoUnit 1)) = 0 := dot_cross_self _ _
    have hc₃ : dot (icoUnit 0 ⨯₃ (-icoUnit 1)) (icoUnit 0 ⨯₃ (-icoUnit 1)) =
        1 - (kllS 3)^2 := by
      rw [cross_nonzero_of_unit (icoUnit_unit 0) icoUnit_second_unit, icoUnit_anchor]
    apply dim_three_eq_of_anchor_coordinates u v _ _ hu hv hc
    · rw [h₁]
      simp only [y, dot_add3, dot_mul3, icoUnit_unit, icoUnit_anchor, hc₁,
        mul_one, mul_zero, add_zero, dot_comm3 x u, dot_comm3 x v]
      field_simp
      ring
    · rw [h₂]
      simp only [y, dot_add3, dot_mul3, dot_comm3 (-icoUnit 1) (icoUnit 0),
        icoUnit_anchor, icoUnit_second_unit, hc₂, mul_one, mul_zero, add_zero,
        dot_comm3 x u, dot_comm3 x v]
      field_simp
      ring
    · rw [h₃]
      simp only [y, dot_add3, dot_mul3,
        dot_comm3 (icoUnit 0 ⨯₃ (-icoUnit 1)) (icoUnit 0),
        dot_comm3 (icoUnit 0 ⨯₃ (-icoUnit 1)) (-icoUnit 1), hc₁, hc₂, hc₃,
        mul_zero, zero_add]
      field_simp
  obtain ⟨x, rfl⟩ := hrep z
  have hlin (a : ℝ) (x : Vec3) : moveAnchors u v (a • x) = a • moveAnchors u v x := by
    have hmul (y : Vec3) : dot (a • x) y = a * dot x y := by rw [dot_comm3, dot_mul3, dot_comm3 y x]
    unfold moveAnchors
    simp only [hmul, dot_mul3]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  have hadd (x y : Vec3) : moveAnchors u v (x + y) = moveAnchors u v x + moveAnchors u v y := by
    have hadd' (z : Vec3) : dot (x + y) z = dot x z + dot y z := by
      rw [dot_comm3, dot_add3, dot_comm3 z x, dot_comm3 z y]
    unfold moveAnchors
    simp only [hadd', dot_add3]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  let f : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := moveAnchors u v, map_add' := hadd, map_smul' := hlin }
  change (∑ j, dot (f x) (f (icoUnit j)) • f (icoUnit j)) = (2 : ℝ) • f x
  have hd (j : Fin 6) : dot (f x) (f (icoUnit j)) = dot x (icoUnit j) :=
    moveAnchors_dot u v hu hv hc _ _
  simp only [hd]
  have he : (∑ j, dot x (icoUnit j) • f (icoUnit j)) = f (∑ j, dot x (icoUnit j) • icoUnit j) := by
    rw [map_sum]
    exact sum_congr rfl fun j _ => (f.map_smul (dot x (icoUnit j)) (icoUnit j)).symm
  rw [he]
  have href : (∑ j, dot x (icoUnit j) • icoUnit j) = (2 : ℝ) • x := by
    simp only [icoUnit, dot_mul3, smul_smul]
    have hmul (j : Fin 6) : (b * dot x (icosahedralColumn j)) * b =
        b^2 * dot x (icosahedralColumn j) := by ring
    change (∑ j, ((b * dot x (icosahedralColumn j)) * b) • icosahedralColumn j) = _
    simp_rw [hmul, mul_smul, ← smul_sum, icosahedralColumn_frame, smul_smul]
    have hh : b^2 * (2 * L) = 2 := by linear_combination 2 * hb2
    simpa [L] using congrArg (fun r : ℝ => r • x) hh
  exact (congrArg f href).trans (f.map_smul (2 : ℝ) x)

end ExactThree
end KLLChordalGap
