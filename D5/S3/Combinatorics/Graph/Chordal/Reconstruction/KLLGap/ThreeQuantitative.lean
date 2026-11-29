/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/ThreeQuantitative
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit conversion from quartic energy to distance from icosahedral directions. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeAnchors

/-! # Quantitative icosahedral clustering -/

namespace KLLChordalGap

open Finset
open scoped BigOperators Matrix

private abbrev Vec := Fin 3 → ℝ

private theorem small_root_error {t b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : 0 < b) (hQ : kllQ 3 t ≤ b^3/8) :
    1-t ≤ b ∨ |t-kllS 3| ≤ b := by
  by_contra! h
  let s := kllS 3
  have hs : 0 < s := kllS_pos _
  have hs' : s < 1 := kllS_three_lt_one
  have hC : (1/8 : ℝ) ≤ kllC 3 := by
    unfold kllC
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    have h2 : 2 * s ≤ 2 := by linarith
    have h3 : (1+s)^2 ≤ 4 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ 3+s by linarith)]
    change 2 * s * (1 + s)^2 ≤ _
    exact (mul_le_mul h2 h3 (by positivity) (by norm_num)).trans (by norm_num)
  have ht'' : 1 ≤ t+1+2*s := by linarith
  have hsq : b^2 < (t-s)^2 := by
    have hp := (sq_lt_sq₀ hb.le (abs_nonneg _)).mpr h.2
    simpa only [sq_abs] using hp
  have h₁ : b^3/8 < (1-t)*(t-s)^2*(t+1+2*s)*kllC 3 := by
    have hh : b * b^2 < (1-t)*(t-s)^2 := by
      exact (mul_lt_mul_of_pos_right h.1 (by positivity : 0 < b^2)).trans_le
        (mul_le_mul_of_nonneg_left hsq.le (sub_nonneg.mpr ht'))
    calc
      _ = b*b^2*(1/8) := by ring
      _ < (1-t)*(t-s)^2*(1/8) := mul_lt_mul_of_pos_right hh (by norm_num)
      _ ≤ (1-t)*(t-s)^2*(t+1+2*s)*kllC 3 := by
        have hnon : 0 ≤ (1-t)*(t-s)^2 := mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg _)
        calc
          _ ≤ ((1-t)*(t-s)^2)*(t+1+2*s)*(1/8) := by
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hnon ht'') (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_left hC (mul_nonneg hnon (by linarith))
  unfold kllQ at hQ
  have he : kllC 3 * (1-t)*(t-kllS 3)^2*(t+1+2*kllS 3) =
      (1-t)*(t-s)^2*(t+1+2*s)*kllC 3 := by dsimp [s]; ring
  rw [he] at hQ
  exact (not_lt_of_ge hQ) h₁

private theorem abs_sub_bound (a b : ℝ) : |a-b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem dot_smul_l (r : ℝ) (x y : Vec) : dot (r • x) y = r * dot x y := by
  rw [dot_comm3, dot_mul3, dot_comm3 y]

private theorem absolute_square_variation {a b e : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h : |a-b| ≤ e) : |a^2-b^2| ≤ 2*e := by
  rw [show a^2-b^2 = (a-b)*(a+b) by ring, abs_mul]
  have hab := (abs_add_le a b).trans (show |a|+|b| ≤ 2 by linarith)
  have he := (abs_nonneg _).trans h
  calc
    _ ≤ e * 2 := mul_le_mul h hab (abs_nonneg _) he
    _ = _ := by ring

private theorem dot_variation (v w x : Vec) (hx : dot x x = 1) {e : ℝ} (he : 0 ≤ e)
    (hd : dist v w ≤ e) : |dot v x-dot w x| ≤ 3*e := by
  have h (i : Fin 3) : |v i-w i| ≤ e := by
    simpa only [Real.dist_eq] using (dist_le_pi_dist _ _ i).trans hd
  have heq : dot v x-dot w x = ∑ i, (v i-w i)*x i := by
    simp [dot,sub_mul,sum_sub_distrib]
  rw [heq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i : Fin 3, e := sum_le_sum fun i _ => by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (h i) (coords_le_one x hx i) (abs_nonneg _) he
    _ = _ := by simp [nsmul_eq_mul]

private theorem exact_second_anchor (u v : Vec) (hu : dot u u = 1) (hv : dot v v = 1)
    (hpos : 0 ≤ dot u v) (hcap : dot u v ≤ 3/4) {b : ℝ} (hb : 0 ≤ b)
    (hclose : |dot u v-kllS 3| ≤ b) :
    ∃ w : Vec, dot w w = 1 ∧ dot u w = kllS 3 ∧ dist v w ≤ 17*b := by
  let s := kllS 3
  let a := dot u v
  have hs : 0 < s := kllS_pos _
  have hs' : s < 1 := kllS_three_lt_one
  have ha : |a| ≤ 1 := dot_abs_le_one _ _ hu hv
  have hsabs : |s| ≤ 1 := by rw [abs_of_pos hs]; exact hs'.le
  have ha₂ : a^2 ≤ 9/16 := by
    change 0 ≤ a at hpos
    change a ≤ 3/4 at hcap
    nlinarith only [mul_nonneg (show 0 ≤ 3/4-a by linarith) (show 0 ≤ 3/4+a by linarith)]
  have hden : 0 < 1-a^2 := by linarith
  have hs₀ : 0 ≤ 1-s^2 := by dsimp [s]; rw [kllS_three_sq]; norm_num
  let L := Real.sqrt ((1-s^2)/(1-a^2))
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL₂ : L^2 = (1-s^2)/(1-a^2) := Real.sq_sqrt (div_nonneg hs₀ hden.le)
  have hL' : |L-1| ≤ 8*b := by
    have hprod : |L-1| ≤ |L-1| * (L+1) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    calc
      _ ≤ _ := hprod
      _ = |L^2-1| := by rw [show L^2-1=(L-1)*(L+1) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ L+1)]
      _ = |a^2-s^2| / (1-a^2) := by
        rw [hL₂, show (1-s^2)/(1-a^2)-1=(a^2-s^2)/(1-a^2) by
          field_simp; ring, abs_div, abs_of_pos hden]
      _ ≤ _ := by
        apply (div_le_iff₀ hden).mpr
        have hx := absolute_square_variation ha hsabs hclose
        have hy := mul_le_mul_of_nonneg_left (show (1/4 : ℝ) ≤ 1-a^2 by linarith) hb
        nlinarith only [hx,hy]
  let z := v - a • u
  have hz : dot u z = 0 := by simp [z,dot_sub3,dot_mul3,hu,a]
  have hz₂ : dot z z = 1-a^2 := by
    dsimp [z]
    rw [dot_sub3, dot_mul3, dot_comm3 (v-a • u) v, dot_comm3 (v-a • u) u]
    simp [dot_sub3,dot_mul3,hv,hu,dot_comm3 v u,a]
    ring
  let w := s • u + L • z
  have hwu : dot u w = s := by simp [w,dot_add3,dot_mul3,hu,hz]
  have hww : dot w w = 1 := by
    have hzero : dot z u = 0 := by rwa [dot_comm3]
    change dot (s • u + L • z) (s • u + L • z) = 1
    simp only [dot_add3, dot_comm3 (s • u + L • z), dot_smul_l, dot_mul3,
      hu,hz,hzero,hz₂,mul_zero,add_zero,zero_add]
    have hLmul : L^2*(1-a^2)=1-s^2 := by
      rw [hL₂, div_mul_cancel₀ _ hden.ne']
    linear_combination hLmul
  refine ⟨w,hww,hwu,(dist_pi_le_iff (by positivity)).mpr ?_⟩
  intro i
  rw [Real.dist_eq]
  have hi : |z i| ≤ 2 := by
    change |v i - a * u i| ≤ 2
    refine (abs_sub_bound _ _).trans ?_
    rw [abs_mul]
    have h₁ := coords_le_one v hv i
    have h₂ := mul_le_mul ha (coords_le_one u hu i) (abs_nonneg _) zero_le_one
    nlinarith only [h₁, h₂]
  have hdiff : v i-w i = (a-s)*u i + (1-L)*z i := by
    simp only [w,z,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hdiff]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_sub_comm 1 L]
  have h₁ := mul_le_mul hclose (coords_le_one u hu i) (abs_nonneg _) hb
  have h₂ := mul_le_mul hL' hi (abs_nonneg _) (show 0 ≤ 8*b by positivity)
  nlinarith only [h₁,h₂]

private theorem cross_coord_abs (u v : Vec) (hu : dot u u = 1) (hv : dot v v = 1)
    (i : Fin 3) : |(u ⨯₃ v) i| ≤ 2 := by
  have h (a b : Fin 3) : |u a * v b| ≤ 1 := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul (coords_le_one u hu a) (coords_le_one v hv b) (abs_nonneg _) zero_le_one
  fin_cases i <;> simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  · exact (abs_sub_bound _ _).trans (by linarith only [h 1 2,h 2 1])
  · exact (abs_sub_bound _ _).trans (by linarith only [h 2 0,h 0 2])
  · exact (abs_sub_bound _ _).trans (by linarith only [h 0 1,h 1 0])

private theorem product_variation {a b c d e : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h₁ : |a-c| ≤ e) (h₂ : |b-d| ≤ e) (hc : |c| ≤ 1) : |a*b-c*d| ≤ 2*e := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have he : 0 ≤ e := (abs_nonneg _).trans h₁
  have hm₁ := mul_le_mul h₁ hb (abs_nonneg _) he
  have hm₂ := mul_le_mul hc h₂ (abs_nonneg _) zero_le_one
  nlinarith only [hm₁,hm₂]

private theorem approximate_anchor_distance (u v x y : Vec)
    (hu : dot u u = 1) (hv : dot v v = 1) (hx : dot x x = 1) (hy : dot y y = 1)
    (hc : dot u v = kllS 3) {e : ℝ}
    (hux : |dot u x-dot u y| ≤ e) (hvx : |dot v x-dot v y| ≤ e)
    (hsgn : 0 ≤ dot (u ⨯₃ v) x * dot (u ⨯₃ v) y) :
    dist x y ≤ 5*e+3*Real.sqrt (8*e) := by
  let s := kllS 3
  have hs : 0 < s := kllS_pos _
  have hs₁ : s < 1 := kllS_three_lt_one
  have he := (abs_nonneg _).trans hux
  let X := dot (u ⨯₃ v) x
  let Y := dot (u ⨯₃ v) y
  have h₁ := dim_three_exact_normal_coordinate u v x hu hv hx hc
  have h₂ := dim_three_exact_normal_coordinate u v y hu hv hy hc
  have hnorm : |X^2-Y^2| ≤ 8*e := by
    have hprod := product_variation (dot_abs_le_one _ _ hu hx) (dot_abs_le_one _ _ hv hx)
      hux hvx (dot_abs_le_one _ _ hu hy)
    have hA := absolute_square_variation (dot_abs_le_one _ _ hu hx)
      (dot_abs_le_one _ _ hu hy) hux
    have hB := absolute_square_variation (dot_abs_le_one _ _ hv hx)
      (dot_abs_le_one _ _ hv hy) hvx
    have heq : X^2-Y^2 =
        -((dot u x)^2-(dot u y)^2) - ((dot v x)^2-(dot v y)^2) +
          (2*s)*(dot u x * dot v x - dot u y * dot v y) := by
      dsimp [X,Y,s]
      linarith only [h₁,h₂]
    rw [heq]
    have h₁' : |-((dot u x)^2-(dot u y)^2) - ((dot v x)^2-(dot v y)^2)| ≤ 4*e := by
      apply (abs_sub_bound _ _).trans
      rw [abs_neg]
      linarith only [hA,hB]
    have h₂' : |(2*s)*(dot u x * dot v x - dot u y * dot v y)| ≤ 4*e := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*s)]
      have hh := mul_le_mul (show 2*s ≤ 2 by linarith) hprod (abs_nonneg _) (by norm_num)
      linarith only [hh]
    exact (abs_add_le _ _).trans (by linarith only [h₁',h₂'])
  have hnormal : |X-Y| ≤ Real.sqrt (8*e) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    have hsum : |X-Y| ≤ |X+Y| := by
      apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      rw [sq_abs,sq_abs]
      change 0 ≤ X*Y at hsgn
      nlinarith only [hsgn]
    have hh := mul_le_mul_of_nonneg_left hsum (abs_nonneg (X-Y))
    rw [← pow_two] at hh
    conv_rhs at hh => rw [← abs_mul, show (X-Y)*(X+Y)=X^2-Y^2 by ring]
    exact hh.trans hnorm
  have hcoeff (a b : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ e) : |a-s*b| ≤ 2*e := by
    apply (abs_sub_bound _ _).trans
    rw [abs_mul,abs_of_pos hs]
    have hp := mul_le_mul hs₁.le hb (abs_nonneg _) zero_le_one
    nlinarith only [ha,hp]
  have hxv := cross_frame_expansion u v (x-y)
  have hcross : dot (u ⨯₃ v) (u ⨯₃ v) = 4/5 := by
    rw [cross_nonzero_of_unit hu hv,hc,kllS_three_sq]
    norm_num
  simp only [hcross, hu, hv, hc, dot_sub3, one_mul] at hxv
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  have hi := congrFun hxv i
  change (4/5 : ℝ) * (x i-y i) =
    (dot u x-dot u y - s*(dot v x-dot v y))*u i +
      (dot v x-dot v y - s*(dot u x-dot u y))*v i + (X-Y)*(u ⨯₃ v) i at hi
  have hp := congrArg abs hi
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4/5)] at hp
  have hmul₁ := mul_le_mul (hcoeff _ _ hux hvx) (coords_le_one u hu i)
    (abs_nonneg _) (show 0 ≤ 2*e by positivity)
  have hmul₂ := mul_le_mul (hcoeff _ _ hvx hux) (coords_le_one v hv i)
    (abs_nonneg _) (show 0 ≤ 2*e by positivity)
  have hmul₃ := mul_le_mul hnormal (cross_coord_abs u v hu hv i)
    (abs_nonneg _) (Real.sqrt_nonneg _)
  let A := (dot u x-dot u y - s*(dot v x-dot v y))*u i
  let B := (dot v x-dot v y - s*(dot u x-dot u y))*v i
  let N := (X-Y)*(u ⨯₃ v) i
  have ha := (abs_add_le (A+B) N).trans (add_le_add_left (abs_add_le A B) |N|)
  dsimp only [A,B,N] at ha
  simp only [abs_mul] at ha
  linarith only [hp,ha,hmul₁,hmul₂,hmul₃,Real.sqrt_nonneg (8*e)]

private theorem unit_neg (u : Vec) (hu : dot u u = 1) : dot (-u) (-u) = 1 := by
  rw [dot_neg3,dot_comm3 (-u),dot_neg3,neg_neg,hu]

private theorem near_parallel (u v : Vec) (hu : dot u u = 1) (hv : dot v v = 1) {t : ℝ}
    (ht : 0 ≤ t) (hclose : 1 - |dot u v| ≤ t) :
    dist u v ≤ Real.sqrt (2*t) ∨ dist u (-v) ≤ Real.sqrt (2*t) := by
  have key (w : Vec) (hw : dot w w = 1) (h : 1 - dot u w ≤ t) :
      dist u w ≤ Real.sqrt (2*t) := by
    apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.dist_eq]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    have hsq : (∑ j, (u j-w j)^2) = 2 * (1-dot u w) := by
      rw [show (∑ j, (u j-w j)^2) = dot (u-w) (u-w) by simp [dot,pow_two]]
      rw [dot_sub3, dot_comm3 (u-w) u, dot_comm3 (u-w) w, dot_sub3,dot_sub3,
        hu,hw,dot_comm3 w u]
      ring
    have hi : (u i-w i)^2 ≤ ∑ j, (u j-w j)^2 :=
      single_le_sum (fun j _ => sq_nonneg (u j-w j)) (mem_univ i)
    linarith only [hi,hsq,h]
  by_cases h : 0 ≤ dot u v
  · left
    exact key v hv (by simpa only [abs_of_nonneg h] using hclose)
  · right
    refine key (-v) (unit_neg v hv) ?_
    simpa only [dot_neg3, abs_of_neg (lt_of_not_ge h)] using hclose

private theorem quantitative_both_off (u v x : Vec)
    (hu : dot u u = 1) (hv : dot v v = 1) (hx : dot x x = 1)
    (hc : dot u v = kllS 3) {e : ℝ}
    (hux : abs (|dot u x| - kllS 3) ≤ e) (hvx : abs (|dot v x| - kllS 3) ≤ e) :
    ∃ j : Fin 6, dist x (moveAnchors u v (icoUnit j)) ≤ 5*e+3*Real.sqrt (8*e) ∨
      dist x (-moveAnchors u v (icoUnit j)) ≤ 5*e+3*Real.sqrt (8*e) := by
  let x' := if 0 ≤ dot u x then x else -x
  have hx' : dot x' x' = 1 := by unfold x'; split_ifs <;> [exact hx; exact unit_neg x hx]
  have hx'u : dot u x' = |dot u x| := by
    unfold x'
    split_ifs with hu
    · exact (abs_of_nonneg hu).symm
    · rw [dot_neg3, abs_of_neg (lt_of_not_ge hu)]
  have hx'v : |dot v x'| = |dot v x| := by
    unfold x'
    split_ifs
    · rfl
    · rw [dot_neg3,abs_neg]
  let b : Bool := decide (dot v x' < 0)
  let n : Bool := decide (dot (u ⨯₃ v) x' < 0)
  obtain ⟨j, s, hs, hjU, hjV, hjN⟩ := icoUnit_four b n
  let z := s • icoUnit j
  let y := moveAnchors u v z
  obtain ⟨hyU, hyV, hyN⟩ := moveAnchors_self u v hu hv hc z
  have hy : dot y y = 1 := by
    rw [show y = moveAnchors u v z from rfl, moveAnchors_dot u v hu hv hc]
    rcases hs with h | h
    · simpa [z,h] using icoUnit_unit j
    · simpa [z,h] using unit_neg (icoUnit j) (icoUnit_unit j)
  have hU : |dot u x'-dot u y| ≤ e := by
    change dot u y = _ at hyU
    rw [hx'u,hyU]
    exact (show abs (|dot u x| - dot (icoUnit 0) z) ≤ e from by rw [show dot (icoUnit 0) z = _ from hjU]; exact hux)
  have hV : |dot v x'-dot v y| ≤ e := by
    change dot v y = _ at hyV
    rw [hyV,show dot (-icoUnit 1) z = _ from hjV]
    by_cases h : dot v x' < 0
    · simp only [b,h,decide_true,ite_true]
      have ht : |dot v x' - -kllS 3| = abs (|dot v x'| - kllS 3) := by
        rw [abs_of_neg h, ← abs_neg (dot v x' - -kllS 3)]
        congr 1
        ring
      rw [ht, hx'v]
      exact hvx
    · simp only [b,h,decide_false,ite_false]
      rw [← abs_of_nonneg (le_of_not_gt h), hx'v]
      exact hvx
  have hN : 0 ≤ dot (u ⨯₃ v) x' * dot (u ⨯₃ v) y := by
    change dot (u ⨯₃ v) y = _ at hyN
    rw [hyN]
    by_cases h : dot (u ⨯₃ v) x' < 0
    · have hz : dot (icoUnit 0 ⨯₃ -icoUnit 1) z ≤ 0 := by
        exact le_of_lt (by simpa only [n,h,decide_true,ite_true,z] using hjN)
      exact mul_nonneg_of_nonpos_of_nonpos h.le hz
    · have hz : 0 ≤ dot (icoUnit 0 ⨯₃ -icoUnit 1) z := by
        simpa only [n,h,decide_false,Bool.false_eq_true,ite_false,z] using hjN
      exact mul_nonneg (le_of_not_gt h) hz
  have hdist := approximate_anchor_distance u v x' y hu hv hx' hy hc hU hV hN
  refine ⟨j,?_⟩
  rcases hs with hs | hs
  · have hy' : y = moveAnchors u v (icoUnit j) := by simp [y,z,hs]
    rw [hy'] at hdist
    by_cases h : 0 ≤ dot u x
    · exact Or.inl (by simpa only [x',h,ite_true] using hdist)
    · exact Or.inr (by
        have h := show dist (-x) (moveAnchors u v (icoUnit j)) ≤ _ from by
          simpa only [x',h,ite_false] using hdist
        simpa only [← dist_neg_neg (-x),neg_neg] using h)
  · have hy' : y = -moveAnchors u v (icoUnit j) := by simp [y,z,hs,moveAnchors_neg]
    rw [hy'] at hdist
    by_cases h : 0 ≤ dot u x
    · exact Or.inr (by simpa only [x',h,ite_true] using hdist)
    · exact Or.inl (by simpa only [x',h,ite_false,dist_neg_neg] using hdist)

private theorem explicit_ico_cover {r : ℝ} (hr : 0 < r) :
    let b := min ((r/200)^2) (1/10000)
    let η := b^3/8
    ∀ u v : Vec, dot u u = 1 → dot v v = 1 → 0 ≤ dot u v → dot u v ≤ 3/4 →
      kllQ 3 (dot u v) ≤ η →
      ∃ w : Fin 6 → Vec,
        (∀ j, dot (w j) (w j) = 1) ∧
        (∀ i j, i ≠ j → |dot (w i) (w j)| = kllS 3) ∧
        (∀ x, (∑ j, dot x (w j) • w j) = (2 : ℝ) • x) ∧
        (∀ x : Vec, dot x x = 1 → kllQ 3 |dot u x| + kllQ 3 |dot v x| ≤ η →
          ∃ j : Fin 6, dist x (w j) < r ∨ dist x (-w j) < r) := by
  intro b η u v hu hv ht ht' hQ
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hbcap₁ : b ≤ (r/200)^2 := min_le_left _ _
  have hbcap₂ : b ≤ 1/10000 := min_le_right _ _
  have hδ : |dot u v-kllS 3| ≤ b := by
    rcases small_root_error ht (ht'.trans (by norm_num)) hb hQ with h | h
    · linarith only [ht', hbcap₂, h]
    · exact h
  obtain ⟨v',hv',hc,hvv⟩ := exact_second_anchor u v hu hv ht ht' hb.le hδ
  let w (j : Fin 6) := moveAnchors u v' (icoUnit j)
  have hunit (j : Fin 6) : dot (w j) (w j) = 1 :=
    (moveAnchors_dot u v' hu hv' hc _ _).trans (icoUnit_unit j)
  have hoff (i j : Fin 6) (h : i ≠ j) : |dot (w i) (w j)| = kllS 3 := by
    change |dot (moveAnchors u v' (icoUnit i)) (moveAnchors u v' (icoUnit j))| = _
    rw [moveAnchors_dot u v' hu hv' hc]
    exact icoUnit_pair i j h
  refine ⟨w,hunit,hoff,moveAnchors_frame u v' hu hv' hc,?_⟩
  intro x hx hxQ
  have h₁ := kllQ_nonneg 3 (abs_nonneg _) (dot_abs_le_one _ _ hu hx)
  have h₂ := kllQ_nonneg 3 (abs_nonneg _) (dot_abs_le_one _ _ hv hx)
  have root₁ := small_root_error (abs_nonneg _) (dot_abs_le_one _ _ hu hx) hb
    (show kllQ 3 |dot u x| ≤ η by linarith)
  have root₂ := small_root_error (abs_nonneg _) (dot_abs_le_one _ _ hv hx) hb
    (show kllQ 3 |dot v x| ≤ η by linarith)
  let t := Real.sqrt b
  have ht₀ : 0 < t := Real.sqrt_pos.2 hb
  have ht₂ : t^2 = b := Real.sq_sqrt hb.le
  have htR : t ≤ r/200 := (sq_le_sq₀ ht₀.le (by positivity)).mp (ht₂ ▸ hbcap₁)
  have htSmall : t ≤ 1/100 := (sq_le_sq₀ ht₀.le (by norm_num)).mp
    (by rw [ht₂]; exact hbcap₂.trans (by norm_num))
  have hB : b ≤ t/100 := by
    rw [← ht₂]
    nlinarith only [mul_le_mul_of_nonneg_right htSmall ht₀.le]
  have hsqrt : Real.sqrt (8*(52*b)) ≤ 21*t := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,ht₂]
    nlinarith only [hb]
  have hsmall : 5*(52*b) + 3*Real.sqrt (8*(52*b)) < r := by
    linarith only [hsqrt,hB,htR,hr]
  have hsqrt' : Real.sqrt (2*(52*b)) < r := by
    exact (lt_of_le_of_lt (Real.sqrt_le_sqrt (by linarith : 2*(52*b) ≤ 8*(52*b))) (by
      linarith only [hsqrt,htR,hr]))
  have hp (y : Vec) (hy : dot y y = 1) (h : 1-|dot y x| ≤ 52*b) :
      dist x y < r ∨ dist x (-y) < r := by
    have hh := near_parallel x y hx hy (show 0 ≤ 52*b by positivity)
      (by simpa only [dot_comm3 x y] using h)
    exact hh.imp (·.trans_lt hsqrt') (·.trans_lt hsqrt')
  have hvv' : abs (|dot v' x| - |dot v x|) ≤ 51*b := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm]
    simpa only [show (3:ℝ)*(17*b) = 51*b by ring] using
      dot_variation v v' x hx (by positivity) hvv
  rcases root₁ with hpar | hoff₁
  · have he : w 0 = u := moveAnchors_first u v' hu hv' hc
    refine ⟨0,?_⟩
    rw [he]
    exact hp u hu (hpar.trans (by linarith only [hb]))
  rcases root₂ with hpar | hoff₂
  · have he : -w 1 = v' := by
      rw [show w 1 = _ from rfl,← moveAnchors_neg,moveAnchors_second u v' hu hv' hc]
    have hclose : 1-|dot v' x| ≤ 52*b := by
      have hh := (abs_le.mp hvv').1
      linarith only [hh,hpar]
    have hrev : w 1 = -v' := by rw [← he,neg_neg]
    rcases hp v' hv' hclose with h | h
    · exact ⟨1, Or.inr (by simpa only [he] using h)⟩
    · exact ⟨1, Or.inl (by simpa only [hrev] using h)⟩
  · have hov : abs (|dot v' x| - kllS 3) ≤ 52*b := by
      have he := abs_sub_le (|dot v' x|) (|dot v x|) (kllS 3)
      linarith only [he,hvv',hoff₂]
    obtain ⟨j,h⟩ := quantitative_both_off u v' x hu hv' hx hc
      (hoff₁.trans (by linarith only [hb])) hov
    exact ⟨j,h.imp (·.trans_lt hsmall) (·.trans_lt hsmall)⟩

/-- A finite law with small pair energy is concentrated on the six signed
lines of a common exact frame, up to a mass bounded by the energy. -/
theorem dim_three_clustered_mass_quantitative {r : ℝ} (hr : 0 < r) :
    let η := (min ((r/200)^2) (1/10000))^3 / 8
    ∀ {I : Type*} [Fintype I] (u : I → Fin 3 → ℝ) (τ : I → ℝ),
      (∀ i, 0 ≤ τ i) → (∑ i, τ i = 1) → (∀ i, dot (u i) (u i) = 1) →
      (∀ i, ∑ j, τ j * (dot (u i) (u j)) ^ 2 ≤ 1 / 2) →
      ∀ (e : ℝ), e ≤ η / 18 →
      (∑ i, ∑ j, τ i * τ j * kllQ 3 |dot (u i) (u j)|) ≤ e →
      ∃ w : Fin 6 → Fin 3 → ℝ,
        (∀ j, dot (w j) (w j) = 1) ∧
        (∀ i j, i ≠ j → |dot (w i) (w j)| = kllS 3) ∧
        (∀ z : Fin 3 → ℝ, (∑ j, dot z (w j) • w j) = (2 : ℝ) • z) ∧
        (∑ i ∈ univ.filter (fun i => ∀ j, r ≤ dist (u i) (w j) ∧
          r ≤ dist (u i) (-w j)), τ i) ≤ 19 * e / η := by
  classical
  intro η I _
  have hη : 0 < η := div_pos (pow_pos (lt_min (by positivity) (by norm_num)) _) (by norm_num)
  intro u τ hτ hτ₁ hu hsecond e he henergy
  obtain ⟨i,j,hpair,hi,hj⟩ := exists_dim_three_anchor_pair u τ hτ hτ₁ hu hsecond henergy
  let v := if 0 ≤ dot (u i) (u j) then u j else -u j
  have hv : dot v v = 1 := by
    unfold v
    split_ifs
    · exact hu j
    · rw [dot_neg3, dot_comm3 (-(u j)), dot_neg3, neg_neg, hu]
  have hdot : dot (u i) v = |dot (u i) (u j)| := by
    unfold v
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [dot_neg3, abs_of_neg (lt_of_not_ge h)]
  have hvabs (x : Vec) : |dot v x| = |dot (u j) x| := by
    unfold v
    split_ifs
    · rfl
    · rw [dot_comm3, dot_neg3, abs_neg, dot_comm3]
  have hrow (a b : I) : 0 ≤ kllQ 3 |dot (u a) (u b)| :=
    kllQ_nonneg 3 (abs_nonneg _) (dot_abs_le_one _ _ (hu a) (hu b))
  have hJR : 0 ≤ ∑ k, τ k * kllQ 3 |dot (u j) (u k)| :=
    sum_nonneg fun k _ => mul_nonneg (hτ k) (hrow j k)
  have hQ : kllQ 3 (dot (u i) v) ≤ η := by
    rw [hdot]
    linarith only [hj, he, hJR]
  obtain ⟨w,hw,hoff,hframe,hcover⟩ :=
    explicit_ico_cover hr (u i) v (hu i) hv (by rw [hdot]; positivity) (by rwa [hdot]) hQ
  refine ⟨w, hw, hoff, hframe, ?_⟩
  let B := univ.filter (fun k => ∀ l, r ≤ dist (u k) (w l) ∧ r ≤ dist (u k) (-w l))
  let E (k : I) := kllQ 3 |dot (u i) (u k)| + kllQ 3 |dot (u j) (u k)|
  have hB (k : I) (hk : k ∈ B) : η ≤ E k := by
    by_contra! h
    have h' : kllQ 3 |dot (u i) (u k)| + kllQ 3 |dot v (u k)| ≤ η := by
      rw [hvabs]
      exact h.le
    obtain ⟨l, hdist | hdist⟩ := hcover (u k) (hu k) h'
    · exact hdist.not_ge ((mem_filter.mp hk).2 l).1
    · exact hdist.not_ge ((mem_filter.mp hk).2 l).2
  have hcost : η * ∑ k ∈ B, τ k ≤ 19 * e := by
    rw [mul_sum]
    calc
      _ ≤ ∑ k ∈ B, τ k * E k := sum_le_sum fun k hk => by
        rw [mul_comm η]
        exact mul_le_mul_of_nonneg_left (hB k hk) (hτ k)
      _ ≤ ∑ k, τ k * E k :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
          mul_nonneg (hτ k) (add_nonneg (hrow i k) (hrow j k))
      _ ≤ _ := by
        unfold E
        simp only [mul_add, sum_add_distrib]
        linarith only [hi, hj, hrow i j]
  exact (le_div_iff₀ hη).2 (by rwa [mul_comm])

#print axioms dim_three_clustered_mass_quantitative

end KLLChordalGap
