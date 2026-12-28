/- GID: D5/S3/Geometry/Hyperideal/CFMPAnisotropicAngleCorners
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/CFMPAnisotropicAngleCorners
   mirror-E: none(waiver:anisotropic-angle-corner-extremum)
   anchors: []
   utility: none
   digest: Exact endpoint extremum and all sixteen adjacent corners for the original selected-edge cosine. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

theorem sqrt_shift_concave (u v k t : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ k)
    (hU : k ≤ u^2) (hV : k ≤ v^2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t)*Real.sqrt (u^2-k)+t*Real.sqrt (v^2-k) ≤
      Real.sqrt (((1-t)*u+t*v)^2-k) := by
  let a := Real.sqrt (u^2-k)
  let b := Real.sqrt (v^2-k)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = u^2-k := Real.sq_sqrt (sub_nonneg.mpr hU)
  have hb2 : b^2 = v^2-k := Real.sq_sqrt (sub_nonneg.mpr hV)
  have huv : k ≤ u*v := by
    by_cases h : u ≤ v
    · exact hU.trans (by nlinarith [mul_nonneg hu (sub_nonneg.mpr h)])
    · exact hV.trans (by nlinarith [mul_nonneg hv (sub_nonneg.mpr (le_of_not_ge h))])
  have hsq : (u*v-k)^2-(a*b)^2 = k*(u-v)^2 := by
    calc
      _ = (u*v-k)^2-a^2*b^2 := by ring
      _ = _ := by rw [ha2,hb2]; ring
  have hab : a*b ≤ u*v-k := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr huv)
    linarith [mul_nonneg hk (sq_nonneg (u-v))]
  have hcross : 0 ≤ 2*t*(1-t)*(u*v-k-a*b) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) (sub_nonneg.mpr ht1))
      (sub_nonneg.mpr hab)
  have hdiff : (((1-t)*u+t*v)^2-k)-((1-t)*a+t*b)^2 =
      2*t*(1-t)*(u*v-k-a*b) := by
    calc
      _ = (1-t)^2*(u^2-a^2)+t^2*(v^2-b^2)+2*t*(1-t)*(u*v-a*b)-k := by ring
      _ = _ := by rw [show u^2-a^2=k by linarith,show v^2-b^2=k by linarith]; ring
  have hsqle : ((1-t)*a+t*b)^2 ≤ ((1-t)*u+t*v)^2-k := by linarith
  have hr : 0 ≤ ((1-t)*u+t*v)^2-k := le_trans (sq_nonneg _) hsqle
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hr]
  exact hsqle

theorem ratio_endpoint (u v k t A C : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hk : 0 ≤ k)
    (hU : k < u^2) (hV : k < v^2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hA : 0 ≤ A) :
    (A*((1-t)*u+t*v)+C)/Real.sqrt (((1-t)*u+t*v)^2-k) ≤
      max ((A*u+C)/Real.sqrt (u^2-k)) ((A*v+C)/Real.sqrt (v^2-k)) := by
  let x := (1-t)*u+t*v
  let a := Real.sqrt (u^2-k)
  let b := Real.sqrt (v^2-k)
  let d := Real.sqrt (x^2-k)
  let M := max ((A*u+C)/a) ((A*v+C)/b)
  have hx1 : u ≤ x := by dsimp [x]; nlinarith [mul_nonneg ht (sub_nonneg.mpr huv)]
  have hx2 : x ≤ v := by dsimp [x]; nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr huv)]
  have hv : 0 ≤ v := hu.trans huv
  have hx : 0 ≤ x := hu.trans hx1
  have hxU : k < x^2 := hU.trans_le ((sq_le_sq₀ hu hx).2 hx1)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hU)
  have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hV)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hxU)
  have hd_b : d ≤ b := Real.sqrt_le_sqrt (sub_le_sub_right ((sq_le_sq₀ hx hv).2 hx2) k)
  have hMa : A*u+C ≤ M*a := (div_le_iff₀ ha).1 (le_max_left _ _)
  have hMb : A*v+C ≤ M*b := (div_le_iff₀ hb).1 (le_max_right _ _)
  change (A*x+C)/d ≤ M
  apply (div_le_iff₀ hd).2
  by_cases hM : 0 ≤ M
  · have hc : (1-t)*a+t*b ≤ d := sqrt_shift_concave u v k t hu hv hk hU.le hV.le ht ht1
    calc
      A*x+C = (1-t)*(A*u+C)+t*(A*v+C) := by dsimp [x]; ring
      _ ≤ (1-t)*(M*a)+t*(M*b) :=
        add_le_add (mul_le_mul_of_nonneg_left hMa (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hMb ht)
      _ = M*((1-t)*a+t*b) := by ring
      _ ≤ M*d := mul_le_mul_of_nonneg_left hc hM
  · have hM' : M ≤ 0 := le_of_not_ge hM
    calc
      A*x+C ≤ A*v+C := add_le_add (mul_le_mul_of_nonneg_left hx2 hA) (le_refl C)
      _ ≤ M*b := hMb
      _ ≤ M*d := mul_le_mul_of_nonpos_left hd_b hM'

#print axioms sqrt_shift_concave
#print axioms ratio_endpoint

def rawCos (r y z o v w : ℝ) : ℝ :=
  N r y z o v w / Real.sqrt (D1 r y w * D2 r z v)

theorem rawCos_factor (r y z o v w : ℝ) (hr : 1 ≤ r) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hv : 1 ≤ v) (hw : 1 ≤ w) :
    rawCos r y z o v w =
      (N r y z o v w / Real.sqrt (D1 r y w)) / Real.sqrt (D2 r z v) := by
  have hD1 : 0 ≤ D1 r y w := by
    have hp : 0 ≤ r*y*w := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    unfold D1
    nlinarith [sq_nonneg r, sq_nonneg y,sq_nonneg w, mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ r+1 by linarith)]
  unfold rawCos
  rw [Real.sqrt_mul hD1, div_div]

theorem adjacent_y_endpoint (r L U t z o v w : ℝ)
    (hr : 1 ≤ r) (hL : 1 ≤ L) (hLU : L ≤ U)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : 1 ≤ z) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    rawCos r ((1-t)*L+t*U) z o v w ≤
      max (rawCos r L z o v w) (rawCos r U z o v w) := by
  let k := (r^2-1)*(w^2-1)
  let u := L+r*w
  let q := U+r*w
  let A := z+r*v
  let C := v*w+r*z*w-(r^2-1)*o-A*(r*w)
  have hrw : 0 ≤ r*w := mul_nonneg (by linarith) (by linarith)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have huq : u ≤ q := by dsimp [u,q]; linarith
  have hk : 0 ≤ k := by
    dsimp [k]
    apply mul_nonneg <;>
      nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ r+1 by linarith),
                 mul_nonneg (show 0 ≤ w-1 by linarith) (show 0 ≤ w+1 by linarith)]
  have hA : 0 ≤ A := by dsimp [A]; linarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ v by linarith)]
  have hshift (y : ℝ) : (y+r*w)^2-k = D1 r y w := by dsimp [k,D1]; ring
  have hpos (y : ℝ) (hy : 1 ≤ y) : 0 < D1 r y w := by
    have hp : 0 ≤ r*y*w := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    unfold D1
    nlinarith [sq_nonneg y,sq_nonneg w,
      mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ r+1 by linarith),
      mul_nonneg (show 0 ≤ y-1 by linarith) (show 0 ≤ y+1 by linarith)]
  have hU : 1 ≤ U := hL.trans hLU
  have hku : k < u^2 := by
    have h := hpos L hL
    dsimp [u]; linarith [hshift L]
  have hkq : k < q^2 := by
    have h := hpos U hU
    dsimp [q]; linarith [hshift U]
  have hnum (y : ℝ) : A*(y+r*w)+C = N r y z o v w := by dsimp [A,C,N]; ring
  have hx : 1 ≤ (1-t)*L+t*U := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hLU)]
  have hmix : (1-t)*u+t*q = ((1-t)*L+t*U)+r*w := by dsimp [u,q]; ring
  have hraw := ratio_endpoint u q k t A C hu huq hk hku hkq ht ht1 hA
  rw [hmix, hnum, hshift] at hraw
  have hraw' : N r ((1-t)*L+t*U) z o v w / Real.sqrt (D1 r ((1-t)*L+t*U) w) ≤
      max (N r L z o v w / Real.sqrt (D1 r L w)) (N r U z o v w / Real.sqrt (D1 r U w)) := by
    dsimp [u,q] at hraw
    rwa [hnum,hnum,hshift,hshift] at hraw
  have hD2 : 0 < Real.sqrt (D2 r z v) := by
    apply Real.sqrt_pos.mpr
    unfold D2
    have hp : 0 ≤ r*z*v := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith [sq_nonneg z,sq_nonneg v,
       mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ r+1 by linarith),
       mul_nonneg (show 0 ≤ z-1 by linarith) (show 0 ≤ z+1 by linarith)]
  rw [rawCos_factor r _ z o v w hr hx hz hv hw,
      rawCos_factor r L z o v w hr hL hz hv hw,
      rawCos_factor r U z o v w hr hU hz hv hw]
  by_cases h : N r L z o v w / Real.sqrt (D1 r L w) ≤ N r U z o v w / Real.sqrt (D1 r U w)
  · rw [max_eq_right h] at hraw'
    exact le_trans ((div_le_div_iff_of_pos_right hD2).2 hraw') (le_max_right _ _)
  · rw [max_eq_left (le_of_not_ge h)] at hraw'
    exact le_trans ((div_le_div_iff_of_pos_right hD2).2 hraw') (le_max_left _ _)

#print axioms adjacent_y_endpoint

theorem adjacent_y_box (r B y z o v w : ℝ)
    (hr : 1 ≤ r) (hy : 1 ≤ y) (hBy : y ≤ B)
    (hz : 1 ≤ z) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    rawCos r y z o v w ≤ max (rawCos r 1 z o v w) (rawCos r B z o v w) := by
  have hB : 1 ≤ B := hy.trans hBy
  by_cases heq : B = 1
  · have heqy : y = 1 := le_antisymm (heq ▸ hBy) hy
    rw [heqy,heq]
    exact le_max_left _ _
  · have hB' : 0 < B-1 := by
      have hh : 1 < B := lt_of_le_of_ne hB (Ne.symm heq)
      linarith
    let t := (y-1)/(B-1)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy) hB'.le
    have ht1 : t ≤ 1 := by
      apply (div_le_iff₀ hB').2
      linarith
    have htprod : t*(B-1)=y-1 := by dsimp [t]; exact div_mul_cancel₀ _ (ne_of_gt hB')
    have hmix : (1-t)*1+t*B=y := by linarith
    have h := adjacent_y_endpoint r 1 B t z o v w hr le_rfl hB ht ht1 hz hv hw
    simpa only [hmix] using h

theorem rawCos_swap_z (r y z o v w : ℝ) :
    rawCos r y z o v w = rawCos r z y o w v := by
  unfold rawCos
  have hn : N r y z o v w = N r z y o w v := by unfold N; ring
  have hd : D1 r y w * D2 r z v = D1 r z v * D2 r y w := by unfold D1 D2; ring
  rw [hn,hd]

theorem rawCos_swap_w (r y z o v w : ℝ) :
    rawCos r y z o v w = rawCos r w v o z y := by
  unfold rawCos
  have hn : N r y z o v w = N r w v o z y := by unfold N; ring
  have hd : D1 r y w * D2 r z v = D1 r w y * D2 r v z := by unfold D1 D2; ring
  rw [hn,hd]

theorem rawCos_swap_v (r y z o v w : ℝ) :
    rawCos r y z o v w = rawCos r v w o y z := by
  rw [rawCos_swap_w r y z o v w,rawCos_swap_z r w v o z y]

theorem adjacent_z_box (r B y z o v w : ℝ)
    (hr : 1 ≤ r) (hy : 1 ≤ y) (hz : 1 ≤ z) (hBz : z ≤ B)
    (hv : 1 ≤ v) (hw : 1 ≤ w) :
    rawCos r y z o v w ≤ max (rawCos r y 1 o v w) (rawCos r y B o v w) := by
  rw [rawCos_swap_z r y z o v w,rawCos_swap_z r y 1 o v w,rawCos_swap_z r y B o v w]
  exact adjacent_y_box r B z y o w v hr hz hBz hy hw hv

theorem adjacent_w_box (r B y z o v w : ℝ)
    (hr : 1 ≤ r) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hBw : w ≤ B) :
    rawCos r y z o v w ≤ max (rawCos r y z o v 1) (rawCos r y z o v B) := by
  rw [rawCos_swap_w r y z o v w,rawCos_swap_w r y z o v 1,rawCos_swap_w r y z o v B]
  exact adjacent_y_box r B w v o z y hr hw hBw hv hz hy

theorem adjacent_v_box (r B y z o v w : ℝ)
    (hr : 1 ≤ r) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hv : 1 ≤ v) (hBv : v ≤ B) (hw : 1 ≤ w) :
    rawCos r y z o v w ≤ max (rawCos r y z o 1 w) (rawCos r y z o B w) := by
  rw [rawCos_swap_v r y z o v w,rawCos_swap_v r y z o 1 w,rawCos_swap_v r y z o B w]
  exact adjacent_y_box r B v w o y z hr hv hBv hw hy hz

theorem opposite_one (r y z o v w : ℝ)
    (hr : 1 ≤ r) (hy : 1 ≤ y) (hz : 1 ≤ z) (ho : 1 ≤ o)
    (hv : 1 ≤ v) (hw : 1 ≤ w) :
    rawCos r y z o v w ≤ rawCos r y z 1 v w := by
  have hp (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 < D1 r a b := by
    have h : 0 ≤ r*a*b := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    unfold D1
    nlinarith [sq_nonneg b,
      mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ r+1 by linarith),
      mul_nonneg (show 0 ≤ a-1 by linarith) (show 0 ≤ a+1 by linarith)]
  have hb : 0 < D2 r z v := by simpa [D1,D2] using hp z v hz hv
  unfold rawCos
  apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (mul_pos (hp y w hy hw) hb))).2
  unfold N
  have hcoef : 0 ≤ r^2-1 := by nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ r+1 by linarith)]
  nlinarith [mul_nonneg hcoef (sub_nonneg.mpr ho)]

private theorem choose_max {a b c : ℝ} (h : a ≤ max b c) : a ≤ b ∨ a ≤ c := by
  rcases le_total b c with hbc | hcb
  · right; rwa [max_eq_right hbc] at h
  · left; rwa [max_eq_left hcb] at h

theorem upper_corner_exists (r y z o v w By Bz Bv Bw : ℝ)
    (hr : 1 ≤ r) (hy : 1 ≤ y) (hz : 1 ≤ z) (ho : 1 ≤ o)
    (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hBy : y ≤ By) (hBz : z ≤ Bz) (hBv : v ≤ Bv) (hBw : w ≤ Bw) :
    ∃ y' z' v' w' : ℝ,
      (y'=1 ∨ y'=By) ∧ (z'=1 ∨ z'=Bz) ∧ (v'=1 ∨ v'=Bv) ∧ (w'=1 ∨ w'=Bw) ∧
      rawCos r y z o v w ≤ rawCos r y' z' 1 v' w' := by
  have h0 := opposite_one r y z o v w hr hy hz ho hv hw
  have exY : ∃ y' : ℝ, (y'=1 ∨ y'=By) ∧ 1 ≤ y' ∧ rawCos r y z 1 v w ≤ rawCos r y' z 1 v w := by
    rcases choose_max (adjacent_y_box r By y z 1 v w hr hy hBy hz hv hw) with h | h
    · exact ⟨1,Or.inl rfl,le_rfl,h⟩
    · exact ⟨By,Or.inr rfl,hy.trans hBy,h⟩
  obtain ⟨yy,hyy,hyy1,hyc⟩ := exY
  have exZ : ∃ z' : ℝ, (z'=1 ∨ z'=Bz) ∧ 1 ≤ z' ∧ rawCos r yy z 1 v w ≤ rawCos r yy z' 1 v w := by
    rcases choose_max (adjacent_z_box r Bz yy z 1 v w hr hyy1 hz hBz hv hw) with h | h
    · exact ⟨1,Or.inl rfl,le_rfl,h⟩
    · exact ⟨Bz,Or.inr rfl,hz.trans hBz,h⟩
  obtain ⟨zz,hzz,hzz1,hzc⟩ := exZ
  have exV : ∃ v' : ℝ, (v'=1 ∨ v'=Bv) ∧ 1 ≤ v' ∧ rawCos r yy zz 1 v w ≤ rawCos r yy zz 1 v' w := by
    rcases choose_max (adjacent_v_box r Bv yy zz 1 v w hr hyy1 hzz1 hv hBv hw) with h | h
    · exact ⟨1,Or.inl rfl,le_rfl,h⟩
    · exact ⟨Bv,Or.inr rfl,hv.trans hBv,h⟩
  obtain ⟨vv,hvv,hvv1,hvc⟩ := exV
  have exW : ∃ w' : ℝ, (w'=1 ∨ w'=Bw) ∧ rawCos r yy zz 1 vv w ≤ rawCos r yy zz 1 vv w' := by
    rcases choose_max (adjacent_w_box r Bw yy zz 1 vv w hr hyy1 hzz1 hvv1 hw hBw) with h | h
    · exact ⟨1,Or.inl rfl,h⟩
    · exact ⟨Bw,Or.inr rfl,h⟩
  obtain ⟨ww,hww,hwc⟩ := exW
  exact ⟨yy,zz,vv,ww,hyy,hzz,hvv,hww,h0.trans (hyc.trans (hzc.trans (hvc.trans hwc)))⟩

#print axioms upper_corner_exists

theorem upper_bound_iff_corners (r By Bz Bv Bw M : ℝ)
    (hr : 1 ≤ r) (hBy : 1 ≤ By) (hBz : 1 ≤ Bz)
    (hBv : 1 ≤ Bv) (hBw : 1 ≤ Bw) :
    (∀ y z o v w : ℝ, 1 ≤ y → y ≤ By → 1 ≤ z → z ≤ Bz → 1 ≤ o →
      1 ≤ v → v ≤ Bv → 1 ≤ w → w ≤ Bw → rawCos r y z o v w ≤ M) ↔
    (∀ y z v w : ℝ, (y=1 ∨ y=By) → (z=1 ∨ z=Bz) →
      (v=1 ∨ v=Bv) → (w=1 ∨ w=Bw) → rawCos r y z 1 v w ≤ M) := by
  constructor
  · intro h y z v w hy hz hv hw
    have bounds (a B : ℝ) (hB : 1 ≤ B) (h : a=1 ∨ a=B) : 1 ≤ a ∧ a ≤ B := by
      rcases h with rfl | rfl
      · exact ⟨le_rfl,hB⟩
      · exact ⟨hB,le_rfl⟩
    exact h y z 1 v w (bounds y By hBy hy).1 (bounds y By hBy hy).2
      (bounds z Bz hBz hz).1 (bounds z Bz hBz hz).2 le_rfl
      (bounds v Bv hBv hv).1 (bounds v Bv hBv hv).2
      (bounds w Bw hBw hw).1 (bounds w Bw hBw hw).2
  · intro h y z o v w hy hY hz hZ ho hv hV hw hW
    obtain ⟨yy,zz,vv,ww,hy',hz',hv',hw',hc⟩ :=
      upper_corner_exists r y z o v w By Bz Bv Bw hr hy hz ho hv hw hY hZ hV hW
    exact hc.trans (h yy zz vv ww hy' hz' hv' hw')

#print axioms upper_bound_iff_corners
end D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
