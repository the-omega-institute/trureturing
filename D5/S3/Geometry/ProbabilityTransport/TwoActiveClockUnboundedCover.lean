/- GID: D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover.claim; result=D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover.result; claim=D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover.claim
   digest: Two fixed active clock rates can require arbitrarily many interval certificates. -/

module

import all D5.S3.Geometry.ProbabilityTransport.TwoActiveClockCertificateRefutation
import all D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull

public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A moving chord gives a uniform lower obstruction for every prescribed interval count. -/

set_option autoImplicit false
open Set Real

namespace D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover

noncomputable section

private def scale : ℝ := 5 / 4
private def M : ℝ := scale ^ 6
private def A : ℝ := M - 1 / M
private def B : ℝ := (scale - M) / 4
private def C : ℝ := M - 1 / scale
private def L : ℝ := 51 / 25
private def R : ℝ := 41 / 20

private def xs (z : ℝ) : ℝ := z / 4 - 1 / z
private def ys (z : ℝ) : ℝ := B * z + C / z
private def xf (z : ℝ) : ℝ := z ^ 6 / 4 - 1 / z ^ 6
private def yf (z : ℝ) : ℝ := A / z ^ 6
private def dxs (z : ℝ) : ℝ := 1 / 4 + 1 / z ^ 2
private def dys (z : ℝ) : ℝ := B - C / z ^ 2
private def dxf (z : ℝ) : ℝ := 6 * z ^ 5 / 4 + 6 / z ^ 7
private def dyf (z : ℝ) : ℝ := -6 * A / z ^ 7
private def slopeAt (s f : ℝ) : ℝ := (yf f - ys s) / (xf f - xs s)
private def shift (s f : ℝ) : ℝ := (xf f - 16) / (xf f - xs s)
private def fastDerivative (s f : ℝ) : ℝ := (1 - shift s f) * (dyf f - slopeAt s f * dxf f)
private def slowDerivative (s f : ℝ) : ℝ := shift s f * (dys s - slopeAt s f * dxs s)
private def diagonalDerivative (z : ℝ) : ℝ := fastDerivative z z + slowDerivative z z

private theorem endpoint_derivatives : 0 < diagonalDerivative L ∧ diagonalDerivative R < 0 := by
  constructor <;> norm_num [diagonalDerivative, fastDerivative, slowDerivative, slopeAt, shift,
    xf, xs, yf, ys, dxf, dxs, dyf, dys, L, R, A, B, C, M, scale]

private theorem endpoint_coordinates :
    0 < xs L ∧ xs R < 1 ∧ 16 < xf L ∧ yf L < 1/10 ∧ 1/10 < ys R := by
  norm_num [xs, xf, ys, yf, L, R, A, B, C, M, scale]

private theorem endpoint_constants :
    0 < A ∧ 0 < C ∧ B < -1/2 ∧ C / R^2 > 1/2 ∧ 1 < L := by
  norm_num [A, B, C, M, scale, L, R]

private def chord (s f : ℝ) : ℝ := shift s f * ys s + (1 - shift s f) * yf f

private theorem dxs_deriv {z : ℝ} (hz : z ≠ 0) : HasDerivAt xs (dxs z) z := by
  have h := (hasDerivAt_id z).div_const (4 : ℝ) |>.sub
    ((hasDerivAt_const z (1 : ℝ)).div (hasDerivAt_id z) hz)
  convert h using 1 <;> try rfl
  unfold dxs
  simp
  ring

private theorem dys_deriv {z : ℝ} (hz : z ≠ 0) : HasDerivAt ys (dys z) z := by
  have h := ((hasDerivAt_id z).const_mul B).add
    ((hasDerivAt_const z C).div (hasDerivAt_id z) hz)
  convert h using 1 <;> try rfl
  unfold dys
  simp
  ring

private theorem dxf_deriv {z : ℝ} (hz : z ≠ 0) : HasDerivAt xf (dxf z) z := by
  have hp := (hasDerivAt_id z).pow 6
  have h := (hp.div_const (4 : ℝ)).sub
    ((hasDerivAt_const z (1 : ℝ)).div hp (pow_ne_zero 6 hz))
  convert h using 1 <;> try rfl
  unfold dxf
  simp
  field_simp [hz]
  ring

private theorem dyf_deriv {z : ℝ} (hz : z ≠ 0) : HasDerivAt yf (dyf z) z := by
  have hp := (hasDerivAt_id z).pow 6
  have h := (hasDerivAt_const z A).div hp (pow_ne_zero 6 hz)
  convert h using 1 <;> try rfl
  unfold dyf
  simp
  field_simp [hz]

private theorem diagonal_deriv {z : ℝ} (hz : z ≠ 0) (hgap : xf z - xs z ≠ 0) :
    HasDerivAt (fun x => chord x x) (diagonalDerivative z) z := by
  have hs := ((dxf_deriv hz).sub (hasDerivAt_const z (16 : ℝ))).div
    ((dxf_deriv hz).sub (dxs_deriv hz)) hgap
  have h := (hs.mul (dys_deriv hz)).add (((hasDerivAt_const z (1 : ℝ)).sub hs).mul (dyf_deriv hz))
  convert h using 1 <;> try rfl
  simp [diagonalDerivative, slowDerivative, fastDerivative, slopeAt, shift, dxf, dxs]
  field_simp [hgap, hz]
  ring

private theorem mixed_fast_deriv {s f : ℝ} (hf : f ≠ 0) (hgap : xf f - xs s ≠ 0) :
    HasDerivAt (chord s) (fastDerivative s f) f := by
  have hs := ((dxf_deriv hf).sub (hasDerivAt_const f (16 : ℝ))).div
    ((dxf_deriv hf).sub (hasDerivAt_const f (xs s))) hgap
  have h := (hs.mul (hasDerivAt_const f (ys s))).add
    (((hasDerivAt_const f (1 : ℝ)).sub hs).mul (dyf_deriv hf))
  convert h using 1 <;> try rfl
  simp [fastDerivative, slopeAt, shift]
  field_simp [hgap]
  ring

private theorem chord_mid_higher :
    chord L L < chord (409/200) (409/200) ∧
    chord R R < chord (409/200) (409/200) := by
  norm_num [chord, shift, xs, xf, ys, yf, L, R, A, B, C, M, scale]

private theorem coords_on_window {z : ℝ} (hz : z ∈ Icc L R) :
    0 < xs z ∧ xs z < 1 ∧ 16 < xf z ∧ 0 < yf z ∧
      yf z < 1/10 ∧ 1/10 < ys z ∧ ys z < 1 := by
  obtain ⟨hA,hC,hB,_,hL⟩ := endpoint_constants
  obtain ⟨hxsL,hxsR,hxfL,hyfL,hysR⟩ := endpoint_coordinates
  have hLp : 0 < L := by linarith only [hL]
  have hzp : 0 < z := hLp.trans_le hz.1
  have hRp : 0 < R := hzp.trans_le hz.2
  have hzL : 1/z ≤ 1/L := one_div_le_one_div_of_le hLp hz.1
  have hzR : 1/R ≤ 1/z := one_div_le_one_div_of_le hzp hz.2
  have hz6 : L^6 ≤ z^6 := pow_le_pow_left₀ hLp.le hz.1 6
  have hi6 := one_div_le_one_div_of_le (pow_pos hLp 6) hz6
  have hxf : 16 < xf z := by
    unfold xf at hxfL ⊢
    linarith only [hxfL, hz6, hi6]
  have hyf : yf z < 1/10 := by
    unfold yf at hyfL ⊢
    have hb := mul_le_mul_of_nonneg_left hi6 hA.le
    rw [mul_one_div, mul_one_div] at hb
    linarith only [hyfL, hb]
  have hBL := mul_le_mul_of_nonpos_left hz.1 (by linarith only [hB] : B ≤ 0)
  have hBR := mul_le_mul_of_nonpos_left hz.2 (by linarith only [hB] : B ≤ 0)
  have hCL := mul_le_mul_of_nonneg_left hzL hC.le
  have hCR := mul_le_mul_of_nonneg_left hzR hC.le
  rw [mul_one_div, mul_one_div] at hCL hCR
  have hysL : ys L < 1 := by norm_num [ys, L, A, B, C, M, scale]
  have hySlo : 1/10 < ys z := by
    unfold ys at hysR ⊢
    linarith only [hysR, hBR, hCR]
  have hyShi : ys z < 1 := by
    unfold ys at hysL ⊢
    linarith only [hysL,hBL,hCL]
  unfold xs at hxsL hxsR
  exact ⟨by unfold xs; linarith only [hxsL,hz.1,hzL],
    by unfold xs; linarith only [hxsR,hz.2,hzR],
    hxf, div_pos hA (pow_pos hzp 6), hyf, hySlo, hyShi⟩

private theorem slow_derivative_neg {z : ℝ} (hz : z ∈ Icc L R) :
    slowDerivative z z < 0 := by
  obtain ⟨_,hxs,hxf,hyf,_,_,hys⟩ := coords_on_window hz
  obtain ⟨_,hC,hB,hCR,hL⟩ := endpoint_constants
  have hz1 : 1 < z := hL.trans_le hz.1
  have hzp : 0 < z := by linarith only [hz1]
  have hg : 0 < xf z - xs z := by linarith only [hxf,hxs]
  have hshift : 0 < shift z z := div_pos (sub_pos.mpr hxf) hg
  have hsl : -1 < slopeAt z z := by
    unfold slopeAt
    exact (lt_div_iff₀ hg).mpr (by linarith only [hxf,hxs,hyf,hys])
  have hsq : 1 < z^2 := by nlinarith only [hz1, sq_nonneg (z-1)]
  have hxlo : 0 < dxs z := by unfold dxs; positivity
  have hxhi : dxs z < 1 := by
    have hzL := (div_lt_iff₀ (by positivity : 0 < z^2)).mpr
      (show (1:ℝ) < (3/4)*z^2 by
        have hLsq : (2:ℝ)^2 ≤ z^2 := pow_le_pow_left₀ (by norm_num) (by
          have h := hz.1
          dsimp [L] at h
          linarith only [h]) 2
        nlinarith only [hLsq])
    unfold dxs
    linarith only [hzL]
  have hh : C/R^2 ≤ C/z^2 := by
    apply div_le_div_of_nonneg_left hC.le (pow_pos hzp 2)
      (pow_le_pow_left₀ hzp.le hz.2 2)
  have hylo : dys z < -1 := by unfold dys; linarith only [hh,hCR,hB]
  unfold slowDerivative
  apply mul_neg_of_pos_of_neg hshift
  have hmul := mul_lt_mul_of_pos_right hsl hxlo
  linarith only [hmul,hxhi,hylo]

private theorem interior_maximum :
    ∃ z ∈ Ioo L R, IsMaxOn (fun t => chord t t) (Icc L R) z ∧
      0 < fastDerivative z z := by
  have hh : L ≤ R := by norm_num [L,R]
  have hcont : ContinuousOn (fun t => chord t t) (Icc L R) := by
    intro t ht
    obtain ⟨_,hxs,hxf,_,_,_,_⟩ := coords_on_window ht
    have ht0 : t ≠ 0 := ne_of_gt ((by norm_num [L] : 0 < L).trans_le ht.1)
    exact ((diagonal_deriv ht0 (by linarith only [hxs,hxf])).continuousAt).continuousWithinAt
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hh) hcont
  have hmid : (409/200 : ℝ) ∈ Icc L R := by norm_num [L,R]
  have hmax' : chord (409/200) (409/200) ≤ chord z z := hmax hmid
  obtain ⟨hml,hmr⟩ := chord_mid_higher
  have hzl : L < z := lt_of_le_of_ne hz.1 (fun he => by rw [← he] at hmax'; linarith only [hmax',hml])
  have hzr : z < R := lt_of_le_of_ne hz.2 (fun he => by rw [he] at hmax'; linarith only [hmax',hmr])
  obtain ⟨_,hxs,hxf,_,_,_,_⟩ := coords_on_window hz
  have hz0 : z ≠ 0 := ne_of_gt ((by norm_num [L] : 0 < L).trans_le hz.1)
  have hloc := hmax.isLocalMax (Icc_mem_nhds hzl hzr)
  have hd := hloc.hasDerivAt_eq_zero (diagonal_deriv hz0 (by linarith only [hxs,hxf]))
  have hneg := slow_derivative_neg hz
  exact ⟨z, ⟨hzl,hzr⟩, hmax, by unfold diagonalDerivative at hd; linarith only [hd,hneg]⟩

private theorem root_chord_growth {z : ℝ} (hz : z ∈ Ioo L R)
    (hm : IsMaxOn (fun t => chord t t) (Icc L R) z) (hf : 0 < fastDerivative z z)
    {N : ℕ} (hN : 0 < N) :
    ∃ radius ε : ℝ, 0 < radius ∧ 0 < ε ∧ z + radius ≤ R ∧
      ∀ a ∈ Icc z (z + radius), ∀ b ∈ Icc z (z + radius), radius / (N : ℝ) ≤ b - a →
        chord z z + ε < chord a b := by
  have hz' : z ∈ Icc L R := Ioo_subset_Icc_self hz
  obtain ⟨_,hxS,hxF,_,_,_,_⟩ := coords_on_window hz'
  have hz0 : z ≠ 0 := ne_of_gt ((by norm_num [L] : 0 < L).trans_le hz'.1)
  have hgap : xf z - xs z ≠ 0 := by linarith only [hxS,hxF]
  have hcont : ContinuousAt (fun p : ℝ × ℝ => fastDerivative p.1 p.2) (z,z) := by
    unfold fastDerivative slopeAt shift yf xf xs ys dyf dxf
    fun_prop (disch := first | exact hz0 | exact hgap | exact pow_ne_zero _ hz0)
  let c := fastDerivative z z / 2
  have hc : 0 < c := by dsimp [c]; linarith only [hf]
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hcont c hc
  have hd := (hm.isLocalMax (Icc_mem_nhds hz.1 hz.2)).hasDerivAt_eq_zero
    (diagonal_deriv hz0 hgap)
  have hflat : HasDerivAt (fun t => chord t t) 0 z := hd ▸ diagonal_deriv hz0 hgap
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let η := c / (4 * (N : ℝ))
  have hη : 0 < η := div_pos hc (by positivity)
  have hbound := hflat.isLittleO.bound hη
  obtain ⟨σ,hσ,hslope⟩ := Metric.mem_nhds_iff.mp hbound
  let radius := min (δ/2) (min (σ/2) ((R-z)/2))
  have hr : 0 < radius := by
    dsimp [radius]
    exact lt_min (by linarith only [hδ]) (lt_min (by linarith only [hσ]) (by linarith only [hz.2]))

  have hrδ : radius < δ := (min_le_left _ _).trans_lt (by linarith only [hδ])
  have hrσ : radius < σ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (by linarith only [hσ])
  have hrR : z + radius ≤ R := by
    have hle : radius ≤ (R-z)/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hle,hz.2]
  let ε := η * radius
  refine ⟨radius, ε, hr, mul_pos hη hr, hrR, ?_⟩
  intro a ha b hb hsep
  have has : a ∈ Icc L R := ⟨hz.1.le.trans ha.1, ha.2.trans hrR⟩
  have hbs : b ∈ Icc L R := ⟨hz.1.le.trans hb.1, hb.2.trans hrR⟩
  have hab : a < b := by linarith only [hsep,div_pos hr hN']
  have hslowX := (coords_on_window has).2.1
  have hder (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (chord a) (fastDerivative a t) t := by
    have htw : t ∈ Icc L R := ⟨has.1.trans ht.1, ht.2.trans hbs.2⟩
    have ht0 : t ≠ 0 := ne_of_gt ((by norm_num [L] : 0 < L).trans_le htw.1)
    have hfastX := (coords_on_window htw).2.2.1
    exact mixed_fast_deriv ht0 (by linarith only [hslowX,hfastX])
  obtain ⟨t,ht,hs⟩ := exists_deriv_eq_slope (chord a) hab
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have hta : z ≤ t := ha.1.trans ht.1.le
  have htb : t ≤ z + radius := ht.2.le.trans hb.2
  have had : |a-z| ≤ radius := by rw [abs_of_nonneg (sub_nonneg.mpr ha.1)]; linarith only [ha.2]
  have htd : |t-z| ≤ radius := by rw [abs_of_nonneg (sub_nonneg.mpr hta)]; linarith only [htb]
  have hprod : dist (a,t) (z,z) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le had htd).trans_lt hrδ
  have hlt := hnear hprod
  change dist (fastDerivative a t) (fastDerivative z z) < c at hlt
  rw [Real.dist_eq, abs_lt] at hlt
  have hcfast : c < fastDerivative a t := by dsimp [c] at *; linarith only [hlt.1]
  rw [(hder t (Ioo_subset_Icc_self ht)).deriv] at hs
  have hincrease : c * (b-a) < chord a b - chord a a :=
    (lt_div_iff₀ (sub_pos.mpr hab)).mp (hs ▸ hcfast)
  have haball : a ∈ Metric.ball z σ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact had.trans_lt hrσ
  have hdif := hslope haball
  change ‖chord a a - chord z z - (a-z) • (0:ℝ)‖ ≤ η * ‖a-z‖ at hdif
  simp only [smul_zero, sub_zero, Real.norm_eq_abs] at hdif
  have hlow : -ε ≤ chord a a - chord z z := by
    have hbnd := (abs_le.mp hdif).1
    have hbnd' := mul_le_mul_of_nonneg_left had hη.le
    dsimp [ε]
    linarith only [hbnd,hbnd']
  have hgain : 4 * ε ≤ c * (b-a) := by
    have he : 4 * ε = c * (radius / (N : ℝ)) := by
      dsimp [ε,η]
      field_simp [hN'.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_left hsep hc.le
  linarith only [hincrease, hgain, hlow, mul_pos hη hr]

private theorem two_points_in_fiber {K N : ℕ} {z radius : ℝ} (hN : 0 < N) (hKN : K ≤ N) (hr : 0 < radius)
    (S : Fin K → Set ℝ) (hcover : Icc z (z + radius) ⊆ ⋃ i, S i) :
    ∃ i : Fin K, ∃ a ∈ S i, ∃ b ∈ S i,
      a ∈ Icc z (z + radius) ∧ b ∈ Icc z (z + radius) ∧ radius / (N : ℝ) ≤ b-a := by
  classical
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let d := radius / (N : ℝ)
  have hd : 0 < d := div_pos hr hN'
  have hNd : (N : ℝ) * d = radius := by dsimp [d]; field_simp [hN'.ne']
  let x (j : Fin (N+1)) := z + (j.val : ℝ) * d
  have hx (j : Fin (N+1)) : x j ∈ Icc z (z + radius) := by
    have hj : (j.val : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ j.isLt
    refine ⟨?_,?_⟩
    · dsimp [x]
      have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hd.le
      linarith only [hh]
    · dsimp [x]
      linarith only [mul_le_mul_of_nonneg_right hj hd.le,hNd]
  have hg (j : Fin (N+1)) : ∃ i : Fin K, x j ∈ S i := Set.mem_iUnion.mp (hcover (hx j))
  let f (j : Fin (N+1)) : Fin K := (hg j).choose
  have hf (j : Fin (N+1)) : x j ∈ S (f j) := (hg j).choose_spec
  obtain ⟨j,k,hjk,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using Nat.lt_succ_of_le hKN)
  have ordered (j k : Fin (N+1)) (hj : j < k) (hk : f j = f k) :
      ∃ i : Fin K, ∃ a ∈ S i, ∃ b ∈ S i,
        a ∈ Icc z (z + radius) ∧ b ∈ Icc z (z + radius) ∧ d ≤ b-a := by
    refine ⟨f j,x j,hf j,x k,hk ▸ hf k,hx j,hx k,?_⟩
    have hlt : j.val < k.val := hj
    have hc : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by
      exact_mod_cast hlt
    have hh := mul_le_mul_of_nonneg_right hc hd.le
    dsimp [x]
    nlinarith only [hh]
  exact (lt_or_gt_of_ne hjk).elim (fun h => ordered j k h heq)
    (fun h => ordered k j h heq.symm)

open D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull (pairingMap)
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation (pairing)
open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockCertificateRefutation
  (between_ray_and_chord impossible_weight dot_coordinates)

private def slowPoint (z : ℝ) : Fin 2 → ℝ := ![xs z, M * xs z + ys z]
private def fastPoint (z : ℝ) : Fin 2 → ℝ := ![xf z, M * xf z + yf z]
private def point (y : ℝ) : Fin 2 → ℝ := ![16, M * 16 + y]
private def triangle (z : ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ {0, slowPoint z, fastPoint z}
private def Separates (hull : ℝ → Set (Fin 2 → ℝ)) (y : ℝ) (U : Set ℝ) : Prop :=
  ∃ w : Fin 2 → ℝ, ∀ z ∈ U, ∀ x ∈ hull z, pairing w x < pairing w (point y)

private theorem shift_in_unit {a b : ℝ} (ha : a ∈ Icc L R) (hb : b ∈ Icc L R) :
    0 < shift a b ∧ shift a b < 1 := by
  have hs := (coords_on_window ha).2.1
  have hf := (coords_on_window hb).2.2.1
  have hd : 0 < xf b - xs a := by linarith
  exact ⟨div_pos (sub_pos.mpr hf) hd, (div_lt_one hd).mpr (by linarith)⟩

private theorem chord_gt_ray {z : ℝ} (hz : z ∈ Icc L R) : yf z < chord z z := by
  obtain ⟨_,_,_,_,hyF,hyS,_⟩ := coords_on_window hz
  have hp := (shift_in_unit hz hz).1
  unfold chord
  nlinarith only [mul_pos hp (hyF.trans hyS |> sub_pos.mpr)]

private theorem chord_point_below {a b y : ℝ} (ha : a ∈ Icc L R) (hb : b ∈ Icc L R)
    (hl : yf b ≤ y) (hu : y ≤ chord a b) :
    point y ∈ convexHull ℝ ({0, slowPoint a, fastPoint b} : Set (Fin 2 → ℝ)) := by
  have hs := (coords_on_window ha).2.1
  obtain ⟨_,_,hf,hyf,_,_,_⟩ := coords_on_window hb
  have hg : 0 < xf b - xs a := by linarith
  have hxf : 0 < xf b := by linarith
  apply between_ray_and_chord (by norm_num [point])
    (by simpa [slowPoint,point] using hs.trans (by norm_num : (1 : ℝ) < 16))
    (by simpa [fastPoint,point] using hf)
  · simp [point, fastPoint]
    have hq : (16 : ℝ) / xf b ≤ 1 := (div_le_one hxf).mpr hf.le
    have hq' := mul_le_mul_of_nonneg_right hq hyf.le
    have he : 16 / xf b * (M * xf b + yf b) = M * 16 + (16 / xf b) * yf b := by
      field_simp [hxf.ne']
    rw [he]
    linarith only [hl,hq']
  · simp [point, slowPoint, fastPoint]
    have he : (1 - (16 - xs a) / (xf b - xs a)) * (M * xs a + ys a) +
        (16 - xs a) / (xf b - xs a) * (M * xf b + yf b) = M * 16 + chord a b := by
      unfold chord shift
      field_simp [hg.ne']
      ring
    rw [he]
    linarith only [hu]

private theorem local_weight {z y : ℝ} (hz : z ∈ Icc L R) (hy : chord z z < y) :
    ∃ w : Fin 2 → ℝ, pairing w 0 < pairing w (point y) ∧
      pairing w (slowPoint z) < pairing w (point y) ∧
      pairing w (fastPoint z) < pairing w (point y) := by
  obtain ⟨_,hxs,hxf,hyFp,hyF,hyS,_⟩ := coords_on_window hz
  have hg : 0 < xf z - xs z := by linarith only [hxs,hxf]
  let m := slopeAt z z
  let w : Fin 2 → ℝ := ![-M-m,1]
  have hm : m < 0 := div_neg_of_neg_of_pos (sub_neg.mpr (hyF.trans hyS)) hg
  have hyP : 0 < y := hyFp.trans ((chord_gt_ray hz).trans hy)
  refine ⟨w,?_,?_,?_⟩
  · rw [dot_coordinates,dot_coordinates]
    simp [w,point]
    linarith only [hm,hyP]
  · rw [dot_coordinates,dot_coordinates]
    simp [w,point,slowPoint]
    have he : ys z + m*(16-xs z) = chord z z := by
      unfold m slopeAt chord shift
      field_simp [hg.ne']
      ring
    nlinarith only [he,hy]
  · rw [dot_coordinates,dot_coordinates]
    simp [w,point,fastPoint]
    have he : yf z + m*(16-xf z) = chord z z := by
      unfold m slopeAt chord shift
      field_simp [hg.ne']
      ring
    nlinarith only [he,hy]

private theorem strict_on_triangle {z : ℝ} {w r : Fin 2 → ℝ}
    (h0 : pairing w 0 < pairing w r)
    (hs : pairing w (slowPoint z) < pairing w r)
    (hf : pairing w (fastPoint z) < pairing w r) :
    ∀ x ∈ triangle z, pairing w x < pairing w r := by
  let U := {x | pairingMap w x < pairing w r}
  have hU : Convex ℝ U := convex_halfSpace_lt (pairingMap w).isLinear _
  have hV : ({0, slowPoint z, fastPoint z} : Set (Fin 2 → ℝ)) ⊆ U := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact h0
    · exact hs
    · exact hf
  exact convexHull_min hV hU

private theorem chord_avoids_triangles {y : ℝ} (hy : ∀ z ∈ Icc L R, chord z z < y) :
    ∀ z ∈ Icc L R, point y ∉ triangle z := by
  intro z hz hmem
  obtain ⟨w,h0,hs,hf⟩ := local_weight hz (hy z hz)
  exact (lt_irrefl _) (strict_on_triangle h0 hs hf _ hmem)

private def HasCover (hull : ℝ → Set (Fin 2 → ℝ)) (y : ℝ) (N : ℕ) : Prop :=
  ∃ a b : Fin N → ℝ, (∀ i, Icc (a i) (b i) ⊆ Icc L R ∧ Separates hull y (Icc (a i) (b i))) ∧
    Icc L R ⊆ ⋃ i, Icc (a i) (b i)

private theorem local_certificates {y z : ℝ} (hz : z ∈ Icc L R) (hy : chord z z < y) :
    ∃ r > 0, Separates triangle y (Icc (z-r) (z+r)) := by
  obtain ⟨w,h0,hs,hf⟩ := local_weight hz hy
  have hz0 : z ≠ 0 := ne_of_gt ((by norm_num [L] : 0 < L).trans_le hz.1)
  have hcs : ContinuousAt (fun t => pairing w (slowPoint t)) z := by
    simp [dot_coordinates, slowPoint, xs, ys]
    fun_prop (disch := exact hz0)
  have hcf : ContinuousAt (fun t => pairing w (fastPoint t)) z := by
    simp [dot_coordinates, fastPoint, xf, yf]
    fun_prop (disch := exact pow_ne_zero _ hz0)
  have hn := (hcs.eventually_lt continuousAt_const hs).and (hcf.eventually_lt continuousAt_const hf)
  obtain ⟨d,hd,hball⟩ := Metric.eventually_nhds_iff_ball.mp hn
  refine ⟨d/2, by positivity, w, ?_⟩
  intro t ht
  have htd : t ∈ Metric.ball z d := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith only [ht.1,ht.2,hd]
  exact strict_on_triangle h0 (hball t htd).1 (hball t htd).2

private theorem finite_certificate_cover {y : ℝ} (hy : ∀ z ∈ Icc L R, chord z z < y) :
    ∃ N : ℕ, HasCover triangle y N := by
  classical
  have hl : ∀ z : Icc L R, ∃ r > 0, Separates triangle y (Icc ((z : ℝ)-r) ((z : ℝ)+r)) :=
    fun z => local_certificates z.property (hy z z.property)
  choose radius hr hcert using hl
  let U (z : Icc L R) : Set ℝ := Metric.ball (z : ℝ) (radius z)
  have hcov : Icc L R ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, Metric.mem_ball_self (hr ⟨z,hz⟩)⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  let e := s.equivFin.symm
  let a (i : Fin s.card) := max L (((e i).val : ℝ) - radius (e i).val)
  let b (i : Fin s.card) := min R (((e i).val : ℝ) + radius (e i).val)
  refine ⟨s.card, a,b, ?_,?_⟩
  · intro i
    refine ⟨fun x hx => ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩, ?_⟩
    obtain ⟨w,hw⟩ := hcert (e i).val
    exact ⟨w,fun x hx => hw x ⟨(le_max_right _ _).trans hx.1,hx.2.trans (min_le_right _ _)⟩⟩
  · intro z hz
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hcs,hcz⟩ := mem_iUnion.mp hc
    let i := s.equivFin ⟨c,hcs⟩
    have he : (e i).val = c := congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨c,hcs⟩)
    have habs : |z - (c : ℝ)| < radius c := by simpa [U,Real.dist_eq] using hcz
    obtain ⟨hlo,hhi⟩ := abs_lt.mp habs
    refine mem_iUnion.mpr ⟨i,?_⟩
    change max L (((e i).val : ℝ) - radius (e i).val) ≤ z ∧
      z ≤ min R (((e i).val : ℝ) + radius (e i).val)
    rw [he]
    exact ⟨max_le hz.1 (by linarith only [hlo]),le_min hz.2 (by linarith only [hhi])⟩

private theorem no_cover_at_budget {K N : ℕ} (hN : 0 < N) (hKN : K ≤ N)
    {z radius ε : ℝ} (hz : z ∈ Ioo L R) (hr : 0 < radius) (he : 0 < ε)
    (hrR : z + radius ≤ R)
    (hg : ∀ a ∈ Icc z (z+radius), ∀ b ∈ Icc z (z+radius), radius / (N : ℝ) ≤ b-a →
      chord z z + ε < chord a b) :
    ¬ HasCover triangle (chord z z+ε) K := by
  intro h
  obtain ⟨l,r,hi,hcov⟩ := h
  have hlocal : Icc z (z+radius) ⊆ Icc L R :=
    fun _ ht => ⟨hz.1.le.trans ht.1,ht.2.trans hrR⟩
  obtain ⟨i,a,ha,b,hb,haw,hbw,hgap⟩ :=
    two_points_in_fiber hN hKN hr (fun j => Icc (l j) (r j)) (hlocal.trans hcov)
  have hhi := hg a haw b hbw hgap
  have ha' := hlocal haw
  have hb' := hlocal hbw
  have hz' := Ioo_subset_Icc_self hz
  obtain ⟨hA,_,_,_,hL⟩ := endpoint_constants
  have hp : 0 < z := (by linarith only [hL] : 0 < L).trans_le hz'.1
  have hdec : yf b ≤ yf z := by
    unfold yf
    exact div_le_div_of_nonneg_left hA.le (pow_pos hp 6) (pow_le_pow_left₀ hp.le hbw.1 6)
  have hlo : yf b ≤ chord z z + ε :=
    hdec.trans ((chord_gt_ray hz').le.trans (le_add_of_nonneg_right he.le))
  have hsel := chord_point_below ha' hb' hlo hhi.le
  obtain ⟨w,hw⟩ := (hi i).2
  apply impossible_weight hsel
  · exact hw a ha 0 (subset_convexHull ℝ _ (by simp))
  · exact hw a ha (slowPoint a) (subset_convexHull ℝ _ (by simp))
  · exact hw b hb (fastPoint b) (subset_convexHull ℝ _ (by simp))

private theorem all_counts :
    ∀ N : ℕ, 0 < N → ∃ y : ℝ, (∀ z ∈ Icc L R, point y ∉ triangle z) ∧
      (∃ K : ℕ, HasCover triangle y K) ∧ ∀ K ≤ N, ¬ HasCover triangle y K := by
  intro N hN
  obtain ⟨z,hz,hm,hf⟩ := interior_maximum
  obtain ⟨radius,ε,hr,he,hrR,hgrowth⟩ := root_chord_growth hz hm hf hN
  have hy : ∀ t ∈ Icc L R, chord t t < chord z z+ε := by
    intro t ht
    exact (show chord t t ≤ chord z z from hm ht).trans_lt (lt_add_of_pos_right _ he)
  exact ⟨chord z z+ε, chord_avoids_triangles hy,
    finite_certificate_cover hy,fun _ hKN => no_cover_at_budget hN hKN hz hr he hrR hgrowth⟩

private def responseCoordinate (n : ℕ) (z : ℝ) : ℝ := z^n/4 - 1/z^n

private def responseVertex (n : ℕ) (z : ℝ) : Fin 2 → ℝ :=
  ![responseCoordinate n z, responseCoordinate n (scale*z)]

private theorem slowPoint_eq_response (z : ℝ) (hz : z ≠ 0) :
    slowPoint z = responseVertex 1 z := by
  funext i
  fin_cases i
  · simp [slowPoint, responseVertex, responseCoordinate, xs]
  · simp [slowPoint, responseVertex, responseCoordinate, xs, ys]
    unfold B C
    field_simp [(by norm_num [scale] : scale ≠ 0), hz]
    ring

private theorem fastPoint_eq_response (z : ℝ) (hz : z ≠ 0) :
    fastPoint z = responseVertex 6 z := by
  funext i
  fin_cases i
  · simp [fastPoint, responseVertex, responseCoordinate, xf]
  · simp [fastPoint, responseVertex, responseCoordinate, xf, yf]
    unfold A M
    rw [mul_pow]
    field_simp [(by norm_num [scale] : scale ≠ 0), hz]
    ring

private def rateHull (z : ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ {0, responseVertex 1 z, responseVertex 6 z}

private theorem triangle_eq_rateHull {z : ℝ} (hz : z ∈ Icc L R) : triangle z = rateHull z := by
  have hz0 : z ≠ 0 := ne_of_gt ((by norm_num [L] : 0 < L).trans_le hz.1)
  simp [triangle, rateHull, slowPoint_eq_response z hz0, fastPoint_eq_response z hz0]

private theorem clockCover_iff {y : ℝ} {N : ℕ} :
    HasCover rateHull y N ↔ HasCover triangle y N := by
  constructor
  · rintro ⟨a,b,hi,hcov⟩
    refine ⟨a,b,fun i => ?_,hcov⟩
    obtain ⟨hs,w,hw⟩ := hi i
    exact ⟨hs,w,fun z hz => triangle_eq_rateHull (hs hz) ▸ hw z hz⟩
  · rintro ⟨a,b,hi,hcov⟩
    refine ⟨a,b,fun i => ?_,hcov⟩
    obtain ⟨hs,w,hw⟩ := hi i
    exact ⟨hs,w,fun z hz => triangle_eq_rateHull (hs hz) ▸ hw z hz⟩

/-- A uniform finite cap on the numbers of intervals needed for these point readouts. -/
public def claim : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ y : ℝ, (∀ z ∈ Icc L R, point y ∉ rateHull z) →
    (∃ K : ℕ, HasCover rateHull y K) → ∃ K ≤ N, HasCover rateHull y K

/-- No such cap exists, although the witness for each budget has a finite cover. -/
public theorem result : ¬ claim := by
  rintro ⟨N,hN,h⟩
  obtain ⟨y,hout,⟨K,hK⟩,hbad⟩ := all_counts N hN
  obtain ⟨J,hJ,hcover⟩ := h y
    (fun z hz => triangle_eq_rateHull hz ▸ hout z hz)
    ⟨K,clockCover_iff.mpr hK⟩
  exact hbad J hJ (clockCover_iff.mp hcover)


end

end D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover
