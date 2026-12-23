/- GID: D5/S3/Geometry/ProbabilityTransport/TwoActiveClockClearanceScaling
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/TwoActiveClockClearanceScaling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp clearance order for strict interval certificate counts in a two-rate clock model. -/

module

import all D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover
import all D5.S3.Geometry.ProbabilityTransport.TwoActiveClockCertificateRefutation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic contact of a moving chord and the resulting adaptive interval cover. -/

set_option autoImplicit false

namespace D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling

noncomputable section
open Real Set
open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover
  (A B C L R xs xf ys yf dxs dxf dys dyf shift chord diagonalDerivative
    dxs_deriv dxf_deriv dys_deriv dyf_deriv diagonal_deriv coords_on_window
    endpoint_constants slow_derivative_neg)

-- Second derivatives of the sheared slow and fast vertex coordinates.
private def ddxs (z : ℝ) : ℝ := -2/z^3
private def ddxf (z : ℝ) : ℝ := 30*z^4/4-42/z^8
private def ddys (z : ℝ) : ℝ := 2*C/z^3
private def ddyf (z : ℝ) : ℝ := 42*A/z^8

private theorem ddxs_deriv {z : ℝ} (hz : z ≠ 0) : HasDerivAt dxs (ddxs z) z := by
  have hp := (hasDerivAt_id z).pow 2
  have h := (hasDerivAt_const z (1/4 : ℝ)).add
    ((hasDerivAt_const z (1 : ℝ)).div hp (pow_ne_zero 2 hz))
  convert h using 1 <;> try rfl
  unfold ddxs
  simp
  field_simp [hz]

private theorem ddxf_deriv {z : ℝ} (hz : z ≠ 0) : HasDerivAt dxf (ddxf z) z := by
  have hp := (hasDerivAt_id z).pow 5
  have hq := (hasDerivAt_id z).pow 7
  have h := ((hp.const_mul 6).div_const 4).add
    ((hasDerivAt_const z (6 : ℝ)).div hq (pow_ne_zero 7 hz))
  convert h using 1 <;> try rfl
  unfold ddxf
  simp
  field_simp [hz]
  ring

private theorem ddys_deriv {z : ℝ} (hz : z ≠ 0) : HasDerivAt dys (ddys z) z := by
  have hp := (hasDerivAt_id z).pow 2
  have h := (hasDerivAt_const z B).sub
    ((hasDerivAt_const z C).div hp (pow_ne_zero 2 hz))
  convert h using 1 <;> try rfl
  unfold ddys
  simp
  field_simp [hz]

private theorem ddyf_deriv {z : ℝ} (hz : z ≠ 0) : HasDerivAt dyf (ddyf z) z := by
  have hp := (hasDerivAt_id z).pow 7
  have h := (hasDerivAt_const z (-6*A)).div hp (pow_ne_zero 7 hz)
  convert h using 1 <;> try rfl
  unfold ddyf
  simp
  field_simp [hz]
  ring

private def dshift (z : ℝ) : ℝ :=
  ((1-shift z z)*dxf z+shift z z*dxs z)/(xf z-xs z)

private def ddshift (z : ℝ) : ℝ :=
  ((1-shift z z)*ddxf z+shift z z*ddxs z+2*dshift z*(dxs z-dxf z))/(xf z-xs z)

private theorem dshift_deriv {z : ℝ} (hz : z ≠ 0) (hg : xf z-xs z ≠ 0) :
    HasDerivAt (fun t => shift t t) (dshift z) z := by
  have h := ((dxf_deriv hz).sub (hasDerivAt_const z (16 : ℝ))).div
    ((dxf_deriv hz).sub (dxs_deriv hz)) hg
  convert h using 1 <;> try rfl
  simp [dshift,shift]
  field_simp [hg]
  ring

private theorem ddshift_deriv {z : ℝ} (hz : z ≠ 0) (hg : xf z-xs z ≠ 0) :
    HasDerivAt dshift (ddshift z) z := by
  have hα := dshift_deriv hz hg
  have hβ := (hasDerivAt_const z (1 : ℝ)).sub hα
  have h := ((hβ.mul (ddxf_deriv hz)).add (hα.mul (ddxs_deriv hz))).div
    ((dxf_deriv hz).sub (dxs_deriv hz)) hg
  convert h using 1 <;> try rfl
  simp [ddshift, dshift]
  field_simp [hg]
  ring

private def ddDiagonal (z : ℝ) : ℝ :=
  ddshift z * (ys z-yf z) + 2*dshift z*(dys z-dyf z) +
    shift z z*ddys z +(1-shift z z)*ddyf z

private theorem diagonal_alt {z : ℝ} (hg : xf z-xs z ≠ 0) :
    diagonalDerivative z =
      dshift z*(ys z-yf z) + shift z z*dys z +(1-shift z z)*dyf z := by
  unfold diagonalDerivative dshift
  unfold D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.fastDerivative
    D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.slowDerivative
    D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.slopeAt
  field_simp [hg]
  ring

private theorem second_derivative {z : ℝ} (hz : z ≠ 0) (hg : xf z - xs z ≠ 0) :
    HasDerivAt diagonalDerivative (ddDiagonal z) z := by
  have ha := dshift_deriv hz hg
  have hb := (hasDerivAt_const z (1 : ℝ)).sub ha
  have h := (((ddshift_deriv hz hg).mul ((dys_deriv hz).sub (dyf_deriv hz))).add
    (ha.mul (ddys_deriv hz))).add (hb.mul (ddyf_deriv hz))
  have hh : HasDerivAt (fun t => dshift t*(ys t-yf t)+shift t t*dys t+(1-shift t t)*dyf t)
      (ddDiagonal z) z := by
    convert h using 1
    unfold ddDiagonal
    simp
    ring
  apply hh.congr_of_eventuallyEq
  have hcont : ContinuousAt (fun t => xf t - xs t) z :=
    (dxf_deriv hz).continuousAt.sub (dxs_deriv hz).continuousAt
  filter_upwards [hcont.eventually_ne hg] with t ht
  exact diagonal_alt ht

-- Rational bounds hold on the entire closed offset window.
private theorem second_derivative_bound {z : ℝ} (hz : z ∈ Icc L R) :
    ddDiagonal z < -2 := by
  obtain ⟨hxsp,hxs,hxf,hyfp,hyf,hys,_⟩ := coords_on_window hz
  obtain ⟨hA,hC,hB,hC_R,hL⟩ := endpoint_constants
  have hzp : 0 < z := (by linarith only [hL] : 0 < L).trans_le hz.1
  have hLp : 0 < L := by linarith only [hL]
  have hp (n : ℕ) : L^n ≤ z^n ∧ z^n ≤ R^n :=
    ⟨pow_le_pow_left₀ hLp.le hz.1 n,pow_le_pow_left₀ hzp.le hz.2 n⟩
  have hr (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : a / z^n ≤ a / L^n :=
    div_le_div_of_nonneg_left ha (pow_pos hLp n) (hp n).1
  have hg : 0 < xf z-xs z := by linarith only [hxs,hxf]
  have hxf19 : xf z < 19 := by
    have hu : R^6/4 < (19:ℝ) := by norm_num [R]
    unfold xf
    linarith only [hu, (hp 6).2, div_pos (show (0:ℝ)<1 by norm_num) (pow_pos hzp 6)]
  have hα : 0 < shift z z := div_pos (by linarith only [hxf]) hg
  have hα' : shift z z < 1/5 := by
    unfold shift
    apply (div_lt_iff₀ hg).mpr
    linarith only [hxf19,hxs]
  have hdxf : 49 < dxf z := by
    have hl : (49:ℝ) < 6*L^5/4 := by norm_num [L]
    unfold dxf
    linarith only [hl,(hp 5).1,div_pos (by norm_num : (0:ℝ)<6) (pow_pos hzp 7)]
  have hdxs : dxs z < 1 := by
    have hr' := hr 2 (show (0:ℝ) ≤ 1 by norm_num)
    have hh : (1/4:ℝ)+1/L^2 < 1 := by norm_num [L]
    unfold dxs
    linarith only [hr',hh]
  have hdxsp : 0 < dxs z := by unfold dxs; positivity
  have hd : 19/10 < dshift z := by
    unfold dshift
    apply (lt_div_iff₀ hg).mpr
    have h₁ := mul_lt_mul_of_pos_left hdxf (by linarith only [hα'] : 0 < 1-shift z z)
    have h₂ := mul_pos hα hdxsp
    linarith only [hxf19,hxsp,h₁,h₂,hα']
  have hddxf : ddxf z < 140 := by
    have hu : 30*R^4/4 < (140:ℝ) := by norm_num [R]
    unfold ddxf
    linarith only [hu, (hp 4).2, div_pos (by norm_num : (0:ℝ)<42) (pow_pos hzp 8)]
  have hddxs : ddxs z < 0 := div_neg_of_neg_of_pos (by norm_num) (pow_pos hzp 3)
  have hdd : ddshift z < 0 := by
    unfold ddshift
    apply div_neg_of_neg_of_pos _ hg
    have h₁ := mul_lt_mul_of_pos_left hddxf (by linarith only [hα'] : 0 < 1-shift z z)
    have h₂ := mul_neg_of_pos_of_neg hα hddxs
    have h₃ := mul_lt_mul_of_pos_left
      (by linarith only [hdxf,hdxs] : dxs z-dxf z < -48) (by linarith only [hd] : 0 < 2*dshift z)
    linarith only [hα,h₁,h₂,h₃,hd]
  have hdys : dys z < -1 := by
    have hCr : C/R^2 ≤ C/z^2 := div_le_div_of_nonneg_left hC.le (pow_pos hzp 2) (hp 2).2
    unfold dys
    linarith only [hB,hC_R,hCr]
  have hdyf : -1/5 < dyf z := by
    have h := hr 7 (by positivity : 0 ≤ 6*A)
    have hc : 6*A/L^7 < 1/5 := by norm_num [A,L,D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.M,
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.scale]
    calc
      -1/5 = -(1/5 : ℝ) := by norm_num
      _ < -(6*A/z^7) := neg_lt_neg (h.trans_lt hc)
      _ = dyf z := by unfold dyf; ring
  have hddys : ddys z < 1 := by
    have h := hr 3 (by positivity : 0 ≤ 2*C)
    have hc : 2*C/L^3 < 1 := by norm_num [C,L,D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.M,
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.scale]
    exact h.trans_lt hc
  have hddyf : ddyf z < 1 := by
    have h := hr 8 (by positivity : 0 ≤ 42*A)
    have hc : 42*A/L^8 < 1 := by norm_num [A,L,D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.M,
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.scale]
    exact h.trans_lt hc
  have h₁ := mul_neg_of_neg_of_pos hdd (sub_pos.mpr (hyf.trans hys))
  have h₂ := mul_lt_mul_of_pos_left
    (by linarith only [hdys,hdyf] : dys z-dyf z < -4/5) (by linarith only [hd] : 0 < 2*dshift z)
  have h₃ := mul_lt_mul_of_pos_left hddys hα
  have h₄ := mul_lt_mul_of_pos_left hddyf (by linarith only [hα'] : 0 < 1-shift z z)
  unfold ddDiagonal
  linarith only [h₁,h₂,h₃,h₄,hd]

private theorem gap_and_pos {z : ℝ} (hz : z ∈ Icc L R) : z ≠ 0 ∧ xf z - xs z ≠ 0 := by
  obtain ⟨_,hxs,hxf,_,_,_,_⟩ := coords_on_window hz
  exact ⟨ne_of_gt ((by norm_num [L] : 0 < L).trans_le hz.1),by linarith only [hxs,hxf]⟩

private theorem concave_stationary_max {f : ℝ → ℝ} {z t : ℝ}
    (hc : ConcaveOn ℝ (Icc L R) f) (hz : z ∈ Icc L R) (ht : t ∈ Icc L R)
    (hd : HasDerivAt f 0 z) : f t ≤ f z := by
  rcases lt_trichotomy t z with h | rfl | h
  · have hs := hc.le_slope_of_hasDerivAt ht hz h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h),zero_mul] at hs
    exact sub_nonneg.mp hs
  · exact le_rfl
  · have hs := hc.slope_le_of_hasDerivAt hz ht h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h),zero_mul] at hs
    exact sub_nonpos.mp hs

private theorem quadratic_contact {z : ℝ} (hz : z ∈ Ioo L R)
    (hm : IsMaxOn (fun t => chord t t) (Icc L R) z) :
    ∃ K > 0, ∀ t ∈ Icc L R, (t-z)^2 ≤ chord z z - chord t t ∧
      chord z z - chord t t ≤ K*(t-z)^2 := by
  let W := Icc L R
  have hz' : z ∈ W := Ioo_subset_Icc_self hz
  have h1 (t : ℝ) (ht : t ∈ W) :
      HasDerivAt (fun x => chord x x) (diagonalDerivative t) t :=
    diagonal_deriv (gap_and_pos ht).1 (gap_and_pos ht).2
  have h2 (t : ℝ) (ht : t ∈ W) :
      HasDerivAt diagonalDerivative (ddDiagonal t) t :=
    second_derivative (gap_and_pos ht).1 (gap_and_pos ht).2
  have h0 : diagonalDerivative z = 0 := (hm.isLocalMax
    (Icc_mem_nhds hz.1 hz.2)).hasDerivAt_eq_zero (h1 z hz')
  have hc2 : ContinuousOn ddDiagonal W := by
    intro t ht
    obtain ⟨hpos,hgap⟩ := gap_and_pos ht
    apply ContinuousAt.continuousWithinAt
    unfold ddDiagonal ddshift dshift shift ddxs ddxf ddys ddyf dxs dxf dys dyf xs xf ys yf
    fun_prop (disch := first | exact hpos | exact hgap | exact pow_ne_zero _ hpos)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨z,hz'⟩ hc2
  let K := -ddDiagonal s / 2
  have hK : 0 < K := by dsimp [K]; linarith only [second_derivative_bound hs]
  have hkk (t : ℝ) (ht : t ∈ W) : 0 ≤ ddDiagonal t + 2*K := by
    have hmin' : ddDiagonal s ≤ ddDiagonal t := hmin ht
    dsimp [K]
    linarith only [hmin']
  have hquad (k t : ℝ) : HasDerivAt (fun x => k*(x-z)^2) (2*k*(t-z)) t := by
    convert (((hasDerivAt_id t).sub_const z).pow 2).const_mul k using 1 <;> try rfl
    simp
    ring
  have hquad' (k t : ℝ) : HasDerivAt (fun x => 2*k*(x-z)) (2*k) t := by
    simpa using ((hasDerivAt_id t).sub_const z).const_mul (2*k)
  let F (k t : ℝ) := chord t t + k*(t-z)^2
  have hF (k t : ℝ) (ht : t ∈ W) :
      HasDerivAt (F k) (diagonalDerivative t+2*k*(t-z)) t :=
    (h1 t ht).add (hquad k t)
  have hF' (k t : ℝ) (ht : t ∈ W) :
      HasDerivAt (fun x => diagonalDerivative x+2*k*(x-z)) (ddDiagonal t+2*k) t :=
    (h2 t ht).add (hquad' k t)
  have hf (k : ℝ) : ContinuousOn (F k) W :=
    fun t ht => (hF k t ht).continuousAt.continuousWithinAt
  have hFzero (k : ℝ) : HasDerivAt (F k) 0 z := by
    simpa [h0] using hF k z hz'
  have hcap : ConcaveOn ℝ W (F 1) := concaveOn_of_hasDerivWithinAt2_nonpos
    (convex_Icc L R) (hf 1)
    (fun t ht => (hF 1 t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (hF' 1 t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => by linarith only [second_derivative_bound (interior_subset ht)])
  have hfloor : ConvexOn ℝ W (F K) := convexOn_of_hasDerivWithinAt2_nonneg
    (convex_Icc L R) (hf K)
    (fun t ht => (hF K t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (hF' K t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hkk t (interior_subset ht))
  refine ⟨K,hK,fun t ht => ?_⟩
  have hlo := concave_stationary_max hcap hz' ht (hFzero 1)
  have hup := concave_stationary_max hfloor.neg hz' ht
    (by simpa using (hFzero K).neg)
  dsimp [F] at hlo hup
  constructor <;> nlinarith only [hlo,hup]

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover
  (HasCover triangle point slowPoint fastPoint fastDerivative mixed_fast_deriv
    interior_maximum two_points_in_fiber chord_gt_ray chord_point_below finite_certificate_cover)
open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockCertificateRefutation (impossible_weight)

private theorem fast_derivative_continuous {s t : ℝ} (hs : s ∈ Icc L R) (ht : t ∈ Icc L R) :
    ContinuousAt (fun p : ℝ × ℝ => fastDerivative p.1 p.2) (s,t) := by
  have hs0 := (gap_and_pos hs).1
  have ht0 := (gap_and_pos ht).1
  have hgap : xf t-xs s ≠ 0 := by
    linarith only [(coords_on_window hs).2.1,(coords_on_window ht).2.2.1]
  unfold fastDerivative D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.slopeAt shift
    yf xf xs ys dyf dxf
  fun_prop (disch := first | exact hs0 | exact ht0 | exact hgap | exact pow_ne_zero _ ht0)

private theorem mixed_mean_value {s a b : ℝ} (hs : s ∈ Icc L R)
    (ha : a ∈ Icc L R) (hb : b ∈ Icc L R) (hab : a < b) :
    ∃ t ∈ Ioo a b, fastDerivative s t = (chord s b-chord s a)/(b-a) := by
  have hder (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (chord s) (fastDerivative s t) t := by
    have htw : t ∈ Icc L R := ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
    have ht0 := (gap_and_pos htw).1
    exact mixed_fast_deriv ht0 (by
      linarith only [(coords_on_window hs).2.1,(coords_on_window htw).2.2.1])
  obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope (chord s) hab
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(hder t (Ioo_subset_Icc_self ht)).deriv] at h
  exact ⟨t,ht,h⟩

private theorem fast_grows_near_maximum {z : ℝ} (hz : z ∈ Ioo L R)
    (hf : 0 < fastDerivative z z) :
    ∃ c > 0, ∃ r > 0, z+r ≤ R ∧
      ∀ a ∈ Icc z (z+r), ∀ b ∈ Icc z (z+r), a < b →
        c*(b-a) < chord a b-chord a a := by
  have hz' : z ∈ Icc L R := Ioo_subset_Icc_self hz
  let c := fastDerivative z z / 2
  have hc : 0 < c := by dsimp [c]; linarith only [hf]
  obtain ⟨δ,hδ,hN⟩ := Metric.continuousAt_iff.mp
    (fast_derivative_continuous hz' hz') c hc
  let r := min (δ/2) ((R-z)/2)
  have hr : 0 < r := lt_min (by linarith only [hδ]) (by linarith only [hz.2])
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith only [hδ])
  have hrR : z+r ≤ R := by
    have hr' : r ≤ (R-z)/2 := min_le_right _ _
    linarith only [hr',hz.2]
  refine ⟨c,hc,r,hr,hrR,?_⟩
  intro a ha b hb hab
  have has : a ∈ Icc L R := ⟨hz.1.le.trans ha.1,ha.2.trans hrR⟩
  have hbs : b ∈ Icc L R := ⟨hz.1.le.trans hb.1,hb.2.trans hrR⟩
  obtain ⟨t,ht,hs⟩ := mixed_mean_value has has hbs hab
  have hta : z ≤ t := ha.1.trans ht.1.le
  have htb : t ≤ z+r := ht.2.le.trans hb.2
  have ha' : |a-z| ≤ r := by rw [abs_of_nonneg (sub_nonneg.mpr ha.1)]; linarith only [ha.2]
  have ht' : |t-z| ≤ r := by rw [abs_of_nonneg (sub_nonneg.mpr hta)]; linarith only [htb]
  have hd : dist (a,t) (z,z) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact (max_le ha' ht').trans_lt hrδ
  have hn := hN hd
  change dist (fastDerivative a t) (fastDerivative z z) < c at hn
  rw [Real.dist_eq,abs_lt] at hn
  have hfast : c < fastDerivative a t := by dsimp [c] at *; linarith only [hn.1]
  rwa [hs,lt_div_iff₀ (sub_pos.mpr hab)] at hfast

-- Two points in one interval force a mixed chord above the observation.
private theorem lower_count {z : ℝ} (hz : z ∈ Ioo L R)
    (hm : IsMaxOn (fun x => chord x x) (Icc L R) z) (hf : 0 < fastDerivative z z) :
    ∃ c > 0, ∃ ε₀ > 0,
      ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ N : ℕ, HasCover triangle (chord z z+ε) N →
        c/√ε ≤ (N : ℝ) := by
  obtain ⟨K,hK,hquad⟩ := quadratic_contact hz hm
  obtain ⟨mixedRate,hmixedRate,r,hr,hrR,hgain⟩ := fast_grows_near_maximum hz hf
  have hsqrtK : 0 < √K := Real.sqrt_pos.mpr hK
  refine ⟨mixedRate/(2*√K),by positivity,K*r^2,by positivity,?_⟩
  intro ε hε N hcov
  have hεp := hε.1
  have hS : 0 < √ε := Real.sqrt_pos.mpr hεp
  let d := √ε / √K
  have hd : 0 < d := div_pos hS hsqrtK
  have hdsq : K*d^2 = ε := by
    dsimp [d]
    rw [div_pow,Real.sq_sqrt hK.le,Real.sq_sqrt hεp.le]
    field_simp [hK.ne']
  have hdr : d < r := by
    have hεr : ε < K*r^2 := hε.2
    rw [← hdsq] at hεr
    have hsq := lt_of_mul_lt_mul_left hεr hK.le
    nlinarith only [hsq, hd, hr]
  obtain ⟨l,u,hi,hcover⟩ := hcov
  have hz' : z ∈ Icc L R := Ioo_subset_Icc_self hz
  obtain ⟨j,_⟩ := mem_iUnion.mp (hcover hz')
  have hN : 0 < N := Nat.zero_lt_of_lt j.isLt
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  by_contra hn
  have hn' : (N:ℝ) < (mixedRate/(2*√K))/√ε := lt_of_not_ge hn
  have hnε : (N:ℝ)*(2*ε) < mixedRate*d := by
    have hh := (lt_div_iff₀ hS).mp hn'
    have hh' := (lt_div_iff₀ (by positivity : 0 < 2*√K)).mp hh
    have hh'' := mul_lt_mul_of_pos_right hh' hS
    have hs : (√ε)^2 = ε := Real.sq_sqrt hεp.le
    dsimp [d]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hsqrtK).mpr
    calc
      (N:ℝ)*(2*ε)*√K = (N:ℝ)*√ε*(2*√K)*√ε := by
        calc
          _ = (N:ℝ)*(2*(√ε)^2)*√K := by rw [hs]
          _ = _ := by ring
      _ < _ := hh''
  have hsub : Icc z (z+d) ⊆ Icc L R :=
    fun _ hx => ⟨hz.1.le.trans hx.1,hx.2.trans ((by linarith only [hdr] : z+d≤z+r).trans hrR)⟩
  obtain ⟨i,a,ha,b,hb,haw,hbw,hsep⟩ :=
    two_points_in_fiber hN le_rfl hd (fun i => Icc (l i) (u i)) (hsub.trans hcover)
  have hab : a < b := by linarith only [hsep,div_pos hd hN']
  have hwide : Icc z (z+d) ⊆ Icc z (z+r) := Icc_subset_Icc_right (by linarith only [hdr])
  have hincr := hgain a (hwide haw) b (hwide hbw) hab
  have h2ε : 2*ε < mixedRate*(b-a) := by
    have hlt : 2*ε < mixedRate*(d/(N:ℝ)) := by
      rw [← mul_div_assoc]
      apply (lt_div_iff₀ hN').mpr
      nlinarith only [hnε]
    exact hlt.trans_le (mul_le_mul_of_nonneg_left hsep hmixedRate.le)
  have hlow := (hquad a (hsub haw)).2
  have ha2 : (a-z)^2 ≤ d^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr haw.1) (by linarith only [haw.2])
  have hlow' := mul_le_mul_of_nonneg_left ha2 hK.le
  have hh : chord z z+ε < chord a b := by
    linarith only [hincr,h2ε,hlow,hlow',hdsq]
  obtain ⟨hA,_,_,_,hL⟩ := endpoint_constants
  have hp : 0 < z := (by linarith only [hL] : 0 < L).trans_le hz'.1
  have hdec : yf b ≤ yf z := by
    unfold yf
    exact div_le_div_of_nonneg_left hA.le (pow_pos hp 6) (pow_le_pow_left₀ hp.le hbw.1 6)
  have hlo : yf b ≤ chord z z+ε :=
    hdec.trans ((chord_gt_ray hz').le.trans (le_add_of_nonneg_right hεp.le))
  have hmix := chord_point_below (hsub haw) (hsub hbw) hlo hh.le
  obtain ⟨w,hw⟩ := (hi i).2
  apply impossible_weight hmix
  · exact hw a ha 0 (subset_convexHull ℝ _ (by simp))
  · exact hw a ha (slowPoint a) (subset_convexHull ℝ _ (by simp))
  · exact hw b hb (fastPoint b) (subset_convexHull ℝ _ (by simp))

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover (Separates strict_on_triangle)
open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockCertificateRefutation (dot_coordinates)
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation (pairing)

private theorem global_mixed_bound :
    ∃ Bmax ≥ (1 : ℝ), ∀ s ∈ Icc L R, ∀ a ∈ Icc L R, ∀ b ∈ Icc L R,
      |chord s b-chord s a| ≤ Bmax*|b-a| := by
  let W := Icc L R
  have hne : W.Nonempty := nonempty_Icc.mpr (by norm_num [L,R])
  have hcont : ContinuousOn (fun p : ℝ × ℝ => |fastDerivative p.1 p.2|) (W ×ˢ W) := by
    intro p hp
    exact (fast_derivative_continuous hp.1 hp.2).abs.continuousWithinAt
  obtain ⟨m,hm,hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn (hne.prod hne) hcont
  let Bmax := max 1 |fastDerivative m.1 m.2|
  have hB : 1 ≤ Bmax := le_max_left _ _
  refine ⟨Bmax,hB,?_⟩
  intro s hs a ha b hb
  have ordered {x y : ℝ} (hx : x ∈ W) (hy : y ∈ W) (hxy : x < y) :
      |chord s y-chord s x| ≤ Bmax*|y-x| := by
    obtain ⟨t,ht,he⟩ := mixed_mean_value hs hx hy hxy
    have htw : t ∈ W := ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩
    have hp : (s,t) ∈ W ×ˢ W := ⟨hs,htw⟩
    have hm' : |fastDerivative s t| ≤ |fastDerivative m.1 m.2| :=
      hmax (a := (s,t)) hp
    have he' := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he
    rw [← he',abs_mul]
    exact mul_le_mul_of_nonneg_right (hm'.trans (le_max_right _ _)) (abs_nonneg _)
  rcases lt_trichotomy a b with h | rfl | h
  · exact ordered ha hb h
  · simp
  · rw [abs_sub_comm (chord s b),abs_sub_comm b]
    exact ordered hb ha h

private theorem separate_small_interval {a b y : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc L R)
    (hy : 0 < y) (hfast : ∀ z ∈ Icc a b, yf z < y)
    (hchord : ∀ s ∈ Icc a b, ∀ f ∈ Icc a b, chord s f < y) :
    Separates triangle y (Icc a b) := by
  let lower (z : ℝ) := (yf z-y)/(xf z-16)
  let upper (z : ℝ) := (y-ys z)/(16-xs z)
  have hpos (z : ℝ) (hz : z ∈ Icc a b) : 0 < xf z-16 ∧ 0 < 16-xs z := by
    obtain ⟨_,hs,hf,_,_,_,_⟩ := coords_on_window (hsub hz)
    exact ⟨sub_pos.mpr hf,by linarith only [hs]⟩
  have hclo : ContinuousOn lower (Icc a b) := by
    intro z hz
    have hz0 := (gap_and_pos (hsub hz)).1
    have hd := (hpos z hz).1.ne'
    apply ContinuousAt.continuousWithinAt
    unfold lower yf xf
    fun_prop (disch := first | exact hz0 | exact pow_ne_zero _ hz0 | exact hd)
  have hchi : ContinuousOn upper (Icc a b) := by
    intro z hz
    have hz0 := (gap_and_pos (hsub hz)).1
    have hd := (hpos z hz).2.ne'
    apply ContinuousAt.continuousWithinAt
    unfold upper xs ys
    fun_prop (disch := first | exact hz0 | exact hd)
  obtain ⟨f,hf,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hclo
  obtain ⟨s,hs,hn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hchi
  have hlo : lower f < 0 := div_neg_of_neg_of_pos (sub_neg.mpr (hfast f hf)) (hpos f hf).1
  have hhi : lower f < upper s := by
    have hh := hchord s hs f hf
    have hg : 0 < xf f-xs s := by linarith only [(hpos f hf).1,(hpos s hs).2]
    have he : chord s f * (xf f-xs s) =
        (xf f-16)*ys s+(16-xs s)*yf f := by
      unfold chord shift
      field_simp [hg.ne']
      ring
    have hh' := mul_lt_mul_of_pos_right hh hg
    rw [he] at hh'
    unfold lower upper
    exact (div_lt_div_iff₀ (hpos f hf).1 (hpos s hs).2).mpr (by nlinarith only [hh'])
  let m := (lower f + min 0 (upper s))/2
  have hml : lower f < m := by dsimp [m]; linarith only [lt_min hlo hhi]
  have hmu : m < min 0 (upper s) := by dsimp [m]; linarith only [lt_min hlo hhi]
  let M := D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.M
  let w : Fin 2 → ℝ := ![-M-m,1]
  refine ⟨w,fun z hz => ?_⟩
  have hl : lower z < m := (show lower z ≤ lower f from hm hz).trans_lt hml
  have hu : m < upper z := (hmu.trans_le (min_le_right _ _)).trans_le (hn hz)
  have hzero : m < 0 := hmu.trans_le (min_le_left _ _)
  apply strict_on_triangle
  · rw [dot_coordinates,dot_coordinates]
    simp [w,point]
    dsimp [M]
    linarith only [hzero,hy]
  · have hs' : m*(16-xs z) < y-ys z := (lt_div_iff₀ (hpos z hz).2).mp hu
    rw [dot_coordinates,dot_coordinates]
    simp [w,slowPoint,point]
    dsimp [M]
    nlinarith only [hs']
  · have hf' : yf z-y < m*(xf z-16) := (div_lt_iff₀ (hpos z hz).1).mp hl
    rw [dot_coordinates,dot_coordinates]
    simp [w,fastPoint,point]
    dsimp [M]
    nlinarith only [hf']

-- Its derivative is the reciprocal of the clearance plus squared displacement.
private def arcCoordinate (ε z t : ℝ) : ℝ := arctan ((t-z)/√ε)/√ε

private theorem arc_derivative {ε : ℝ} (hε : 0 < ε) (z t : ℝ) :
    HasDerivAt (arcCoordinate ε z) (1/(ε+(t-z)^2)) t := by
  have hs : 0 < √ε := Real.sqrt_pos.mpr hε
  have h := ((hasDerivAt_arctan ((t-z)/√ε)).comp t
    (((hasDerivAt_id t).sub_const z).div_const (√ε))).div_const (√ε)
  convert h using 1 <;> try rfl
  simp
  have hx : (√ε)^2 = ε := Real.sq_sqrt hε.le
  have hsum : 0 < ε + (t-z)^2 := by positivity
  have hnon : 0 < 1 + ((t-z)/√ε)^2 := by positivity
  field_simp [hs.ne',hsum.ne',hnon.ne']
  simp [hx]

private theorem arc_strictMono {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    StrictMono (arcCoordinate ε z) := by
  have hs : 0 < √ε := Real.sqrt_pos.mpr hε
  intro a b hab
  unfold arcCoordinate
  exact div_lt_div_of_pos_right (arctan_strictMono
    (div_lt_div_of_pos_right (sub_lt_sub_right hab z) hs)) hs

private theorem arc_width {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    arcCoordinate ε z R - arcCoordinate ε z L < π/√ε := by
  unfold arcCoordinate
  rw [← sub_div]
  exact div_lt_div_of_pos_right (by
    linarith only [arctan_lt_pi_div_two ((R-z)/√ε),neg_pi_div_two_lt_arctan ((L-z)/√ε)])
    (Real.sqrt_pos.mpr hε)

private theorem short_arc_implies_short_interval {ε z a b s Bmax : ℝ} (hε : 0 < ε)
    (hz : z ∈ Icc L R) (hB : 1 ≤ Bmax) (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc L R) (hs : s ∈ Icc a b)
    (harc : arcCoordinate ε z b-arcCoordinate ε z a ≤ 1/(4*Bmax)) :
    Bmax*(b-a) < ε+(s-z)^2 := by
  have hBp : 0 < Bmax := by linarith only [hB]
  have hsp : 0 < ε+(s-z)^2 := by positivity
  rcases hab.eq_or_lt with rfl | hablt
  · simpa using hsp
  have hgb (x : ℝ) := arc_derivative hε z x
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (arcCoordinate ε z) hablt
    (fun t _ => (hgb t).continuousAt.continuousWithinAt)
    (fun t _ => (hgb t).differentiableAt.differentiableWithinAt)
  rw [(hgb x).deriv] at he
  have hxp : 0 < ε+(x-z)^2 := by positivity
  have hrel : (b-a) = (arcCoordinate ε z b-arcCoordinate ε z a)*(ε+(x-z)^2) := by
    have hh := (div_eq_div_iff hxp.ne' (sub_ne_zero.mpr hablt.ne')).mp he
    linarith only [hh]
  have hxs : |x-s| ≤ b-a := by
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hs.1,hs.2]
  have hxw := hsub (Ioo_subset_Icc_self hx)
  have hsw := hsub hs
  have hS : (2:ℝ)*(R-L) ≤ 1 := by norm_num [L,R]
  have hxz : |x+s-2*z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hxw.1,hxw.2,hsw.1,hsw.2,hz.1,hz.2,hS]
  have hdiff : ε+(x-z)^2 ≤ ε+(s-z)^2 + (b-a) := by
    have hh := mul_le_mul hxs hxz (abs_nonneg _) (sub_nonneg.mpr hab)
    have hi : (x-z)^2-(s-z)^2 = (x-s)*(x+s-2*z) := by ring
    rw [← abs_mul,← hi] at hh
    linarith only [(abs_le.mp hh).2]
  have hfour : 4*(Bmax*(b-a)) ≤ ε+(s-z)^2+(b-a) := by
    have hh := mul_le_mul_of_nonneg_right harc hxp.le
    rw [← hrel] at hh
    have hp : 0 < 4*Bmax := by positivity
    have hh' := mul_le_mul_of_nonneg_left hh hp.le
    have hx' : 4*Bmax * (1/(4*Bmax)*(ε+(x-z)^2)) = ε+(x-z)^2 := by
      field_simp [hBp.ne']
    rw [hx'] at hh'
    linarith only [hh',hdiff]
  have hb := mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hab)
  nlinarith only [hfour,hb,hsp]

private theorem equal_parameter_partition {F : ℝ → ℝ} {δ : ℝ}
    (hF : StrictMono F) (hc : ContinuousOn F (Icc L R)) (hδ : 0 < δ) :
    ∃ N : ℕ, ((N : ℝ) < (F R-F L)/δ+1) ∧
      ∃ a b : Fin N → ℝ,
        (∀ i, a i ≤ b i ∧ Icc (a i) (b i) ⊆ Icc L R ∧ F (b i)-F (a i) ≤ δ) ∧
        Icc L R ⊆ ⋃ i, Icc (a i) (b i) := by
  have hLR : L < R := by norm_num [L,R]
  let width := F R - F L
  have hw : 0 < width := sub_pos.mpr (hF hLR)
  let N := ⌈width/δ⌉₊
  have hN : 0 < N := Nat.one_le_ceil_iff.mpr (div_pos hw hδ)
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hn : width/δ ≤ (N:ℝ) := Nat.le_ceil _
  have hNbound : (N:ℝ) < width/δ+1 := Nat.ceil_lt_add_one (div_nonneg hw.le hδ.le)
  let step := width/(N:ℝ)
  have hs : 0 < step := div_pos hw hN'
  have hsδ : step ≤ δ := by
    dsimp [step]
    exact (div_le_iff₀ hN').mpr (by
      have h := (div_le_iff₀ hδ).mp hn
      rwa [mul_comm] at h)
  have hns : (N:ℝ)*step = width := by dsimp [step]; field_simp [hN'.ne']
  let grid (i : Fin (N+1)) : ℝ := F L+(i.val:ℝ)*step
  have hgrid (i : Fin (N+1)) : grid i ∈ Icc (F L) (F R) := by
    have hi : (i.val:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hs.le
    have hu := mul_le_mul_of_nonneg_right hi hs.le
    dsimp [grid]
    exact ⟨by linarith only [hp],by dsimp [width] at hns; linarith only [hu,hns]⟩
  have hinv (i : Fin (N+1)) : ∃ t ∈ Icc L R, F t = grid i := by
    exact intermediate_value_Icc hLR.le hc (hgrid i)
  choose u hu huv using hinv
  let a (i : Fin N) := u i.castSucc
  let b (i : Fin N) := u i.succ
  have hfa (i : Fin N) : F (a i) = F L+(i.val:ℝ)*step := huv i.castSucc
  have hfb (i : Fin N) : F (b i) = F L+((i.val:ℝ)+1)*step := by
    simpa [b,grid] using huv i.succ
  refine ⟨N,hNbound,a,b, ?_,?_⟩
  · intro i
    have hh : F (a i) ≤ F (b i) := by rw [hfa,hfb]; linarith only [hs]
    refine ⟨hF.le_iff_le.mp hh,fun t ht => ?_,?_⟩
    · exact ⟨(hu i.castSucc).1.trans ht.1,ht.2.trans (hu i.succ).2⟩
    · rw [hfa,hfb]
      linarith only [hsδ]
  · intro t ht
    let p := (F t-F L)/step
    have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr (hF.monotone ht.1)) hs.le
    have hpn : p ≤ (N:ℝ) := by
      dsimp [p]
      apply (div_le_iff₀ hs).mpr
      rw [hns]
      exact sub_le_sub_right (hF.monotone ht.2) _
    let j := min ⌊p⌋₊ (N-1)
    have hj : j < N := (min_le_right _ _).trans_lt (by omega)
    let i : Fin N := ⟨j,hj⟩
    have hlo : (j:ℝ) ≤ p := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hp)
    have hhi : p ≤ (j:ℝ)+1 := by
      rcases le_total ⌊p⌋₊ (N-1) with h | h
      · simpa [j,min_eq_left h] using (Nat.lt_floor_add_one p).le
      · have he : (j:ℝ)+1=(N:ℝ) := by
          have hh : j+1=N := by dsimp [j]; rw [min_eq_right h]; omega
          exact_mod_cast hh
        exact he ▸ hpn
    refine mem_iUnion.mpr ⟨i,?_⟩
    have hhlo := (le_div_iff₀ hs).mp hlo
    have hhhi := (div_le_iff₀ hs).mp hhi
    exact ⟨hF.le_iff_le.mp (by rw [hfa]; change F L+(j:ℝ)*step ≤ F t; linarith only [hhlo]),
      hF.le_iff_le.mp (by rw [hfb]; change F t ≤ F L+((j:ℝ)+1)*step; linarith only [hhhi])⟩

-- Equal steps in the arctangent coordinate give a finite strict cover.
private theorem upper_count {z : ℝ} (hz : z ∈ Ioo L R)
    (hm : IsMaxOn (fun x => chord x x) (Icc L R) z) :
    ∃ Cmax > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ N : ℕ,
      (N : ℝ) ≤ Cmax/√ε ∧ HasCover triangle (chord z z+ε) N := by
  obtain ⟨_,_,hquad⟩ := quadratic_contact hz hm
  obtain ⟨Bmax,hBp,hB⟩ := global_mixed_bound
  have hBpos : 0 < Bmax := by linarith only [hBp]
  refine ⟨4*Bmax*π+1,by positivity,?_⟩
  intro ε hε
  have hεp := hε.1
  have hs : 0 < √ε := Real.sqrt_pos.mpr hεp
  have hsl : √ε ≤ 1 := by
    have hh := Real.sqrt_le_sqrt hε.2
    simpa using hh
  let F := arcCoordinate ε z
  let δ := 1/(4*Bmax)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN,a,b,hi,hcov⟩ := equal_parameter_partition (arc_strictMono hεp z)
    (fun t _ => (arc_derivative hεp z t).continuousAt.continuousWithinAt) hδ
  have hcount : (N:ℝ) ≤ (4*Bmax*π+1)/√ε := by
    have hπ := arc_width hεp z
    have hπ' := (lt_div_iff₀ hs).mp hπ
    have hn := mul_lt_mul_of_pos_right hN hs
    have hr : (F R-F L)/δ = 4*Bmax*(F R-F L) := by
      dsimp only [δ]
      rw [div_div_eq_mul_div,div_one]
      ring
    rw [hr] at hn
    have hprod := mul_lt_mul_of_pos_left hπ' (by positivity : 0 < 4*Bmax)
    apply (le_div_iff₀ hs).mpr
    dsimp [F] at hn
    nlinarith only [hn,hprod,hsl]
  have hFLo : 0 < yf L := by
    obtain ⟨hA,_,_,_,hL⟩ := endpoint_constants
    exact div_pos hA (pow_pos (by linarith only [hL]) 6)
  have hL : L ∈ Icc L R := ⟨le_rfl,by norm_num [L,R]⟩
  have hLq : yf L < chord z z := (chord_gt_ray hL).trans_le (hm hL)
  have hy : 0 < chord z z+ε := by linarith only [hFLo,hLq,hεp]
  have hFYoung (t : ℝ) (ht : t ∈ Icc L R) : yf t < chord z z+ε := by
    obtain ⟨hA,_,_,_,hLp⟩ := endpoint_constants
    have hLp' : 0 < L := by linarith only [hLp]
    have hdec : yf t ≤ yf L :=
      div_le_div_of_nonneg_left hA.le (pow_pos hLp' 6)
        (pow_le_pow_left₀ hLp'.le ht.1 6)
    exact hdec.trans_lt (hLq.trans (lt_add_of_pos_right _ hεp))
  refine ⟨N,hcount,a,b,fun i => ?_,hcov⟩
  obtain ⟨hab,hsub,harc⟩ := hi i
  refine ⟨hsub,separate_small_interval hab hsub hy (fun t ht => hFYoung t (hsub ht)) ?_⟩
  intro s hs' f hf
  have hshort := short_arc_implies_short_interval hεp (Ioo_subset_Icc_self hz)
    hBp hab hsub hs' harc
  have hmix' := (abs_le.mp (hB s (hsub hs') s (hsub hs') f (hsub hf))).2
  have hdist : |f-s| ≤ b i-a i := by
    rw [abs_le]
    constructor <;> linarith only [hs'.1,hs'.2,hf.1,hf.2]
  have hdist' := mul_le_mul_of_nonneg_left hdist hBpos.le
  have hquad' := (hquad s (hsub hs')).1
  linarith only [hshort,hmix',hdist',hquad']

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover (rateHull clockCover_iff)

/-- An interior offset realizing the maximum diagonal chord height on the window. -/
public def maximizingOffset (z : ℝ) : Prop :=
  z ∈ Ioo L R ∧ IsMaxOn (fun x => chord x x) (Icc L R) z

/-- A strict interval cover of size N exists, and all such covers have size at least N. -/
public def leastCertificateCount (z ε : ℝ) (N : ℕ) : Prop :=
  HasCover rateHull (chord z z + ε) N ∧
    ∀ K : ℕ, HasCover rateHull (chord z z + ε) K → N ≤ K

/-- The minimum strict interval cover size, with value zero when no finite cover exists. -/
public def minimumCertificateCount (z ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, HasCover rateHull (chord z z + ε) N then Nat.find h else 0

/-- The least strict certificate count has reciprocal-square-root order at small clearance. -/
public theorem minimum_count_sqrt_bounds :
    ∃ z : ℝ, maximizingOffset z ∧
      ∃ c Cmax ε₀ : ℝ, 0 < c ∧ 0 < Cmax ∧ 0 < ε₀ ∧
        ∀ ε ∈ Ioo 0 ε₀,
          let N := minimumCertificateCount z ε
          leastCertificateCount z ε N ∧ c / √ε ≤ (N : ℝ) ∧ (N : ℝ) ≤ Cmax / √ε := by
  classical
  obtain ⟨z, hz, hm, hder⟩ := interior_maximum
  obtain ⟨c, hc, e, he, hlo⟩ := lower_count hz hm hder
  obtain ⟨Cmax, hC, hup⟩ := upper_count hz hm
  refine ⟨z, ⟨hz, hm⟩, c, Cmax, min e 1, hc, hC, lt_min he one_pos, ?_⟩
  intro ε hε
  have h1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.le.trans (min_le_right _ _)⟩
  obtain ⟨K, hK, hcov⟩ := hup ε h1
  have hex : ∃ J : ℕ, HasCover rateHull (chord z z + ε) J := ⟨K, clockCover_iff.mpr hcov⟩
  rw [minimumCertificateCount, dif_pos hex]
  have hN := Nat.find_spec hex
  have hmN (J : ℕ) : HasCover rateHull (chord z z + ε) J → Nat.find hex ≤ J :=
    Nat.find_min' hex
  have hεe : ε ∈ Ioo (0 : ℝ) e := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  exact ⟨⟨hN, hmN⟩, hlo ε hεe _ (clockCover_iff.mp hN),
    (Nat.cast_le.mpr (hmN K (clockCover_iff.mpr hcov))).trans hK⟩

end

end D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling
