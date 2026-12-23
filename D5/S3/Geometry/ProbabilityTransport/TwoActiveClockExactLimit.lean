/- GID: D5/S3/Geometry/ProbabilityTransport/TwoActiveClockExactLimit
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/TwoActiveClockExactLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact small-clearance leading constant for strict certificates in a two-rate clock model. -/

module

public import D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling
import all D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling
import all D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover
import all D5.S3.Geometry.ProbabilityTransport.TwoActiveClockCertificateRefutation
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-! Local interval capacities determine the leading constant of the minimum cover count. -/

set_option autoImplicit false

open Real Set Filter MeasureTheory
open scoped Topology

namespace D5.S3.Geometry.ProbabilityTransport.TwoActiveClockExactLimit

noncomputable section

private theorem interval_width_sandwich {F g : ℝ → ℝ} {a b β D : ℝ}
    (hab : a ≤ b)
    (hpos : ∀ x ∈ Icc a b, 0 < g x)
    (hder : ∀ x ∈ Icc a b, HasDerivAt F (1 / g x) x)
    (hlip : ∀ x ∈ Icc a b, |g x - g a| ≤ D * (b - a)) :
    (β * (b - a) < g a → (β - D) * (F b - F a) < 1) ∧
      ((β + D) * (F b - F a) < 1 → β * (b - a) < g a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [hpos a]
  obtain ⟨x, hx, hslope⟩ := exists_deriv_eq_slope F hab
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have hx' := Ioo_subset_Icc_self hx
  have hxpos := hpos x hx'
  have hlen := sub_pos.mpr hab
  rw [(hder x hx').deriv] at hslope
  have hwidth : (F b - F a) * g x = b - a := by
    have he := (div_eq_div_iff hxpos.ne' hlen.ne').mp hslope
    linarith only [he]
  have hgl := (abs_le.mp (hlip x hx')).1
  have hgu := (abs_le.mp (hlip x hx')).2
  constructor
  · intro hb
    have h : ((β - D) * (F b - F a)) * g x < 1 * g x := by
      rw [mul_assoc, hwidth, one_mul]
      nlinarith only [hb, hgl]
    exact lt_of_mul_lt_mul_right h hxpos.le
  · intro hb
    have h := mul_lt_mul_of_pos_right hb hxpos
    rw [mul_assoc, hwidth, one_mul] at h
    nlinarith only [h, hgu]

private theorem interval_cover_width {n : ℕ} {a b m : ℝ} (hm : 0 ≤ m)
    (l u : Fin n → ℝ) (hwidth : ∀ j, u j - l j ≤ m)
    (hcov : Icc a b ⊆ ⋃ j, Icc (l j) (u j)) : b - a ≤ (n : ℝ) * m := by
  have hvol : volume (Icc a b) ≤ volume (⋃ j, Icc (l j) (u j)) := measure_mono hcov
  have hs := hvol.trans (measure_iUnion_le _)
  simp only [Real.volume_Icc, tsum_fintype] at hs
  have hsum : (∑ j, ENNReal.ofReal (u j - l j)) ≤ ∑ _j : Fin n, ENNReal.ofReal m :=
    Finset.sum_le_sum (fun j _ => ENNReal.ofReal_le_ofReal (hwidth j))
  have hbound := hs.trans hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hm)).mp hbound

private theorem quadratic_factor {f g h : ℝ → ℝ} {z t : ℝ} (ht : t ≠ z) (hz : g z = 0)
    (hf : ∀ x ∈ uIcc z t, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ uIcc z t, HasDerivAt g (h x) x) :
    ∃ x ∈ uIcc z t, f t - f z = (h x / 2) * (t - z)^2 := by
  let Q (x : ℝ) := (x-z)^2
  let DQ (x : ℝ) := 2*(x-z)
  have hQ (x : ℝ) : HasDerivAt Q (DQ x) x := by
    convert ((hasDerivAt_id x).sub_const z).pow 2 using 1 <;> first | rfl | simp [DQ]
  have hc : ∀ x ∈ uIcc z t, ContinuousAt f x := fun x hx => (hf x hx).continuousAt
  have hcauchy : ∃ x ∈ uIoo z t, (Q t - Q z) * g x = (f t - f z) * DQ x := by
    rcases lt_or_gt_of_ne ht with htz | hzt
    · rw [uIcc_of_ge htz.le] at hf hc
      obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g htz
        (fun x hx => (hc x hx).continuousWithinAt)
        (fun x hx => hf x (Ioo_subset_Icc_self hx))
        Q DQ (fun x _ => (hQ x).continuousAt.continuousWithinAt) (fun x _ => hQ x)
      refine ⟨x, by simpa [uIoo_of_gt htz] using hx, ?_⟩
      linear_combination -he
    · rw [uIcc_of_le hzt.le] at hf hc
      obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g hzt
        (fun x hx => (hc x hx).continuousWithinAt)
        (fun x hx => hf x (Ioo_subset_Icc_self hx))
        Q DQ (fun x _ => (hQ x).continuousAt.continuousWithinAt) (fun x _ => hQ x)
      exact ⟨x, by simpa [uIoo_of_lt hzt] using hx, he⟩
  obtain ⟨x, hx, he⟩ := hcauchy
  have hx' : x ∈ uIcc z t := uIoo_subset_uIcc_self hx
  have hsub : uIcc z x ⊆ uIcc z t := uIcc_subset_uIcc left_mem_uIcc hx'
  have hxneq : x ≠ z := fun e => by simp [e] at hx
  have hmv : ∃ y ∈ uIcc z x, g x = h y * (x-z) := by
    rcases lt_or_gt_of_ne hxneq with hxz | hzx
    · rw [uIcc_of_ge hxz.le] at hsub
      obtain ⟨y, hy, hys⟩ := exists_hasDerivAt_eq_slope g h hxz
        (fun y hy => (hg y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => hg y (hsub (Ioo_subset_Icc_self hy)))
      refine ⟨y, by simpa [uIcc_of_ge hxz.le] using Ioo_subset_Icc_self hy, ?_⟩
      have h' := (eq_div_iff (sub_ne_zero.mpr hxz.ne')).mp hys
      rw [hz] at h'
      linarith only [h']
    · rw [uIcc_of_le hzx.le] at hsub
      obtain ⟨y, hy, hys⟩ := exists_hasDerivAt_eq_slope g h hzx
        (fun y hy => (hg y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => hg y (hsub (Ioo_subset_Icc_self hy)))
      refine ⟨y, by simpa [uIcc_of_le hzx.le] using Ioo_subset_Icc_self hy, ?_⟩
      have h' := (eq_div_iff (sub_ne_zero.mpr hzx.ne')).mp hys
      rw [hz] at h'
      linarith only [h']
  obtain ⟨y, hy, hyx⟩ := hmv
  refine ⟨y, uIcc_subset_uIcc left_mem_uIcc hx' hy, ?_⟩
  simp [Q, DQ, hyx] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxneq)
  linear_combination -he / 2

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling
  (arcCoordinate arc_derivative arc_strictMono)

private def scaledArc (ε k z t : ℝ) : ℝ := arcCoordinate (ε/k) z t / k

private theorem scaledArc_deriv {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) (z t : ℝ) :
    HasDerivAt (scaledArc ε k z) (1/(ε+k*(t-z)^2)) t := by
  have h := (arc_derivative (div_pos hε hk) z t).div_const k
  convert h using 1 <;> try rfl
  have hq : 0 < ε/k + (t-z)^2 := by positivity
  have hg : 0 < ε+k*(t-z)^2 := by positivity
  field_simp [hk.ne', hq.ne', hg.ne']

private theorem scaledArc_strictMono {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) (z : ℝ) :
    StrictMono (scaledArc ε k z) := by
  intro x y hxy
  exact div_lt_div_of_pos_right ((arc_strictMono (div_pos hε hk) z) hxy) hk

private theorem scaledArc_width_limit {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (z : ℝ) :
    Tendsto (fun ε : ℝ => √ε * (scaledArc ε k z (z+r) - scaledArc ε k z (z-r)))
      (𝓝[>] 0) (𝓝 (π/√k)) := by
  have εpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h₀ : Tendsto (fun ε : ℝ => √(ε/k)) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun ε : ℝ => ε/k) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const k).continuousAt (x := (0 : ℝ))).tendsto
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv).mono_left
      nhdsWithin_le_nhds
  have h₁ : Tendsto (fun ε : ℝ => √(ε/k)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀, εpos.mono fun ε hε =>
      Real.sqrt_pos.mpr (div_pos hε hk)⟩
  have hinv : Tendsto (fun ε : ℝ => (√(ε/k))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp h₁
  have harg : Tendsto (fun ε : ℝ => r / √(ε/k)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop hr
  have harc : Tendsto (fun ε : ℝ => arctan (r / √(ε/k))) (𝓝[>] 0) (𝓝 (π/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  have h := ((tendsto_const_nhds.mul harc).div_const (√k) :
    Tendsto (fun ε : ℝ => 2 * arctan (r / √(ε/k)) / √k) (𝓝[>] 0) (𝓝 (2*(π/2)/√k)))
  have hπ : (2:ℝ)*(π/2)/√k = π/√k := by ring
  rw [hπ] at h
  apply h.congr'
  filter_upwards [εpos] with ε hε
  have hs : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs' : 0 < √k := Real.sqrt_pos.mpr hk
  have ha : z+r-z = r := by ring
  have hb : z-r-z = -r := by ring
  unfold scaledArc arcCoordinate
  rw [ha, hb, neg_div, Real.arctan_neg, Real.sqrt_div hε.le]
  field_simp [hs.ne', hs'.ne', hk.ne']
  rw [Real.sq_sqrt hk.le]
  ring

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling
  (ddDiagonal gap_and_pos second_derivative second_derivative_bound fast_derivative_continuous
    mixed_mean_value separate_small_interval quadratic_contact)
open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover
  (L R chord xs xf ys yf dxs dys shift slopeAt fastDerivative slowDerivative
    dxs_deriv dys_deriv diagonalDerivative diagonal_deriv slow_derivative_neg
    coords_on_window endpoint_constants chord_gt_ray)

private theorem mixed_gap {s f : ℝ} (hs : s ∈ Icc L R) (hf : f ∈ Icc L R) :
    xf f - xs s ≠ 0 :=
  ne_of_gt (by linarith only [(coords_on_window hs).2.1, (coords_on_window hf).2.2.1])

private theorem slow_deriv {s f : ℝ} (hs : s ≠ 0) (hgap : xf f - xs s ≠ 0) :
    HasDerivAt (fun s => chord s f) (slowDerivative s f) s := by
  have hw := (hasDerivAt_const s (xf f - 16)).div
    ((hasDerivAt_const s (xf f)).sub (dxs_deriv hs)) hgap
  have h := (hw.mul (dys_deriv hs)).add
    (((hasDerivAt_const s 1).sub hw).mul (hasDerivAt_const s (yf f)))
  convert h using 1 <;> try rfl
  simp [slowDerivative, slopeAt, shift]
  field_simp [hgap]
  ring

private theorem near_quantitative_contact {z η : ℝ} (hz : z ∈ Ioo L R)
    (hm : IsMaxOn (fun x => chord x x) (Icc L R) z) (hη : 0 < η) :
    ∃ r > 0, Icc (z-r) (z+r) ⊆ Icc L R ∧
      (∀ t ∈ Icc (z-r) (z+r),
        (-ddDiagonal z / 2 - η) * (t-z)^2 ≤ chord z z - chord t t ∧
          chord z z - chord t t ≤ (-ddDiagonal z / 2 + η) * (t-z)^2) ∧
      (∀ s ∈ Icc (z-r) (z+r), ∀ f ∈ Icc (z-r) (z+r),
        |fastDerivative s f - fastDerivative z z| < η ∧ slowDerivative s f < 0) := by
  let W := Icc L R
  have hzW : z ∈ W := Ioo_subset_Icc_self hz
  have hd2 : ContinuousAt ddDiagonal z := by
    obtain ⟨hpos,hgap⟩ := gap_and_pos hzW
    unfold ddDiagonal
    unfold D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling.ddshift
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling.dshift
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling.ddxs
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling.ddxf
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling.ddys
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling.ddyf
      shift dxs dys xs xf ys yf
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.dxf
      D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover.dyf
    fun_prop (disch := first | exact hpos | exact hgap | exact pow_ne_zero _ hpos)
  have hslow : ContinuousAt (fun p : ℝ × ℝ => slowDerivative p.1 p.2) (z,z) := by
    obtain ⟨hpos,hgap⟩ := gap_and_pos hzW
    unfold slowDerivative shift slopeAt dxs dys xs xf ys yf
    fun_prop (disch := first | exact hpos | exact hgap | exact pow_ne_zero _ hpos)
  obtain ⟨d2, hd2p, hd2b⟩ := Metric.continuousAt_iff.mp hd2 (2*η) (by linarith)
  obtain ⟨df, hdfp, hdfb⟩ :=
    Metric.continuousAt_iff.mp (fast_derivative_continuous hzW hzW) η hη
  obtain ⟨ds, hdsp, hdsb⟩ :=
    Metric.continuousAt_iff.mp hslow (-slowDerivative z z) (neg_pos.mpr (slow_derivative_neg hzW))
  let r := min (min d2 (min df ds)) (min (z-L) (R-z)) / 2
  have hr : 0 < r := div_pos (lt_min (lt_min hd2p (lt_min hdfp hdsp))
    (lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2))) two_pos
  have hr2 : r < d2 := by
    have h := (min_le_left (min d2 (min df ds)) (min (z-L) (R-z))).trans (min_le_left _ _)
    dsimp [r]; linarith
  have hrf : r < df := by
    have h := (min_le_left (min d2 (min df ds)) (min (z-L) (R-z))).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    dsimp [r]; linarith
  have hrs : r < ds := by
    have h := (min_le_left (min d2 (min df ds)) (min (z-L) (R-z))).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    dsimp [r]; linarith
  have hrL : L ≤ z-r := by
    have h := (min_le_right (min d2 (min df ds)) (min (z-L) (R-z))).trans (min_le_left _ _)
    dsimp [r]; linarith only [h, hz.1]
  have hrR : z+r ≤ R := by
    have h := (min_le_right (min d2 (min df ds)) (min (z-L) (R-z))).trans (min_le_right _ _)
    dsimp [r]; linarith only [h, hz.2]
  let J := Icc (z-r) (z+r)
  have hJW : J ⊆ W := fun x hx => ⟨hrL.trans hx.1, hx.2.trans hrR⟩
  have hzJ : z ∈ J := ⟨sub_le_self _ hr.le, le_add_of_nonneg_right hr.le⟩
  have hdist (x : ℝ) (hx : x ∈ J) : dist x z ≤ r := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hc (x : ℝ) (hx : x ∈ J) : |ddDiagonal x - ddDiagonal z| < 2*η := by
    simpa only [Real.dist_eq] using hd2b ((hdist x hx).trans_lt hr2)
  have h1 (x : ℝ) (hx : x ∈ W) :
      HasDerivAt (fun x => chord x x) (diagonalDerivative x) x :=
    diagonal_deriv (gap_and_pos hx).1 (gap_and_pos hx).2
  have h2 (x : ℝ) (hx : x ∈ W) :
      HasDerivAt diagonalDerivative (ddDiagonal x) x :=
    second_derivative (gap_and_pos hx).1 (gap_and_pos hx).2
  have h0 : diagonalDerivative z = 0 := (hm.isLocalMax
    (Icc_mem_nhds hz.1 hz.2)).hasDerivAt_eq_zero (h1 z hzW)
  refine ⟨r, hr, hJW, ?_, ?_⟩
  · intro t ht
    by_cases htz : t = z
    · subst t; simp
    have hsub : uIcc z t ⊆ J := by
      have he : uIcc (z-r) (z+r) = J := uIcc_of_le (hzJ.1.trans hzJ.2)
      rw [← he]
      exact uIcc_subset_uIcc (he.symm ▸ hzJ) (he.symm ▸ ht)
    obtain ⟨x, hx, hfac⟩ := quadratic_factor htz h0
      (fun x hx => h1 x (hJW (hsub hx))) (fun x hx => h2 x (hJW (hsub hx)))
    obtain ⟨hl, hu⟩ := abs_lt.mp (hc x (hsub hx))
    have hlo : (-ddDiagonal z / 2 - η) ≤ -ddDiagonal x / 2 := by linarith
    have hup : -ddDiagonal x / 2 ≤ -ddDiagonal z / 2 + η := by linarith
    have he : chord z z - chord t t = (-ddDiagonal x / 2)*(t-z)^2 := by
      linarith only [hfac]
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_right hlo (sq_nonneg _),
      mul_le_mul_of_nonneg_right hup (sq_nonneg _)⟩
  · intro s hs f hf
    have hdist2 : dist (s,f) (z,z) ≤ r := by
      rw [Prod.dist_eq]
      exact max_le (hdist s hs) (hdist f hf)
    have hfa := hdfb (hdist2.trans_lt hrf)
    have hsa := hdsb (hdist2.trans_lt hrs)
    change dist (fastDerivative s f) (fastDerivative z z) < η at hfa
    change dist (slowDerivative s f) (slowDerivative z z) < -slowDerivative z z at hsa
    rw [Real.dist_eq] at hfa hsa
    exact ⟨hfa, by linarith only [(abs_lt.mp hsa).2]⟩

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover
  (A Separates triangle point slowPoint fastPoint chord_point_below)
open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockCertificateRefutation (impossible_weight)

private theorem ray_below_max {z t : ℝ} (ht : t ∈ Icc L R)
    (hm : IsMaxOn (fun x => chord x x) (Icc L R) z) : yf t < chord z z := by
  obtain ⟨hA, _, _, _, hL⟩ := endpoint_constants
  have hL0 : 0 < L := by linarith only [hL]
  have hLW : L ∈ Icc L R := ⟨le_rfl, by norm_num [L, R]⟩
  have hmono : yf t ≤ yf L := by
    unfold yf
    exact div_le_div_of_nonneg_left hA.le (pow_pos hL0 6) (pow_le_pow_left₀ hL0.le ht.1 6)
  exact hmono.trans_lt ((chord_gt_ray hLW).trans_le (hm hLW))

private theorem mixed_bounds {l u a b : ℝ} (hsub : Icc l u ⊆ Icc L R)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) {βlo βhi : ℝ}
    (hfast : ∀ s ∈ Icc l u, ∀ f ∈ Icc l u,
      βlo ≤ fastDerivative s f ∧ fastDerivative s f ≤ βhi) :
    βlo*(b-a) ≤ chord a b - chord a a ∧ chord a b - chord a a ≤ βhi*(b-a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨x, hx, hxEq⟩ := mixed_mean_value (hsub ha) (hsub ha) (hsub hb) hlt
  have hxI : x ∈ Icc l u := ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩
  have hlo := (hfast a ha x hxI).1
  have hhi := (hfast a ha x hxI).2
  rw [hxEq] at hlo hhi
  exact ⟨(le_div_iff₀ (sub_pos.mpr hlt)).mp hlo, (div_le_iff₀ (sub_pos.mpr hlt)).mp hhi⟩

private theorem separates_lower {a b y : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc L R)
    (hfast : yf b ≤ y) (hsep : Separates triangle y (Icc a b)) : chord a b < y := by
  by_contra! h
  have hmix := chord_point_below (hsub ⟨le_rfl, hab⟩) (hsub ⟨hab, le_rfl⟩) hfast h
  obtain ⟨w, hw⟩ := hsep
  apply impossible_weight hmix
  · exact hw a ⟨le_rfl, hab⟩ 0 (subset_convexHull ℝ _ (by simp))
  · exact hw a ⟨le_rfl, hab⟩ (slowPoint a) (subset_convexHull ℝ _ (by simp))
  · exact hw b ⟨hab, le_rfl⟩ (fastPoint b) (subset_convexHull ℝ _ (by simp))

private theorem separates_upper {a b y : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc L R)
    (hy : 0 < y) (hfast : ∀ x ∈ Icc a b, yf x < y)
    (hf : ∀ s ∈ Icc a b, ∀ f ∈ Icc a b, 0 ≤ fastDerivative s f)
    (hs : ∀ s ∈ Icc a b, ∀ f ∈ Icc a b, slowDerivative s f ≤ 0)
    (h : chord a b < y) : Separates triangle y (Icc a b) := by
  apply separate_small_interval hab hsub hy hfast
  intro s hsi f hfi
  have h1 : chord s f ≤ chord s b := by
    rcases hfi.2.eq_or_lt with rfl | hfb
    · rfl
    obtain ⟨x, hx, he⟩ := mixed_mean_value (hsub hsi) (hsub hfi) (hsub ⟨hab,le_rfl⟩) hfb
    have hfx := hf s hsi x ⟨hfi.1.trans hx.1.le, hx.2.le⟩
    rw [he] at hfx
    exact sub_nonneg.mp (by simpa using (le_div_iff₀ (sub_pos.mpr hfb)).mp hfx)
  have h2 : chord s b ≤ chord a b := by
    rcases hsi.1.eq_or_lt with he | has
    · rw [← he]
    have hfW : b ∈ Icc L R := hsub ⟨hab,le_rfl⟩
    have hd (x : ℝ) (hx : x ∈ Icc a s) : HasDerivAt (fun x => chord x b) (slowDerivative x b) x :=
      let hxW := hsub ⟨hx.1, hx.2.trans hsi.2⟩
      slow_deriv (gap_and_pos hxW).1 (mixed_gap hxW hfW)
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun x => chord x b)
      (fun x => slowDerivative x b) has (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx))
    have hd' := hs x ⟨hx.1.le, hx.2.le.trans hsi.2⟩ b ⟨hab,le_rfl⟩
    rw [he] at hd'
    exact sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr has)).mp hd')
  exact (h1.trans h2).trans_lt h

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover (HasCover)

private theorem clipped_cover_width {l u m : ℝ} {F : ℝ → ℝ} {y : ℝ} {N : ℕ}
    (hlu : l ≤ u) (hsub : Icc l u ⊆ Icc L R) (hm : 0 ≤ m)
    (hF : StrictMono F) (hc : ContinuousOn F (Icc l u))
    (hwidth : ∀ a b, a ≤ b → Icc a b ⊆ Icc l u → Separates triangle y (Icc a b) →
      F b - F a ≤ m)
    (hcov : HasCover triangle y N) : F u - F l ≤ (N : ℝ)*m := by
  obtain ⟨a,b,hsep,hcov⟩ := hcov
  let lo (i : Fin N) := max l (a i)
  let up (i : Fin N) := min u (b i)
  have hsub' (i : Fin N) : Icc (lo i) (up i) ⊆ Icc l u :=
    fun x hx => ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
  have hsep' (i : Fin N) : Separates triangle y (Icc (lo i) (up i)) := by
    obtain ⟨w,hw⟩ := (hsep i).2
    exact ⟨w, fun x hx => hw x ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩⟩
  apply interval_cover_width hm (fun i => F (lo i)) (fun i => F (up i))
  · intro i
    rcases le_total (lo i) (up i) with h | h
    · exact hwidth _ _ h (hsub' i) (hsep' i)
    · exact (sub_nonpos.mpr (hF.monotone h)).trans hm
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hlu hc hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (hsub ht))
    exact mem_iUnion.mpr ⟨i, hF.monotone (max_le ht.1 hi.1), hF.monotone (le_min ht.2 hi.2)⟩

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling (equal_parameter_partition)

private theorem partition_on_interval {F : ℝ → ℝ} {l u δ : ℝ} (hlu : l < u)
    (hF : StrictMono F) (hc : ContinuousOn F (Icc l u)) (hδ : 0 < δ) :
    ∃ N : ℕ, (N : ℝ) < (F u - F l)/δ+1 ∧ ∃ a b : Fin N → ℝ,
      (∀ i, a i ≤ b i ∧ Icc (a i) (b i) ⊆ Icc l u ∧ F (b i)-F (a i) ≤ δ) ∧
      Icc l u ⊆ ⋃ i, Icc (a i) (b i) := by
  have hLR : L < R := by norm_num [L, R]
  let slope := (u-l)/(R-L)
  have hSlope : 0 < slope := div_pos (sub_pos.mpr hlu) (sub_pos.mpr hLR)
  let T (x : ℝ) := l + slope*(x-L)
  have hT : StrictMono T := by
    intro x y hxy
    simpa [T, add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy L) hSlope) l
  have hTl : T L = l := by simp [T]
  have hTu : T R = u := by
    dsimp [T, slope]
    field_simp [sub_ne_zero.mpr hLR.ne']
    ring
  have hmap : MapsTo T (Icc L R) (Icc l u) := by
    intro t ht
    exact ⟨hTl ▸ hT.monotone ht.1, hTu ▸ hT.monotone ht.2⟩
  have hTc : Continuous T := by unfold T; fun_prop
  have hFc : ContinuousOn (F ∘ T) (Icc L R) := hc.comp hTc.continuousOn hmap
  obtain ⟨N, hN, a, b, hi, hcov⟩ := equal_parameter_partition (hF.comp hT) hFc hδ
  refine ⟨N, by simpa [Function.comp_def, hTl, hTu] using hN,
    fun i => T (a i),fun i => T (b i), ?_, ?_⟩
  · intro i
    obtain ⟨hab, hsub, hwidth⟩ := hi i
    have ha := hmap (hsub ⟨le_rfl,hab⟩)
    have hb := hmap (hsub ⟨hab,le_rfl⟩)
    exact ⟨hT.monotone hab, fun x hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩,hwidth⟩
  · intro t ht
    have htv : t ∈ Icc (T L) (T R) := by simpa [hTl,hTu] using ht
    obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc hLR.le hTc.continuousOn htv
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i,hT.monotone hi.1,hT.monotone hi.2⟩

private theorem clearance_lipschitz {ε k z r a b x : ℝ} (hk : 0 ≤ k)
    (hsub : Icc a b ⊆ Icc (z-r) (z+r)) (hab : a ≤ b) (hx : x ∈ Icc a b) :
    |(ε+k*(x-z)^2)-(ε+k*(a-z)^2)| ≤ (2*k*r)*(b-a) := by
  have hxJ := hsub hx
  have haJ := hsub ⟨le_rfl,hab⟩
  have habs : |x+a-2*z| ≤ 2*r := by
    rw [abs_le]
    exact ⟨by linarith only [hxJ.1,haJ.1],by linarith only [hxJ.2,haJ.2]⟩
  have he : (ε+k*(x-z)^2)-(ε+k*(a-z)^2) = k*(x-a)*(x+a-2*z) := by ring
  rw [he, abs_mul, abs_of_nonneg (mul_nonneg hk (sub_nonneg.mpr hx.1))]
  calc
    k*(x-a)*|x+a-2*z| ≤ k*(x-a)*(2*r) :=
      mul_le_mul_of_nonneg_left habs (mul_nonneg hk (sub_nonneg.mpr hx.1))
    _ = (2*k*r)*(x-a) := by ring
    _ ≤ (2*k*r)*(b-a) := by
      have hr : 0 ≤ r := by linarith only [hxJ.1,hxJ.2]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) (by positivity)

private theorem local_cover_capacity {z r η ε k β : ℝ}
    (hη : 0 < η) (hk : η < k) (hβ : 2*η < β) (hε : 0 < ε)
    (hJ : Icc (z-r) (z+r) ⊆ Icc L R)
    (hm : IsMaxOn (fun x => chord x x) (Icc L R) z)
    (hLip : 2*(k+η)*r ≤ η) (hr : 0 < r)
    (hcontact : ∀ t ∈ Icc (z-r) (z+r),
      (k-η)*(t-z)^2 ≤ chord z z - chord t t ∧ chord z z - chord t t ≤ (k+η)*(t-z)^2)
    (hderiv : ∀ s ∈ Icc (z-r) (z+r), ∀ f ∈ Icc (z-r) (z+r),
      |fastDerivative s f - β| < η ∧ slowDerivative s f < 0)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (z-r) (z+r)) :
    (Separates triangle (chord z z+ε) (Icc a b) →
      (β-2*η)*(scaledArc ε (k+η) z b-scaledArc ε (k+η) z a) < 1) ∧
    ((β+2*η)*(scaledArc ε (k-η) z b-scaledArc ε (k-η) z a) < 1 →
      Separates triangle (chord z z+ε) (Icc a b)) := by
  have hp : 0 < k+η := by linarith
  have hn : 0 < k-η := sub_pos.mpr hk
  have hb : b ∈ Icc (z-r) (z+r) := hsub ⟨hab,le_rfl⟩
  have ha : a ∈ Icc (z-r) (z+r) := hsub ⟨le_rfl,hab⟩
  have hray (x : ℝ) (hx : x ∈ Icc L R) : yf x < chord z z + ε :=
    (ray_below_max hx hm).trans (lt_add_of_pos_right _ hε)
  have hpos : 0 < chord z z+ε :=
    ((coords_on_window (hJ ha)).2.2.2.1).trans (hray a (hJ ha))
  have hbound (s : ℝ) (hs : s ∈ Icc (z-r) (z+r)) (f : ℝ) (hf : f ∈ Icc (z-r) (z+r)) :
      β-η ≤ fastDerivative s f ∧ fastDerivative s f ≤ β+η := by
    obtain ⟨hl, hu⟩ := abs_lt.mp (hderiv s hs f hf).1
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hmix := mixed_bounds hJ ha hb hab hbound
  have hlip (c : ℝ) (hc : 0 < c) (hcle : c ≤ k+η) (x : ℝ) (hx : x ∈ Icc a b) :
      |(ε+c*(x-z)^2)-(ε+c*(a-z)^2)| ≤ η*(b-a) :=
    (clearance_lipschitz hc.le hsub hab hx).trans (mul_le_mul_of_nonneg_right
      ((show 2*c*r ≤ 2*(k+η)*r from by gcongr).trans hLip) (sub_nonneg.mpr hab))
  constructor
  · intro hsep
    have hh := separates_lower hab (hsub.trans hJ) (hray b (hJ hb)).le hsep
    have hwidth := interval_width_sandwich (β := β-η) (D := η) hab
      (fun x _ => by positivity : ∀ x ∈ Icc a b, 0 < ε+(k+η)*(x-z)^2)
      (fun x _ => scaledArc_deriv hε hp z x) (hlip (k+η) hp le_rfl)
    have ht : (β-η)*(b-a) < ε+(k+η)*(a-z)^2 := by
      linarith only [hh,hmix.1,(hcontact a ha).2]
    have he : β-η-η = β-2*η := by ring
    simpa only [he] using hwidth.1 ht
  · intro hwidth
    have hwidth' := interval_width_sandwich (β := β+η) (D := η) hab
      (fun x _ => by positivity : ∀ x ∈ Icc a b, 0 < ε+(k-η)*(x-z)^2)
      (fun x _ => scaledArc_deriv hε hn z x) (hlip (k-η) hn (by linarith))
    have he : β+η+η = β+2*η := by ring
    have hw := hwidth'.2 (he.symm ▸ hwidth)
    apply separates_upper hab (hsub.trans hJ) hpos (fun x hx => hray x (hJ (hsub hx)))
    · intro s hs f hf
      have hh := (hbound s (hsub hs) f (hsub hf)).1
      linarith only [hβ,hη,hh]
    · exact fun s hs f hf => (hderiv s (hsub hs) f (hsub hf)).2.le
    · linarith only [hw,hmix.2,(hcontact a ha).1]

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling (global_mixed_bound)
open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover (rateHull clockCover_iff)

private def RegionalCover (y : ℝ) (W : Set ℝ) (N : ℕ) : Prop :=
  ∃ a b : Fin N → ℝ, (∀ i, Icc (a i) (b i) ⊆ Icc L R ∧ Separates triangle y (Icc (a i) (b i))) ∧
    W ⊆ ⋃ i, Icc (a i) (b i)

private theorem cover_union {U V : Set ℝ} {y : ℝ} {m n : ℕ}
    (hU : RegionalCover y U m) (hV : RegionalCover y V n) :
    RegionalCover y (U ∪ V) (m+n) := by
  obtain ⟨a,b,hab,hcovU⟩ := hU
  obtain ⟨c,d,hcd,hcovV⟩ := hV
  refine ⟨Fin.addCases a c,Fin.addCases b d,?_,?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hab i
    · simpa using hcd i
  · intro t ht
    rcases ht with ht | ht
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcovU ht)
      exact mem_iUnion.mpr ⟨Fin.castAdd n i, by simpa using hi⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcovV ht)
      exact mem_iUnion.mpr ⟨Fin.natAdd m i, by simpa using hi⟩

private theorem exterior_cover {z r l u : ℝ} (hl : l < u) (hr : 0 < r) (hz : z ∈ Ioo L R)
    (hm : IsMaxOn (fun x => chord x x) (Icc L R) z)
    (hsub : Icc l u ⊆ Icc L R) (hdist : ∀ t ∈ Icc l u, r ≤ |t-z|) :
    ∃ N : ℕ, ∀ ε > 0, RegionalCover (chord z z+ε) (Icc l u) N := by
  obtain ⟨_,_,hquad⟩ := quadratic_contact hz hm
  obtain ⟨B,hB,hbound⟩ := global_mixed_bound
  have hBp : 0 < B := by linarith only [hB]
  let δ := r^2/(2*B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, _, a,b, hi, hcov⟩ := partition_on_interval (F := fun x => x) hl
    strictMono_id continuousOn_id hδ
  refine ⟨N, fun ε hε => ⟨a,b,fun i => ?_, hcov⟩⟩
  obtain ⟨hab, hI, hwidth⟩ := hi i
  have hy : 0 < chord z z+ε := by
    have hlW : l ∈ Icc L R := hsub ⟨le_rfl,hl.le⟩
    exact (coords_on_window hlW).2.2.2.1.trans
      ((ray_below_max hlW hm).trans (lt_add_of_pos_right _ hε))
  refine ⟨hI.trans hsub, separate_small_interval hab (hI.trans hsub) hy
    (fun x hx => (ray_below_max (hsub (hI hx)) hm).trans (lt_add_of_pos_right _ hε)) ?_⟩
  intro s hs f hf
  have hsW := hsub (hI hs)
  have hfW := hsub (hI hf)
  have hd : |f-s| ≤ b i-a i := by
    rw [abs_le]
    exact ⟨by linarith only [hf.1,hs.2], by linarith only [hf.2,hs.1]⟩
  have hdiff := (abs_le.mp (hbound s hsW s hsW f hfW)).2
  have hδ' : B*δ = r^2/2 := by dsimp only [δ]; field_simp [hBp.ne']
  have hmixed := (mul_le_mul_of_nonneg_left (hd.trans hwidth) hBp.le).trans_eq hδ'
  have hsq : r^2 ≤ (s-z)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ hr.le (hdist s (hI hs)) 2
  have hgap := (hquad s hsW).1
  nlinarith only [hdiff,hmixed,hsq,hgap, hε,sq_pos_of_pos hr]

private theorem interior_upper_count {z r η ε k β : ℝ}
    (hη : 0 < η) (hk : η < k) (hβ : 2*η < β) (hε : 0 < ε)
    (hJ : Icc (z-r) (z+r) ⊆ Icc L R)
    (hm : IsMaxOn (fun x => chord x x) (Icc L R) z)
    (hLip : 2*(k+η)*r ≤ η) (hr : 0 < r)
    (hcontact : ∀ t ∈ Icc (z-r) (z+r),
      (k-η)*(t-z)^2 ≤ chord z z - chord t t ∧ chord z z - chord t t ≤ (k+η)*(t-z)^2)
    (hderiv : ∀ s ∈ Icc (z-r) (z+r), ∀ f ∈ Icc (z-r) (z+r),
      |fastDerivative s f - β| < η ∧ slowDerivative s f < 0) :
    ∃ N : ℕ, (N : ℝ) ≤ (β+3*η)*(scaledArc ε (k-η) z (z+r) -
      scaledArc ε (k-η) z (z-r))+1 ∧ RegionalCover (chord z z+ε) (Icc (z-r) (z+r)) N := by
  have hn := sub_pos.mpr hk
  let F := scaledArc ε (k-η) z
  let δ := 1/(β+3*η)
  have hβ' : 0 < β+3*η := by linarith only [hβ,hη]
  obtain ⟨N, hcount, a,b, hi, hcov⟩ := partition_on_interval (F := F) (l := z-r) (u := z+r)
    (by linarith only [hr]) (scaledArc_strictMono hε hn z)
    (fun x _ => (scaledArc_deriv hε hn z x).continuousAt.continuousWithinAt)
    (one_div_pos.mpr hβ')
  have hcount' : (N : ℝ) ≤ (β+3*η)*(F (z+r)-F (z-r))+1 := by
    simpa [δ, div_div_eq_mul_div, mul_comm] using hcount.le
  refine ⟨N,hcount',a,b,?_,hcov⟩
  intro i
  obtain ⟨hab,hsub,hwidth⟩ := hi i
  refine ⟨hsub.trans hJ,(local_cover_capacity hη hk hβ hε hJ hm hLip hr hcontact hderiv hab hsub).2 ?_⟩
  have hpos : 0 ≤ β+2*η := by linarith only [hβ,hη]
  have hh := mul_le_mul_of_nonneg_left hwidth hpos
  have hδ : (β+2*η)*δ < 1 := by
    dsimp [δ]
    rw [mul_one_div, div_lt_iff₀ hβ']
    linarith only [hη]
  exact hh.trans_lt hδ

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling
  (minimumCertificateCount maximizingOffset leastCertificateCount)

private theorem quantitative_sandwich {z η : ℝ} (hz : z ∈ Ioo L R)
    (hm : IsMaxOn (fun x => chord x x) (Icc L R) z) (hη : 0 < η)
    (hk : η < -ddDiagonal z/2) (hβ : 2*η < fastDerivative z z) :
    ∃ r > 0, ∃ B : ℝ, ∀ ε > 0,
      let k := -ddDiagonal z/2
      let β := fastDerivative z z
      let N := (minimumCertificateCount z ε : ℝ)
      (β-2*η)*(scaledArc ε (k+η) z (z+r)-scaledArc ε (k+η) z (z-r)) ≤ N ∧
      N ≤ (β+3*η)*(scaledArc ε (k-η) z (z+r)-scaledArc ε (k-η) z (z-r))+B := by
  classical
  let k := -ddDiagonal z/2
  let β := fastDerivative z z
  have hp : 0 < k+η := by dsimp [k]; linarith only [hk,hη]
  obtain ⟨ρ,hρ,hsub,hcontact,hderiv⟩ := near_quantitative_contact hz hm hη
  let r := min (ρ/2) (η/(2*(k+η)))
  have hr : 0 < r := lt_min (div_pos hρ two_pos) (div_pos hη (by positivity))
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith only [hρ])
  have hlip : 2*(k+η)*r ≤ η := by
    have h := min_le_right (ρ/2) (η/(2*(k+η)))
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(k+η))).mp h
    simpa [r,mul_comm] using hh
  have hrs : Icc (z-r) (z+r) ⊆ Icc (z-ρ) (z+ρ) :=
    Icc_subset_Icc (by linarith only [hrρ]) (by linarith only [hrρ])
  have hJ : Icc (z-r) (z+r) ⊆ Icc L R := hrs.trans hsub
  have hcont (t : ℝ) (ht : t ∈ Icc (z-r) (z+r)) := hcontact t (hrs ht)
  have hder (s : ℝ) (hs : s ∈ Icc (z-r) (z+r)) (f : ℝ) (hf : f ∈ Icc (z-r) (z+r)) :=
    hderiv s (hrs hs) f (hrs hf)
  have hL : L < z-r := by
    have hL' := (hsub ⟨le_rfl,by linarith only [hρ]⟩).1
    linarith only [hL',hrρ]
  have hR : z+r < R := by
    have hR' := (hsub ⟨by linarith only [hρ],le_rfl⟩).2
    linarith only [hR',hrρ]
  obtain ⟨Nleft,hleft⟩ := exterior_cover hL hr hz hm (Icc_subset_Icc_right (by linarith only [hR,hr]))
    (fun t ht => by
      rw [abs_of_nonpos (by linarith only [ht.2,hr])]
      linarith only [ht.2])
  obtain ⟨Nright,hright⟩ := exterior_cover hR hr hz hm (Icc_subset_Icc_left (by linarith only [hL,hr]))
    (fun t ht => by
      rw [abs_of_nonneg (by linarith only [ht.1,hr])]
      linarith only [ht.1])
  refine ⟨r,hr,(Nleft : ℝ)+(Nright : ℝ)+1,?_⟩
  intro ε hε
  obtain ⟨Nmid,hcount,hmid⟩ := interior_upper_count hη hk hβ hε hJ hm hlip hr hcont hder
  obtain ⟨l,u,hi,hcov⟩ := cover_union (cover_union (hleft ε hε) hmid) (hright ε hε)
  have hv : HasCover triangle (chord z z+ε) (Nleft+Nmid+Nright) := by
    refine ⟨l,u,hi,fun t ht => hcov ?_⟩
    rcases le_or_gt t (z-r) with h | h
    · exact Or.inl (Or.inl ⟨ht.1,h⟩)
    rcases le_or_gt t (z+r) with h' | h'
    · exact Or.inl (Or.inr ⟨h.le,h'⟩)
    exact Or.inr ⟨h'.le,ht.2⟩
  have hex : ∃ n : ℕ, HasCover rateHull (chord z z+ε) n := ⟨_,clockCover_iff.mpr hv⟩
  have hmin : minimumCertificateCount z ε = Nat.find hex := by
    simp only [minimumCertificateCount, dite_eq_left hex]
  have hreal : (minimumCertificateCount z ε : ℝ) ≤ ((Nleft+Nmid+Nright : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hmin ▸ Nat.find_min' hex (clockCover_iff.mpr hv))
  have hmcover : HasCover triangle (chord z z+ε) (minimumCertificateCount z ε) :=
    hmin ▸ clockCover_iff.mp (Nat.find_spec hex)
  have hβ' : 0 < β-2*η := sub_pos.mpr hβ
  let F := scaledArc ε (k+η) z
  have hl : F (z+r)-F (z-r) ≤ (minimumCertificateCount z ε : ℝ)*(1/(β-2*η)) :=
    clipped_cover_width (by linarith only [hr]) hJ (one_div_nonneg.mpr hβ'.le)
      (scaledArc_strictMono hε hp z)
      (fun x _ => (scaledArc_deriv hε hp z x).continuousAt.continuousWithinAt)
      (fun a b hab hsub hsep => (lt_div_iff₀ hβ').mpr (by
        have h := (local_cover_capacity hη hk hβ hε hJ hm hlip hr hcont hder hab hsub).1 hsep
        simpa [F,mul_comm] using h) |>.le) hmcover
  simp only [Nat.cast_add] at hreal
  constructor
  · rw [mul_one_div] at hl
    have hh := (le_div_iff₀ hβ').mp hl
    simpa [F,k,β,mul_comm] using hh
  · linarith only [hreal, hcount]

private theorem exact_limit {z : ℝ} (hz : z ∈ Ioo L R)
    (hm : IsMaxOn (fun x => chord x x) (Icc L R) z) (hβ : 0 < fastDerivative z z) :
    Tendsto (fun ε : ℝ => √ε * (minimumCertificateCount z ε : ℝ)) (𝓝[>] 0)
      (𝓝 (π * fastDerivative z z / √(-ddDiagonal z/2))) := by
  let k := -ddDiagonal z/2
  let β := fastDerivative z z
  let limit := π*β/√k
  have hk : 0 < k := by
    dsimp [k]
    linarith only [second_derivative_bound (Ioo_subset_Icc_self hz)]
  have hβp : 0 < β := hβ
  let lower (η : ℝ) := (β-2*η)*(π/√(k+η))
  let upper (η : ℝ) := (β+3*η)*(π/√(k-η))
  have hcL : ContinuousAt lower 0 := by
    unfold lower
    fun_prop (disch := simpa using (Real.sqrt_pos.mpr hk).ne')
  have hcU : ContinuousAt upper 0 := by
    unfold upper
    fun_prop (disch := simpa using (Real.sqrt_pos.mpr hk).ne')
  have hLower : lower 0 = limit := by simp [lower,limit]; ring
  have hUpper : upper 0 = limit := by simp [upper,limit]; ring
  apply Metric.tendsto_nhds.mpr
  intro d hd
  obtain ⟨rL,hrL,hL⟩ := Metric.continuousAt_iff.mp hcL (d/2) (div_pos hd two_pos)
  obtain ⟨rU,hrU,hU⟩ := Metric.continuousAt_iff.mp hcU (d/2) (div_pos hd two_pos)
  let η := min (min (k/2) (β/4)) (min rL rU / 2)
  have hη : 0 < η := lt_min (lt_min (div_pos hk two_pos) (div_pos hβp (by norm_num)))
    (div_pos (lt_min hrL hrU) two_pos)
  have hηk : η < k := by
    have h := (min_le_left (min (k/2) (β/4)) (min rL rU / 2)).trans (min_le_left _ _)
    dsimp [η]; linarith only [h,hk]
  have hηβ : 2*η < β := by
    have h := (min_le_left (min (k/2) (β/4)) (min rL rU / 2)).trans (min_le_right _ _)
    dsimp [η]; linarith only [h,hβp]
  have hdL : dist η 0 < rL := by
    have h := min_le_right rL rU
    have h' := min_le_left rL rU
    have he := min_le_right (min (k/2) (β/4)) (min rL rU / 2)
    rw [Real.dist_eq,sub_zero,abs_of_pos hη]
    dsimp [η]; linarith only [h',he,hrL]
  have hdU : dist η 0 < rU := by
    have h := min_le_right rL rU
    have he := min_le_right (min (k/2) (β/4)) (min rL rU / 2)
    rw [Real.dist_eq,sub_zero,abs_of_pos hη]
    dsimp [η]; linarith only [h,he,hrU]
  have hnearL := hL hdL
  have hnearU := hU hdU
  rw [hLower,Real.dist_eq] at hnearL
  rw [hUpper,Real.dist_eq] at hnearU
  obtain ⟨r,hr,B,hbound⟩ := quantitative_sandwich hz hm hη hηk hηβ
  let lo (ε : ℝ) := (β-2*η)*(√ε*(scaledArc ε (k+η) z (z+r)-scaledArc ε (k+η) z (z-r)))
  let hi (ε : ℝ) := (β+3*η)*(√ε*(scaledArc ε (k-η) z (z+r)-scaledArc ε (k-η) z (z-r)))+B*√ε
  have hlot : Tendsto lo (𝓝[>] 0) (𝓝 (lower η)) :=
    tendsto_const_nhds.mul (scaledArc_width_limit (by linarith only [hk,hη]) hr z)
  have hε0 : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto
  have hh : Tendsto (fun ε : ℝ => (β+3*η)*(√ε*(scaledArc ε (k-η) z (z+r) -
      scaledArc ε (k-η) z (z-r)))) (𝓝[>] 0) (𝓝 (upper η)) :=
    tendsto_const_nhds.mul (scaledArc_width_limit (sub_pos.mpr hηk) hr z)
  have hhit : Tendsto hi (𝓝[>] 0) (𝓝 (upper η)) := by
    simpa only [hi, mul_zero, add_zero] using hh.add (tendsto_const_nhds.mul hε0)
  have e₁ := Metric.tendsto_nhds.mp hlot (d/2) (div_pos hd two_pos)
  have e₂ := Metric.tendsto_nhds.mp hhit (d/2) (div_pos hd two_pos)
  have epos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [e₁,e₂,epos] with ε h₁ h₂ hε
  rw [Real.dist_eq] at h₁ h₂ ⊢
  change |√ε * (minimumCertificateCount z ε : ℝ) - limit| < d
  obtain ⟨hlo,hhi⟩ := hbound ε hε
  have h₃ : lo ε ≤ √ε * (minimumCertificateCount z ε : ℝ) := by
    simpa only [lo, mul_left_comm] using mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg ε)
  have h₄ : √ε * (minimumCertificateCount z ε : ℝ) ≤ hi ε := by
    simpa only [hi, mul_add, mul_left_comm, mul_comm B] using
      mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg ε)
  exact abs_lt.mpr ⟨by linarith only [(abs_lt.mp hnearL).1,(abs_lt.mp h₁).1,h₃],
    by linarith only [(abs_lt.mp hnearU).2,(abs_lt.mp h₂).2,h₄]⟩

open D5.S3.Geometry.ProbabilityTransport.TwoActiveClockUnboundedCover (mixed_fast_deriv interior_maximum)

private theorem diagonal_second_deriv_eq {z : ℝ} (hz : z ∈ Ioo L R) :
    deriv (deriv (fun t => chord t t)) z = ddDiagonal z := by
  have hEq : deriv (fun t => chord t t) =ᶠ[𝓝 z] diagonalDerivative := by
    filter_upwards [Icc_mem_nhds hz.1 hz.2] with x hx
    exact (diagonal_deriv (gap_and_pos hx).1 (gap_and_pos hx).2).deriv
  rw [hEq.deriv_eq]
  exact (second_derivative (gap_and_pos (Ioo_subset_Icc_self hz)).1
    (gap_and_pos (Ioo_subset_Icc_self hz)).2).deriv

/-- The chord height at the fixed abscissa in sheared coordinates. -/
public def mixedChordHeight (slow fast : ℝ) : ℝ := chord slow fast

/-- The normalized minimum count converges to pi times the mixed derivative over the root curvature. -/
public theorem minimum_count_exact_limit :
    ∃ z : ℝ, maximizingOffset z ∧
      let β := deriv (mixedChordHeight z) z
      let κ := -(deriv (deriv (fun t => mixedChordHeight t t)) z)/2
      0 < β ∧ 0 < κ ∧ Tendsto (fun ε : ℝ =>
        let N := minimumCertificateCount z ε
        √ε * (N : ℝ)) (𝓝[>] 0) (𝓝 (π*β/√κ)) := by
  obtain ⟨z,hz,hm,hf⟩ := interior_maximum
  have hzW : z ∈ Icc L R := Ioo_subset_Icc_self hz
  refine ⟨z,⟨hz,hm⟩,?_⟩
  dsimp [mixedChordHeight]
  have hfast : deriv (mixedChordHeight z) z = fastDerivative z z :=
    (mixed_fast_deriv (gap_and_pos hzW).1 (mixed_gap hzW hzW)).deriv
  rw [hfast,
    diagonal_second_deriv_eq hz]
  exact ⟨hf,by linarith only [second_derivative_bound hzW],exact_limit hz hm hf⟩

end

end D5.S3.Geometry.ProbabilityTransport.TwoActiveClockExactLimit
