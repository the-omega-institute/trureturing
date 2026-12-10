/- GID: D5/S3/Geometry/Riemannian/SphericalHeightBasin
   generality: G
   mirror-B: D5/B/S3/Geometry/Riemannian/SphericalHeightBasin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv]
   utility: none
   digest: Meridian dynamics and forward basins of normalized spherical height descent. -/

import D5.S3.Geometry.Riemannian.SphericalHeightRetraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.MonotoneConvergence

/-! Angular dynamics for the normalized tangent step on a real unit sphere. -/

open scoped InnerProductSpace
open Real Set Filter
open scoped Topology

namespace D5.S3.Geometry.Riemannian.SphericalHeightBasin

open SphericalHeightRetraction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Turning angle of the normalized tangent step. -/
def turning (η r : ℝ) : ℝ := arctan (η * sin r)

/-- Nonnegative angular distance to the south pole after one step. -/
def radialStep (η r : ℝ) : ℝ := |r - turning η r|

/-- The signed meridian based at the south pole. -/
def meridian (p u : E) (r : ℝ) : E := (-cos r) • p + sin r • u

/-- Angular distance from the south pole. -/
def radius (p x : E) : ℝ := arccos (-⟪p, x⟫_ℝ)

/-- Upper endpoint of the reversing interval for a step greater than one. -/
def reversalRadius (η : ℝ) : ℝ := arccos (1 / η)

private theorem meridian_height {p u : E} (hp : ‖p‖ = 1) (hpu : ⟪p, u⟫_ℝ = 0)
    (r : ℝ) : ⟪p, meridian p u r⟫_ℝ = -cos r := by
  simp [meridian, inner_add_right, real_inner_smul_right, hp, hpu]

private theorem meridian_unit {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) (r : ℝ) : ‖meridian p u r‖ = 1 := by
  have h : ‖meridian p u r‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [meridian, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hp, hu, mul_one, sq_abs]
    simp only [show ⟪u, p⟫_ℝ = 0 from (real_inner_comm p u).trans hpu, hpu]
    simp only [mul_zero, add_zero, zero_add, neg_sq]
    nlinarith [sin_sq_add_cos_sq r]
  nlinarith [norm_nonneg (meridian p u r)]

/-- For any signed angle, normalization subtracts the exact turning angle. -/
theorem step_meridian {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) (η r : ℝ) :
    step p η (meridian p u r) = meridian p u (r - turning η r) := by
  have hg := step_geometry (p := p) (meridian_unit hp hu hpu r) η
  rw [meridian_height hp hpu r, hp, one_pow] at hg
  have hd : ‖(1 + η * (-cos r)) • meridian p u r - η • p‖ =
      √(1 + (η * sin r) ^ 2) := by
    rw [hg.2.1]
    congr 1
    nlinarith [sin_sq_add_cos_sq r]
  unfold step
  rw [meridian_height hp hpu r, NormedSpace.normalize, hd]
  simp only [meridian, turning, cos_sub, sin_sub, cos_arctan, sin_arctan]
  have hdpos : 0 < √(1 + (η * sin r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc : 1 - cos r ^ 2 = sin r ^ 2 := by nlinarith [sin_sq_add_cos_sq r]
  simp only [smul_sub, smul_add, smul_smul]
  rw [add_sub_right_comm, ← sub_smul]
  congr 1
  · congr 1
    field_simp [hdpos.ne']
    linear_combination η * sin_sq_add_cos_sq r
  · congr 1
    field_simp [hdpos.ne']
    ring

/-- Every genuine nonpolar unit point has a unit transverse meridian direction,
without requiring any dimension hypothesis on the ambient space. -/
private theorem exists_meridian {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) (hs : x ≠ -p) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪p, u⟫_ℝ = 0 ∧
      0 < radius p x ∧ radius p x < π ∧ x = meridian p u (radius p x) := by
  let t := ⟪p, x⟫_ℝ
  have ht : -1 < t ∧ t < 1 := by
    have hl := (inner_lt_one_iff_real_of_norm_eq_one (x := -p) (by simpa using hp) hx).2 hs.symm
    rw [inner_neg_left] at hl
    exact ⟨by linarith, (inner_lt_one_iff_real_of_norm_eq_one hp hx).2 hn.symm⟩
  let v := x - t • p
  have hvnorm : ‖v‖ = √(1 - t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg v)]
    congr 1
    simp only [v, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      hp, hx, mul_one, sq_abs]
    rw [show ⟪x, p⟫_ℝ = t from real_inner_comm p x]
    ring
  have hw : 0 < 1 - t ^ 2 := by nlinarith [mul_pos (show 0 < 1 + t by linarith [ht.1]) (show 0 < 1 - t by linarith [ht.2])]
  have hv : v ≠ 0 := norm_pos_iff.mp (hvnorm ▸ Real.sqrt_pos.mpr hw)
  have hpu : ⟪p, v⟫_ℝ = 0 := by
    simp [v, t, inner_sub_right, real_inner_smul_right, hp]
  refine ⟨NormedSpace.normalize v, NormedSpace.norm_normalize hv, ?_, ?_, ?_, ?_⟩
  · simp [NormedSpace.normalize, real_inner_smul_right, hpu]
  · exact arccos_pos.mpr (by linarith [ht.1])
  · exact arccos_lt_pi.mpr (by linarith [ht.2])
  · rw [meridian, radius, cos_arccos (by linarith [ht.2]) (by linarith [ht.1]),
      sin_arccos, neg_sq, neg_neg, ← hvnorm, NormedSpace.normalize, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    dsimp [v, t]
    module

private theorem turning_nonneg {η r : ℝ} (hη : 0 ≤ η) (hr : r ∈ Icc 0 π) :
    0 ≤ turning η r := arctan_nonneg.mpr (mul_nonneg hη (sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2))

private theorem turning_pos {η r : ℝ} (hη : 0 < η) (hr : r ∈ Ioo 0 π) :
    0 < turning η r := arctan_pos.mpr (mul_pos hη (sin_pos_of_pos_of_lt_pi hr.1 hr.2))

private theorem signed_bound {η r : ℝ} (hη : 0 ≤ η) (hr : r ∈ Icc 0 π) :
    |r - turning η r| ≤ π := by
  have ha := turning_nonneg hη hr
  have hb := arctan_lt_pi_div_two (η * sin r)
  change turning η r < π / 2 at hb
  rw [abs_le]
  constructor <;> linarith [hr.1, hr.2, pi_pos]

/-- The exact unsigned radius recurrence, including both fixed poles. -/
private theorem radius_step {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    {η : ℝ} (hη : 0 ≤ η) : radius p (step p η x) = radialStep η (radius p x) := by
  by_cases hn : x = p
  · subst x
    rw [(step_fixed_iff hp hp η).2 (Or.inr (Or.inl rfl))]
    simp [radius, hp, radialStep, turning]
  by_cases hs : x = -p
  · subst x
    rw [(step_fixed_iff hp hx η).2 (Or.inr (Or.inr rfl))]
    simp [radius, inner_neg_right, hp, radialStep, turning]
  obtain ⟨u, hu, hpu, hr₀, hrπ, hmer⟩ := exists_meridian hp hx hn hs
  conv_lhs => rw [hmer, step_meridian hp hu hpu]
  unfold radius at *
  rw [meridian_height hp hpu, neg_neg, ← cos_abs,
    arccos_cos (abs_nonneg _) (signed_bound hη ⟨hr₀.le, hrπ.le⟩)]
  rfl

/-- For positive steps at most two, every interior radius strictly decreases. -/
theorem radialStep_lt_self {η r : ℝ} (hη : 0 < η) (h₂ : η ≤ 2) (hr : r ∈ Ioo 0 π) :
    radialStep η r < r := by
  have ha := turning_pos hη hr
  have hb : turning η r < 2 * r := by
    calc
      turning η r ≤ η * sin r := arctan_le_self (by positivity [sin_pos_of_pos_of_lt_pi hr.1 hr.2])
      _ < η * r := mul_lt_mul_of_pos_left (sin_lt hr.1) hη
      _ ≤ 2 * r := mul_le_mul_of_nonneg_right h₂ hr.1.le
  rw [radialStep, abs_lt]
  constructor <;> linarith

private theorem reversalRadius_bounds {η : ℝ} (hη : 1 < η) :
    0 < reversalRadius η ∧ reversalRadius η < π / 2 := by
  have hpos : 0 < η := by linarith
  exact ⟨arccos_pos.mpr ((div_lt_one hpos).mpr hη), arccos_lt_pi_div_two.mpr (by positivity)⟩

/-- The turn is larger than the radius precisely inside the reversing band. -/
private theorem turning_gt_radius_iff {η r : ℝ} (hη : 1 < η) (hr : r ∈ Ioo 0 π) :
    r < turning η r ↔ r < reversalRadius η := by
  have hb := reversalRadius_bounds hη
  have he : 0 < η := by linarith
  by_cases h : r < π / 2
  · have hc : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [hr.1, pi_pos], h⟩
    have hs := sin_pos_of_pos_of_lt_pi hr.1 hr.2
    have hcos : cos (reversalRadius η) = 1 / η :=
      cos_arccos (by linarith [show 0 < 1 / η by positivity]) ((div_le_one he).mpr hη.le)
    have ht : arctan (tan r) = r := arctan_tan (by linarith [hr.1, pi_pos]) h
    have hcomp : r < turning η r ↔ 1 / η < cos r := by
      calc
        r < turning η r ↔ tan r < η * sin r := by
          exact (congrArg (fun z => z < turning η r) ht).symm.to_iff.trans arctan_lt_arctan_iff
        _ ↔ 1 / η < cos r := by
          rw [tan_eq_sin_div_cos, div_lt_iff₀ hc, div_lt_iff₀ he]
          constructor <;> intro hlt
          · by_contra! hle
            have := mul_le_mul_of_nonneg_right hle hs.le
            nlinarith only [hlt, this]
          · have := mul_lt_mul_of_pos_right hlt hs
            nlinarith only [this]
    rw [hcomp, ← hcos]
    have hm : reversalRadius η ∈ Icc 0 π := ⟨hb.1.le, by linarith [hb.2, pi_pos]⟩
    constructor
    · intro hh
      by_contra! hn
      exact (not_lt_of_ge (strictAntiOn_cos.antitoneOn hm ⟨hr.1.le, hr.2.le⟩ hn)) hh
    · exact strictAntiOn_cos ⟨hr.1.le, hr.2.le⟩ hm
  · have ha := arctan_lt_pi_div_two (η * sin r)
    change turning η r < π / 2 at ha
    constructor <;> intro hh <;> linarith [hb.2]

private theorem turning_at_reversal {η : ℝ} (hη : 1 < η) :
    turning η (reversalRadius η) = reversalRadius η := by
  have hr := reversalRadius_bounds hη
  have he : 0 < η := by linarith
  have hc : cos (reversalRadius η) = 1 / η :=
    cos_arccos (by linarith [show 0 < 1 / η by positivity]) ((div_le_one he).mpr hη.le)
  have ht : arctan (tan (reversalRadius η)) = reversalRadius η :=
    arctan_tan (by linarith [hr.1, pi_pos]) hr.2
  calc
    turning η (reversalRadius η) = arctan (tan (reversalRadius η)) := by
      unfold turning
      rw [tan_eq_sin_div_cos, hc, div_div_eq_mul_div, div_one, mul_comm]
    _ = reversalRadius η := ht


/-- The reversing band is invariant and every step on it changes side. -/
private theorem radialStep_inner {η r : ℝ} (hη : 1 < η) (hr : r ∈ Ioo 0 (reversalRadius η)) :
    radialStep η r = turning η r - r ∧ radialStep η r ∈ Ioo 0 (reversalRadius η) := by
  have hb := reversalRadius_bounds hη
  have hrπ : r < π := by linarith [hr.2, hb.2, pi_pos]
  have ha := (turning_gt_radius_iff hη ⟨hr.1, hrπ⟩).2 hr.2
  have he : 0 < η := by linarith
  have hlt : turning η r < reversalRadius η := by
    rw [← turning_at_reversal hη]
    exact arctan_strictMono (mul_lt_mul_of_pos_left
      (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hr.1, pi_pos]) hb.2.le hr.2) he)
  rw [radialStep, abs_of_neg (sub_neg.mpr ha), neg_sub]
  exact ⟨rfl, by constructor <;> linarith [hr.1]⟩

private theorem radius_bounds {p x : E} : radius p x ∈ Icc 0 π :=
  ⟨arccos_nonneg _, arccos_le_pi _⟩

private theorem height_bounds {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    |⟪p, x⟫_ℝ| ≤ 1 := by
  simpa [hp, hx] using abs_real_inner_le_norm p x

private theorem radius_eq_zero_iff {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    radius p x = 0 ↔ x = -p := by
  rw [radius, arccos_eq_zero]
  have hb := abs_le.mp (height_bounds hp hx)
  have hp' : ‖-p‖ = 1 := by simpa using hp
  constructor
  · intro h
    have ht : ⟪-p, x⟫_ℝ = 1 := by rw [inner_neg_left]; linarith [hb.1]
    exact ((inner_eq_one_iff_of_norm_eq_one hp' hx).mp ht).symm
  · rintro rfl
    simp [inner_neg_right, hp]

private theorem radius_lt_pi_iff {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    radius p x < π ↔ x ≠ p := by
  rw [radius, arccos_lt_pi]
  exact (by
    constructor
    · intro h hxp
      subst x
      simp [hp] at h
    · intro h
      have := (inner_lt_one_iff_real_of_norm_eq_one hp hx).mpr h.symm
      linarith)

private theorem orbit_unit {p x : E} (hx : ‖x‖ = 1) (η : ℝ) (n : ℕ) :
    ‖(step p η)^[n] x‖ = 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_geometry (p := p) ih η).2.2.1

private theorem radius_iterate {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    radius p ((step p η)^[n] x) = (radialStep η)^[n] (radius p x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      radius_step hp (orbit_unit hx η n) hη, ih]

private theorem radialStep_zero (η : ℝ) : radialStep η 0 = 0 := by simp [radialStep, turning]

private theorem continuous_radialStep (η : ℝ) : Continuous (radialStep η) := by
  unfold radialStep turning
  exact (continuous_id.sub (continuous_arctan.comp (continuous_const.mul continuous_sin))).abs

/-- Every orbit with positive step at most two and starting radius strictly less
than pi converges to zero in radius. -/
private theorem radial_tendsto_zero {η r : ℝ} (hη : 0 < η) (h₂ : η ≤ 2)
    (hr : r ∈ Ico 0 π) : Tendsto (fun n : ℕ => (radialStep η)^[n] r) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n => (radialStep η)^[n] r
  have hsucc (n : ℕ) : a (n + 1) = radialStep η (a n) := Function.iterate_succ_apply' ..
  have hmem : ∀ n, a n ∈ Ico 0 π := by
    intro n
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [hsucc]
      by_cases h : a n = 0
      · simpa [h, radialStep_zero] using (show (0 : ℝ) ∈ Ico 0 π from ⟨le_rfl, pi_pos⟩)
      · exact ⟨abs_nonneg _, (radialStep_lt_self hη h₂ ⟨lt_of_le_of_ne ih.1 (Ne.symm h), ih.2⟩).trans ih.2⟩
  have hanti : Antitone a := antitone_nat_of_succ_le fun n => by
    rw [hsucc]
    by_cases h : a n = 0
    · simp [h, radialStep_zero]
    · exact (radialStep_lt_self hη h₂ ⟨lt_of_le_of_ne (hmem n).1 (Ne.symm h), (hmem n).2⟩).le
  have hlim := tendsto_atTop_ciInf hanti (show BddBelow (range a) from ⟨0, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩)
  have hl₀ : 0 ≤ ⨅ n, a n := le_ciInf fun n => (hmem n).1
  have hlπ : (⨅ n, a n) < π := (hanti.le_of_tendsto hlim 0).trans_lt hr.2
  have hfixed : radialStep η (⨅ n, a n) = ⨅ n, a n := by
    have hs := (continuous_radialStep η).continuousAt.tendsto.comp hlim
    have ht := hlim.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique (by simpa only [Function.comp_def, ← hsucc] using hs) ht
  have hz : (⨅ n, a n) = 0 := by
    by_contra h
    exact (radialStep_lt_self hη h₂ ⟨lt_of_le_of_ne hl₀ (Ne.symm h), hlπ⟩).ne hfixed
  simpa [hz] using hlim

/-- For a positive step at most two, every nonnorth unit starting point converges
in the ambient norm to the south pole, including a start at that pole. -/
theorem tendsto_south {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hn : x ≠ p)
    {η : ℝ} (hη : 0 < η) (h₂ : η ≤ 2) :
    Tendsto (fun n : ℕ => (step p η)^[n] x) atTop (𝓝 (-p)) := by
  have hr := radial_tendsto_zero hη h₂ ⟨radius_bounds.1, (radius_lt_pi_iff hp hx).mpr hn⟩
  have hrad : Tendsto (fun n : ℕ => radius p ((step p η)^[n] x)) atTop (𝓝 0) := by
    simpa only [radius_iterate hp hx hη.le] using hr
  have hcos : Tendsto (fun n : ℕ => cos (radius p ((step p η)^[n] x))) atTop (𝓝 (cos 0)) :=
    continuous_cos.continuousAt.tendsto.comp hrad
  have hdist (n : ℕ) : dist ((step p η)^[n] x) (-p) =
      √(2 - 2 * cos (radius p ((step p η)^[n] x))) := by
    have hu := orbit_unit (p := p) hx η n
    have hb := abs_le.mp (height_bounds hp hu)
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_neg,
      inner_neg_right, hu, hp, radius, cos_arccos (by linarith [hb.2]) (by linarith [hb.1])]
    rw [real_inner_comm p ((step p η)^[n] x)]
    ring_nf
  rw [tendsto_iff_dist_tendsto_zero]
  have hs := (continuous_const.sub (continuous_const.mul continuous_id) :
      Continuous (fun z : ℝ => 2 - 2 * z)).sqrt.tendsto (cos 0)
  have ht := hs.comp hcos
  change Tendsto (fun n : ℕ => √(2 - 2 * cos (radius p ((step p η)^[n] x)))) atTop
    (𝓝 (√(2 - 2 * cos 0))) at ht
  simpa only [← hdist, cos_zero, mul_one, sub_self, sqrt_zero] using ht

/-- The increasing outer branch of the unsigned step. -/
def outerStep (η r : ℝ) : ℝ := r - turning η r

private theorem outerStep_eq_radial {η r : ℝ} (hη : 1 < η)
    (hr : r ∈ Icc (reversalRadius η) π) : radialStep η r = outerStep η r := by
  have h := reversalRadius_bounds hη
  by_cases he : r = π
  · simp [he, radialStep, outerStep, turning, abs_of_nonneg pi_pos.le]
  · exact abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt fun hh =>
      (not_lt_of_ge hr.1) ((turning_gt_radius_iff hη ⟨h.1.trans_le hr.1, lt_of_le_of_ne hr.2 he⟩).mp hh)))

/-- The outer branch is strictly increasing and has exactly the full radial
interval as its image. -/
theorem outerStep_bijective {η : ℝ} (hη : 1 < η) :
    StrictMonoOn (outerStep η) (Icc (reversalRadius η) π) ∧
      BijOn (outerStep η) (Icc (reversalRadius η) π) (Icc 0 π) := by
  have hb := reversalRadius_bounds hη
  have he : 0 < η := by linarith
  have hπ : reversalRadius η ≤ π := by linarith [hb.2, pi_pos]
  have hc : Continuous (outerStep η) :=
    continuous_id.sub (continuous_arctan.comp (continuous_const.mul continuous_sin))
  have hl : outerStep η (reversalRadius η) = 0 := by simp [outerStep, turning_at_reversal hη]
  have hu : outerStep η π = π := by simp [outerStep, turning]
  have hcos : cos (reversalRadius η) = 1 / η :=
    cos_arccos (by linarith [show 0 < 1 / η by positivity]) ((div_le_one he).mpr hη.le)
  have hm : StrictMonoOn (outerStep η) (Icc (reversalRadius η) π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (outerStep η) (1 - (η * cos x) / (1 + (η * sin x) ^ 2)) x := by
      have ha := ((hasDerivAt_sin x).const_mul η).arctan
      convert (hasDerivAt_id x).sub ha using 1 <;> first | rfl | simp [div_eq_mul_inv, mul_comm]
    rw [hd.deriv, sub_pos, div_lt_one (by positivity)]
    have hlt : cos x < 1 / η := hcos ▸ strictAntiOn_cos
      ⟨hb.1.le, hπ⟩ ⟨hb.1.le.trans hx.1.le, hx.2.le⟩ hx.1
    have hmul := (lt_div_iff₀ he).mp hlt
    nlinarith [sq_nonneg (η * sin x)]
  refine ⟨hm, ⟨?_, hm.injOn, ?_⟩⟩
  · intro x hx
    exact ⟨hl ▸ hm.monotoneOn ⟨le_rfl, hπ⟩ hx hx.1,
      hu ▸ hm.monotoneOn hx ⟨hπ, le_rfl⟩ hx.2⟩
  · intro y hy
    exact intermediate_value_Icc hπ hc.continuousOn (by simpa [hl, hu] using hy)


/-- Successive preimages of zero under the outer branch. -/
def arrivalRadius (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Function.invFunOn (outerStep η) (Icc (reversalRadius η) π) (arrivalRadius η n)

private theorem arrivalRadius_data {η : ℝ} (hη : 1 < η) :
    (∀ n, arrivalRadius η n ∈ Ico 0 π) ∧
      (∀ n, arrivalRadius η (n + 1) ∈ Icc (reversalRadius η) π ∧
        outerStep η (arrivalRadius η (n + 1)) = arrivalRadius η n) := by
  have hb := reversalRadius_bounds hη
  have hs := (outerStep_bijective hη).2.surjOn
  have h : ∀ n, arrivalRadius η n ∈ Ico 0 π := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, pi_pos⟩
    | succ n ih =>
      have hp := Function.invFunOn_pos (hs ⟨ih.1, ih.2.le⟩)
      change arrivalRadius η (n + 1) ∈ Icc (reversalRadius η) π ∧
        outerStep η (arrivalRadius η (n + 1)) = arrivalRadius η n at hp
      refine ⟨hb.1.le.trans hp.1.1, lt_of_le_of_ne hp.1.2 ?_⟩
      intro hπ
      rw [hπ, outerStep, turning, sin_pi, mul_zero, arctan_zero, sub_zero] at hp
      exact ih.2.ne hp.2.symm
  refine ⟨h, fun n => ?_⟩
  exact Function.invFunOn_pos (hs ⟨(h n).1, (h n).2.le⟩)

private theorem arrivalRadius_one {η : ℝ} (hη : 1 < η) :
    arrivalRadius η 1 = reversalRadius η := by
  have hb := reversalRadius_bounds hη
  have h := (arrivalRadius_data hη).2 0
  apply (outerStep_bijective hη).2.injOn h.1 ⟨le_rfl, by linarith [hb.2, pi_pos]⟩
  rw [h.2, arrivalRadius, outerStep, turning_at_reversal hη, sub_self]

private theorem arrivalRadius_radial {η : ℝ} (hη : 1 < η) (n : ℕ) :
    radialStep η (arrivalRadius η (n + 1)) = arrivalRadius η n := by
  have h := (arrivalRadius_data hη).2 n
  rw [outerStep_eq_radial hη h.1, h.2]

/-- The exceptional arrival latitudes increase strictly from zero to π. -/
theorem arrivalRadius_increases {η : ℝ} (hη : 1 < η) :
    StrictMono (arrivalRadius η) ∧ Tendsto (arrivalRadius η) atTop (𝓝 π) := by
  have h := arrivalRadius_data hη
  have he : 0 < η := by linarith
  have hb := reversalRadius_bounds hη
  have hm : StrictMono (arrivalRadius η) := strictMono_nat_of_lt_succ fun n => by
    have ha := turning_pos he ⟨hb.1.trans_le (h.2 n).1.1, (h.1 (n+1)).2⟩
    have hh := (h.2 n).2
    unfold outerStep at hh
    linarith
  have hl := tendsto_atTop_ciSup hm.monotone
    (show BddAbove (range (arrivalRadius η)) from ⟨π, by rintro _ ⟨n,rfl⟩; exact (h.1 n).2.le⟩)
  have hlπ : (⨆ n, arrivalRadius η n) ≤ π := ciSup_le fun n => (h.1 n).2.le
  have hl₀ : 0 < (⨆ n, arrivalRadius η n) := by
    have h₁ := hm.monotone.ge_of_tendsto hl 1
    rw [arrivalRadius_one hη] at h₁
    exact hb.1.trans_le h₁
  have hc : Continuous (outerStep η) :=
    continuous_id.sub (continuous_arctan.comp (continuous_const.mul continuous_sin))
  have hfixed : outerStep η (⨆ n, arrivalRadius η n) = (⨆ n, arrivalRadius η n) := by
    have ht := hc.continuousAt.tendsto.comp (hl.comp (tendsto_add_atTop_nat 1))
    apply tendsto_nhds_unique _ hl
    simpa only [Function.comp_def, (fun n => (h.2 n).2 : ∀ n, _)] using ht
  have hπ : (⨆ n, arrivalRadius η n) = π := by
    by_contra hh
    have ht := turning_pos he ⟨hl₀, lt_of_le_of_ne hlπ hh⟩
    unfold outerStep at hfixed
    linarith
  exact ⟨hm, by simpa [hπ] using hl⟩

private theorem radial_invariant {η : ℝ} (hη : 1 < η) {r : ℝ}
    (hr : r ∈ Ioo 0 (reversalRadius η)) (n : ℕ) :
    (radialStep η)^[n] r ∈ Ioo 0 (reversalRadius η) := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (radialStep_inner hη ih).2

private theorem iterate_arrivalRadius {η : ℝ} (hη : 1 < η) (k n : ℕ) (hn : n ≤ k) :
    (radialStep η)^[n] (arrivalRadius η k) = arrivalRadius η (k - n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply, arrivalRadius_radial hη, ih j (by omega)]
    congr 1
    omega

private theorem outerStep_maps_band {η r : ℝ} (hη : 1 < η) (k : ℕ)
    (hr : r ∈ Ioo (arrivalRadius η (k+1)) (arrivalRadius η (k+2))) :
    radialStep η r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1)) := by
  have h := arrivalRadius_data hη
  have hm := (outerStep_bijective hη).1
  have hr' : r ∈ Icc (reversalRadius η) π :=
    ⟨(h.2 k).1.1.trans hr.1.le, hr.2.le.trans (h.1 (k+2)).2.le⟩
  rw [outerStep_eq_radial hη hr']
  exact ⟨(h.2 k).2 ▸ hm (h.2 k).1 hr' hr.1,
    (h.2 (k+1)).2 ▸ hm hr' (h.2 (k+1)).1 hr.2⟩

private theorem iterate_band {η r : ℝ} (hη : 1 < η) (k n : ℕ) (hn : n ≤ k)
    (hr : r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1))) :
    (radialStep η)^[n] r ∈ Ioo (arrivalRadius η (k-n)) (arrivalRadius η (k-n+1)) := by
  induction n generalizing k r with
  | zero => simpa using hr
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply]
    simpa only [Nat.succ_sub_succ_eq_sub] using
      ih j (by omega) (outerStep_maps_band hη j hr)

/-- The exceptional latitudes and their intervening bands exhaust every radius below π. -/
private theorem arrivalRadius_cover {η r : ℝ} (hη : 1 < η) (hr : r ∈ Ico 0 π) :
    (∃ k, r = arrivalRadius η k) ∨
      ∃ k, r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1)) := by
  have h := arrivalRadius_increases hη
  have hex : ∃ n, r < arrivalRadius η n := (h.2.eventually (eventually_gt_nhds hr.2)).exists
  let n := Nat.find hex
  have hn : r < arrivalRadius η n := Nat.find_spec hex
  have hn₀ : n ≠ 0 := by
    intro hh
    rw [hh, arrivalRadius] at hn
    exact (not_lt_of_ge hr.1) hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hk' : arrivalRadius η k ≤ r := le_of_not_gt (Nat.find_min hex (by omega))
  rcases eq_or_lt_of_le hk' with he | he
  · exact Or.inl ⟨k,he.symm⟩
  · exact Or.inr ⟨k,he, by simpa [hk] using hn⟩

/-- A radius strictly between consecutive exceptional latitudes first enters
the reversing interval at the lower index, and remains there thereafter. -/
theorem first_inner_entry {η r : ℝ} (hη : 1 < η) (k : ℕ)
    (hr : r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1))) :
    (∀ n < k, reversalRadius η < (radialStep η)^[n] r) ∧
      (∀ n, (radialStep η)^[k+n] r ∈ Ioo 0 (reversalRadius η)) := by
  have hm := (arrivalRadius_increases hη).1
  constructor
  · intro n hn
    have h := iterate_band hη k n hn.le hr
    rw [← arrivalRadius_one hη]
    exact (hm.monotone (by omega : 1 ≤ k-n)).trans_lt h.1
  · intro n
    have he := iterate_band hη k k le_rfl hr
    rw [Nat.sub_self, zero_add, arrivalRadius, arrivalRadius_one hη] at he
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact radial_invariant hη he n

/-- The first finite arrival at radius zero is exactly the inverse-branch
latitude indexed by its arrival time, including index zero. -/
private theorem first_south_radius_iff {η r : ℝ} (hη : 1 < η) (hr : r ∈ Ico 0 π) (k : ℕ) :
    ((radialStep η)^[k] r = 0 ∧ ∀ n < k, (radialStep η)^[n] r ≠ 0) ↔
      r = arrivalRadius η k := by
  have hm := (arrivalRadius_increases hη).1
  have hb := reversalRadius_bounds hη
  have hfirst (j : ℕ) :
      (radialStep η)^[j] (arrivalRadius η j) = 0 ∧
        ∀ n < j, (radialStep η)^[n] (arrivalRadius η j) ≠ 0 := by
    constructor
    · simp [iterate_arrivalRadius hη j j le_rfl, arrivalRadius]
    · intro n hn
      rw [iterate_arrivalRadius hη j n hn.le]
      change arrivalRadius η (j-n) ≠ arrivalRadius η 0
      exact (hm (by omega : 0 < j-n)).ne'
  constructor
  · intro hk
    rcases arrivalRadius_cover hη hr with ⟨j,hj⟩ | ⟨j,hj⟩
    · subst r
      have h := hfirst j
      have : k = j := by
        rcases lt_trichotomy k j with hlt | he | hlt
        · exact False.elim (h.2 k hlt hk.1)
        · exact he
        · exact False.elim (hk.2 j hlt h.1)
      rw [this]
    · have hi := first_inner_entry hη j hj
      by_cases hkj : k < j
      · exact False.elim ((not_lt_of_ge (hk.1.trans_lt hb.1).le) (hi.1 k hkj))
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hkj)
        exact False.elim ((hi.2 n).1.ne' hk.1)
  · rintro rfl
    exact hfirst k


/-- First arrival at the actual south pole is indexed by the scalar inverse
recursion. -/
theorem first_south_iff {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) {η : ℝ} (hη : 1 < η) (k : ℕ) :
    ((step p η)^[k] x = -p ∧ ∀ n < k, (step p η)^[n] x ≠ -p) ↔
      radius p x = arrivalRadius η k := by
  have he : 0 ≤ η := by linarith
  have hr : radius p x ∈ Ico 0 π := ⟨radius_bounds.1, (radius_lt_pi_iff hp hx).mpr hn⟩
  have heq (n : ℕ) : (step p η)^[n] x = -p ↔ (radialStep η)^[n] (radius p x) = 0 := by
    rw [← radius_iterate hp hx he, radius_eq_zero_iff hp (orbit_unit hx η n)]
  simp only [ne_eq, heq]
  exact first_south_radius_iff hη hr k

/-- The critical latitude expressed as a distance to the south pole. -/
def criticalRadius (η : ℝ) : ℝ := arccos (-criticalHeight η)

private theorem radius_meridian {p u : E} (hp : ‖p‖ = 1) (hpu : ⟪p, u⟫_ℝ = 0)
    {r : ℝ} (hr : r ∈ Icc 0 π) : radius p (meridian p u r) = r := by
  rw [radius, meridian_height hp hpu, neg_neg, arccos_cos hr.1 hr.2]

private theorem turning_strictMono_inner {η : ℝ} (hη : 1 < η) :
    StrictMonoOn (turning η) (Icc 0 (reversalRadius η)) := by
  intro a ha b hb hab
  exact arctan_strictMono (mul_lt_mul_of_pos_left
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, pi_pos])
      (hb.2.trans (reversalRadius_bounds hη).2.le) hab) (by linarith))

private theorem criticalRadius_data {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η : ℝ} (hη : 2 < η) :
    0 < criticalRadius η ∧ 2 * criticalRadius η < reversalRadius η ∧
      turning η (criticalRadius η) = 2 * criticalRadius η := by
  let q := criticalRadius η
  let c := criticalHeight η
  have hc := critical_two_cycle hp hu hpu hη
  have hq₀ : 0 < q := arccos_pos.mpr (by linarith [hc.1])
  have hqπ : q < π := arccos_lt_pi.mpr (by linarith [hc.2.1])
  have hη₁ : 1 < η := by linarith
  have hη₀ : 0 ≤ η := by linarith
  have hx : radius p (c • p + √(1-c^2) • u) = q := by
    unfold radius
    rw [hc.2.2.2.2.1]
    rfl
  have hy : radius p (c • p - √(1-c^2) • u) = q := by
    unfold radius
    rw [hc.2.2.2.2.2.1]
    rfl
  have hf := radius_step hp hc.2.2.1 hη₀
  change radius p (step p η (c • p + √(1-c^2) • u)) =
    radialStep η (radius p (c • p + √(1-c^2) • u)) at hf
  rw [hc.2.2.2.2.2.2.2.1, hx, hy] at hf
  have hqi : q < reversalRadius η := by
    by_contra! h
    rw [outerStep_eq_radial hη₁ ⟨h,hqπ.le⟩, outerStep] at hf
    have ht := turning_pos (by linarith : 0 < η) ⟨hq₀,hqπ⟩
    linarith
  have hturn : turning η q = 2*q := by
    rw [(radialStep_inner hη₁ ⟨hq₀,hqi⟩).1] at hf
    linarith
  have ht := turning_strictMono_inner hη₁ ⟨hq₀.le,hqi.le⟩
    ⟨(reversalRadius_bounds hη₁).1.le,le_rfl⟩ hqi
  rw [hturn, turning_at_reversal hη₁] at ht
  exact ⟨hq₀,ht,hturn⟩

private theorem inner_comparison {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η r : ℝ} (hη : 2 < η)
    (hr : r ∈ Ioo 0 (reversalRadius η)) :
    (radialStep η r < r ↔ criticalRadius η < r) ∧
      (radialStep η r = r ↔ r = criticalRadius η) ∧
      (r < radialStep η r ↔ r < criticalRadius η) := by
  have h₁ : 1 < η := by linarith
  have hb := reversalRadius_bounds h₁
  have hrπ : r < π := by linarith [hr.2,hb.2,pi_pos]
  let x := meridian p u r
  have hx := meridian_unit hp hu hpu r
  have hrad : radius p x = r := radius_meridian hp hpu ⟨hr.1.le,hrπ.le⟩
  have hn : x ≠ p := (radius_lt_pi_iff hp hx).mp (by rw [hrad]; exact hrπ)
  have hs : x ≠ -p := fun h => hr.1.ne' (hrad.symm.trans ((radius_eq_zero_iff hp hx).mpr h))
  have hcomp := height_comparison hp hx hn hs hη
  have hrad' := radius_step hp hx (by linarith : 0 ≤ η)
  rw [hrad] at hrad'
  have hmono : StrictMonoOn (fun t : ℝ => -cos t) (Icc 0 π) := by
    intro a ha b hb hab
    exact neg_lt_neg (strictAntiOn_cos ha hb hab)
  have hq := criticalRadius_data hp hu hpu hη
  have hcycle := critical_two_cycle hp hu hpu hη
  have hqπ : criticalRadius η ≤ π := arccos_le_pi _
  have hqheight : -cos (criticalRadius η) = criticalHeight η := by
    unfold criticalRadius
    rw [cos_arccos (by linarith [hcycle.2.1]) (by linarith [hcycle.1]),neg_neg]
  have hg : radialStep η r ∈ Icc 0 π := ⟨abs_nonneg _,signed_bound (by linarith) ⟨hr.1.le,hrπ.le⟩⟩
  have hheight : ⟪p, step p η x⟫_ℝ = -cos (radialStep η r) := by
    rw [← hrad']
    have h := abs_le.mp (height_bounds hp (step_geometry (p := p) hx η).2.2.1)
    rw [radius,cos_arccos (by linarith [h.2]) (by linarith [h.1]), neg_neg]
  change (_ < _ ↔ _ < _) ∧ (_ = _ ↔ _ = _) ∧ (_ < _ ↔ _ < _) at hcomp
  rw [hheight, meridian_height hp hpu, ← hqheight] at hcomp
  exact ⟨(hmono.lt_iff_lt hg ⟨hr.1.le,hrπ.le⟩).symm.trans
      (hcomp.1.trans (hmono.lt_iff_lt ⟨hq.1.le,hqπ⟩ ⟨hr.1.le,hrπ.le⟩)),
    (hmono.injOn.eq_iff hg ⟨hr.1.le,hrπ.le⟩).symm.trans
      (hcomp.2.1.trans (hmono.injOn.eq_iff ⟨hr.1.le,hrπ.le⟩ ⟨hq.1.le,hqπ⟩)),
    (hmono.lt_iff_lt ⟨hr.1.le,hrπ.le⟩ hg).symm.trans
      (hcomp.2.2.trans (hmono.lt_iff_lt ⟨hr.1.le,hrπ.le⟩ ⟨hq.1.le,hqπ⟩))⟩

private theorem inner_distance_decreases {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η r : ℝ} (hη : 2 < η)
    (hr : r ∈ Ioo 0 (reversalRadius η)) (hne : r ≠ criticalRadius η) :
    |radialStep η r - criticalRadius η| < |r - criticalRadius η| := by
  let q := criticalRadius η
  have h₁ : 1 < η := by linarith
  have hc := criticalRadius_data hp hu hpu hη
  have hq : q ∈ Icc 0 (reversalRadius η) := ⟨hc.1.le, by linarith [hc.1,hc.2.1]⟩
  have hcomp := inner_comparison hp hu hpu hη hr
  have hm := turning_strictMono_inner h₁
  have hg := (radialStep_inner h₁ hr).1
  rcases lt_or_gt_of_ne hne with h | h
  · have hgt := hcomp.2.2.mpr h
    have ht := hm ⟨hr.1.le,hr.2.le⟩ hq h
    rw [hc.2.2] at ht
    rw [abs_of_neg (sub_neg.mpr h),abs_lt]
    rw [hg] at *
    constructor <;> linarith
  · have hlt := hcomp.1.mpr h
    have ht := hm hq ⟨hr.1.le,hr.2.le⟩ h
    rw [hc.2.2] at ht
    rw [abs_of_pos (sub_pos.mpr h),abs_lt]
    rw [hg] at *
    constructor <;> linarith

/-- Supercritical radii in the invariant reversing interval converge to the
radius of the frozen two-cycle. The existing transverse direction supplies
the unit points for the height comparison. -/
private theorem inner_tendsto_critical {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η r : ℝ} (hη : 2 < η)
    (hr : r ∈ Ioo 0 (reversalRadius η)) :
    Tendsto (fun n : ℕ => (radialStep η)^[n] r) atTop (𝓝 (criticalRadius η)) := by
  let a : ℕ → ℝ := fun n => (radialStep η)^[n] r
  let q := criticalRadius η
  let d : ℕ → ℝ := fun n => |a n - q|
  have h₁ : 1 < η := by linarith
  have hq := criticalRadius_data hp hu hpu hη
  have ha (n : ℕ) : a n ∈ Ioo 0 (reversalRadius η) := radial_invariant h₁ hr n
  have hsucc (n : ℕ) : a (n+1) = radialStep η (a n) := Function.iterate_succ_apply' ..
  have hanti : Antitone d := antitone_nat_of_succ_le fun n => by
    change |a (n+1)-q| ≤ |a n-q|
    rw [hsucc]
    by_cases he : a n = q
    · rw [(inner_comparison hp hu hpu hη (ha n)).2.1.mpr he]
    · exact (inner_distance_decreases hp hu hpu hη (ha n) he).le
  let l := ⨅ n, d n
  have hlim : Tendsto d atTop (𝓝 l) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n,rfl⟩; exact abs_nonneg _⟩
  have hcompact : ∃ L U : ℝ, 0 < L ∧ U < reversalRadius η ∧
      ∃ N : ℕ, ∀ n, a (n+N) ∈ Icc L U := by
    by_cases h : ∃ N, a N < q
    · obtain ⟨N,hN⟩ := h
      have hdq : d N < q := by
        change |a N-q| < q
        rw [abs_of_neg (sub_neg.mpr hN)]
        linarith [(ha N).1]
      refine ⟨q-d N,q+d N,by linarith,by linarith [hq.2.1],N,?_⟩
      intro n
      have hd : d (n+N) ≤ d N := hanti (by omega)
      change |a (n+N)-q| ≤ d N at hd
      have hbounds := abs_le.mp hd
      exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
    · push Not at h
      have han : Antitone a := antitone_nat_of_succ_le fun n => by
        rw [hsucc]
        rcases lt_or_eq_of_le (h n) with hlt | he
        · exact ((inner_comparison hp hu hpu hη (ha n)).1.mpr hlt).le
        · exact le_of_eq ((inner_comparison hp hu hpu hη (ha n)).2.1.mpr he.symm)
      exact ⟨q,r,hq.1,hr.2,0,fun n => ⟨by simpa using h n, by exact han (Nat.zero_le n)⟩⟩
  obtain ⟨L,U,hL,hU,N,hN⟩ := hcompact
  obtain ⟨v,hv,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hN
  have hv' : v ∈ Ioo 0 (reversalRadius η) := ⟨hL.trans_le hv.1,hv.2.trans_lt hU⟩
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hindex : Tendsto (fun n => φ n+N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφtop
  have hdist : |v-q| = l := by
    have ht' := ((continuous_id.sub continuous_const).abs :
      Continuous (fun z : ℝ => |z-q|)).continuousAt.tendsto.comp ht
    exact tendsto_nhds_unique ht' (hlim.comp hindex)
  have hdist' : |radialStep η v-q| = l := by
    have ht' := (((continuous_radialStep η).sub continuous_const).abs :
      Continuous (fun z : ℝ => |radialStep η z-q|)).continuousAt.tendsto.comp ht
    have hl' := hlim.comp ((tendsto_add_atTop_nat 1).comp hindex)
    apply tendsto_nhds_unique ht'
    simpa only [Function.comp_def, Pi.sub_apply, d, hsucc] using hl'
  have he : v = q := by
    by_contra hne
    have hx := inner_distance_decreases hp hu hpu hη hv' hne
    change |radialStep η v-q| < |v-q| at hx
    rw [hdist,hdist'] at hx
    exact (lt_irrefl _) hx
  have hl : l = 0 := by rw [← hdist,he,sub_self,abs_zero]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq, hl, d, a] using hlim


private theorem outer_meridian_iterate {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η r : ℝ} (hη : 1 < η) (k n : ℕ) (hn : n ≤ k)
    (hr : r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1))) :
    (step p η)^[n] (meridian p u r) = meridian p u ((radialStep η)^[n] r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrn := iterate_band hη k n (by omega) hr
    have hm := (arrivalRadius_increases hη).1
    have hrout : (radialStep η)^[n] r ∈ Icc (reversalRadius η) π := by
      refine ⟨?_,hrn.2.le.trans ((arrivalRadius_data hη).1 (k-n+1)).2.le⟩
      rw [← arrivalRadius_one hη]
      exact (hm.monotone (by omega : 1 ≤ k-n)).trans hrn.1.le
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      step_meridian hp hu hpu, outerStep_eq_radial hη hrout]
    rfl

private theorem inner_meridian_iterate {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η r : ℝ} (hη : 1 < η)
    (hr : r ∈ Ioo 0 (reversalRadius η)) (n : ℕ) :
    (step p η)^[n] (meridian p u r) =
      meridian p ((-1 : ℝ)^n • u) ((radialStep η)^[n] r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hunit : ‖(-1 : ℝ)^n • u‖ = 1 := by simp [norm_smul, hu]
    have horth : ⟪p, (-1 : ℝ)^n • u⟫_ℝ = 0 := by
      rw [real_inner_smul_right, hpu, mul_zero]
    have hsgn := (radialStep_inner hη (radial_invariant hη hr n)).1
    rw [Function.iterate_succ_apply', ih, step_meridian hp hunit horth,
      Function.iterate_succ_apply', hsgn]
    rw [show (radialStep η)^[n] r - turning η ((radialStep η)^[n] r) =
      -(turning η ((radialStep η)^[n] r) - (radialStep η)^[n] r) by ring]
    simp only [meridian, cos_neg, sin_neg, smul_smul, pow_succ]
    congr 1
    congr 1
    ring

private theorem tail_meridian {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η r : ℝ} (hη : 1 < η) (k n : ℕ)
    (hr : r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1))) :
    (step p η)^[k+n] (meridian p u r) =
      meridian p ((-1 : ℝ)^n • u) ((radialStep η)^[k+n] r) := by
  have hi := (first_inner_entry hη k hr).2 0
  simp only [Nat.add_zero] at hi
  rw [Nat.add_comm k n, Function.iterate_add_apply,
    outer_meridian_iterate hp hu hpu hη k k le_rfl hr,
    inner_meridian_iterate hp hu hpu hη hi,
    Function.iterate_add_apply]

private theorem tail_radial_limit {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η r : ℝ} (hη : 2 < η) (k : ℕ)
    (hr : r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1))) :
    Tendsto (fun n : ℕ => (radialStep η)^[n] r) atTop (𝓝 (criticalRadius η)) := by
  have h₁ : 1 < η := by linarith
  have hi := (first_inner_entry h₁ k hr).2 0
  simp only [Nat.add_zero] at hi
  have ht := inner_tendsto_critical hp hu hpu hη hi
  have ht' : Tendsto (fun n : ℕ => (radialStep η)^[n+k] r) atTop (𝓝 (criticalRadius η)) := by
    simpa only [Function.iterate_add_apply] using ht
  exact (tendsto_add_atTop_iff_nat k).mp ht'

private theorem continuous_meridian (p u : E) : Continuous (meridian p u) := by
  exact (continuous_cos.neg.smul continuous_const).add (continuous_sin.smul continuous_const)

private theorem critical_meridian {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η : ℝ} (hη : 2 < η) (s : ℝ) :
    meridian p (s • u) (criticalRadius η) =
      criticalHeight η • p + (s * √(1-criticalHeight η^2)) • u := by
  have hc := critical_two_cycle hp hu hpu hη
  unfold meridian criticalRadius
  rw [cos_arccos (by linarith [hc.2.1]) (by linarith [hc.1]), sin_arccos, neg_neg,
    neg_sq, smul_smul, mul_comm]

/-- Away from the finite-arrival radii, a supercritical orbit approaches the
critical two-cycle with the even and odd limits determined by its entry index. -/
private theorem tendsto_two_cycle {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η r : ℝ} (hη : 2 < η) (k : ℕ)
    (hr : r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1))) :
    let c := criticalHeight η
    let w := ((-1 : ℝ)^k * √(1-c^2)) • u
    Tendsto (fun n : ℕ => (step p η)^[2*n] (meridian p u r)) atTop (𝓝 (c • p + w)) ∧
      Tendsto (fun n : ℕ => (step p η)^[2*n+1] (meridian p u r)) atTop (𝓝 (c • p - w)) := by
  have h₁ : 1 < η := by linarith
  have ht := tail_radial_limit hp hu hpu hη k hr
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    (show StrictMono (fun n : ℕ => 2*n) by intro a b hab; change 2*a < 2*b; omega).tendsto_atTop
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp he
  let s : ℝ := (-1)^k
  have hsign (m : ℕ) (hm : k ≤ m) : (-1 : ℝ)^(m-k) = (-1 : ℝ)^m * s := by
    have hpow : (-1 : ℝ)^(m-k) * (-1 : ℝ)^k = (-1 : ℝ)^m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    have hs : s*s = 1 := by
      dsimp [s]
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℝ)^(m-k) = ((-1 : ℝ)^(m-k) * s)*s := by rw [mul_assoc,hs,mul_one]
      _ = _ := by rw [hpow]
  have heven (n : ℕ) : (-1 : ℝ)^(2*n) = 1 := by
    rw [pow_mul]
    norm_num
  have hodd (n : ℕ) : (-1 : ℝ)^(2*n+1) = -1 := by rw [pow_succ,heven,mul_neg,mul_one]
  have hte := ((continuous_meridian p (s • u)).tendsto (criticalRadius η)).comp (ht.comp he)
  have hto := ((continuous_meridian p ((-s) • u)).tendsto (criticalRadius η)).comp (ht.comp ho)
  rw [critical_meridian hp hu hpu hη] at hte hto
  change Tendsto (fun n : ℕ => (step p η)^[2*n] (meridian p u r)) atTop
      (𝓝 (criticalHeight η • p + (s * √(1-criticalHeight η^2)) • u)) ∧
    Tendsto (fun n : ℕ => (step p η)^[2*n+1] (meridian p u r)) atTop
      (𝓝 (criticalHeight η • p - (s * √(1-criticalHeight η^2)) • u))
  constructor
  · refine hte.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hk : k ≤ 2*n := by omega
    have h := tail_meridian hp hu hpu h₁ k (2*n-k) hr
    rw [Nat.add_sub_of_le hk] at h
    rw [hsign _ hk,heven,one_mul] at h
    exact h.symm
  · rw [sub_eq_add_neg, ← neg_smul, ← neg_mul]
    refine hto.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hk : k ≤ 2*n+1 := by omega
    have h := tail_meridian hp hu hpu h₁ k (2*n+1-k) hr
    rw [Nat.add_sub_of_le hk] at h
    rw [hsign _ hk,hodd,neg_one_mul] at h
    exact h.symm


/-- A supercritical unit orbit starting away from the north pole either reaches
the south pole at its indexed arrival time, or enters the reversing band at
its indexed entry time and converges by parity to the critical meridian pair. -/
theorem supercritical_basin {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) {η : ℝ} (hη : 2 < η) :
    (∃ k : ℕ, radius p x = arrivalRadius η k ∧
      (step p η)^[k] x = -p ∧ ∀ n < k, (step p η)^[n] x ≠ -p) ∨
    (∃ (k : ℕ) (u : E), ‖u‖ = 1 ∧ ⟪p, u⟫_ℝ = 0 ∧
      x = meridian p u (radius p x) ∧
      radius p x ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1)) ∧
      (∀ n < k, reversalRadius η < radius p ((step p η)^[n] x)) ∧
      (∀ n, radius p ((step p η)^[k+n] x) ∈ Ioo 0 (reversalRadius η)) ∧
      Tendsto (fun n : ℕ => radius p ((step p η)^[n] x)) atTop (𝓝 (criticalRadius η)) ∧
      let c := criticalHeight η
      let w := ((-1 : ℝ)^k * √(1-c^2)) • u
      Tendsto (fun n : ℕ => (step p η)^[2*n] x) atTop (𝓝 (c • p + w)) ∧
        Tendsto (fun n : ℕ => (step p η)^[2*n+1] x) atTop (𝓝 (c • p - w))) := by
  have h₁ : 1 < η := by linarith
  have he : 0 ≤ η := by linarith
  have hr : radius p x ∈ Ico 0 π := ⟨radius_bounds.1,(radius_lt_pi_iff hp hx).mpr hn⟩
  rcases arrivalRadius_cover h₁ hr with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact Or.inl ⟨k,hk,(first_south_iff hp hx hn h₁ k).mpr hk⟩
  · have hs : x ≠ -p := by
      intro h
      have hz := (radius_eq_zero_iff hp hx).mpr h
      linarith [hk.1, (arrivalRadius_data h₁).1 k |>.1]
    obtain ⟨u,hu,hpu,_,_,hmer⟩ := exists_meridian hp hx hn hs
    have he' := first_inner_entry h₁ k hk
    refine Or.inr ⟨k,u,hu,hpu,hmer,hk,?_,?_,?_,?_⟩
    · simpa only [radius_iterate hp hx he] using he'.1
    · simpa only [radius_iterate hp hx he] using he'.2
    · simpa only [radius_iterate hp hx he] using tail_radial_limit hp hu hpu hη k hk
    · have h := tendsto_two_cycle hp hu hpu hη k hk
      exact ⟨h.1.congr (fun n => congrArg ((step p η)^[2*n]) hmer.symm),
        h.2.congr (fun n => congrArg ((step p η)^[2*n+1]) hmer.symm)⟩


end

end D5.S3.Geometry.Riemannian.SphericalHeightBasin
