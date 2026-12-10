/- GID: D5/S3/Geometry/Riemannian/SphericalHeightBasin
   generality: G
   mirror-B: D5/B/S3/Geometry/Riemannian/SphericalHeightBasin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv]
   digest: Meridian dynamics and forward basins of normalized spherical height descent. -/

import D5.S3.Geometry.Riemannian.SphericalHeightRetraction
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
theorem exists_meridian {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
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
theorem radius_step {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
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
theorem turning_gt_radius_iff {η r : ℝ} (hη : 1 < η) (hr : r ∈ Ioo 0 π) :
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
theorem radialStep_inner {η r : ℝ} (hη : 1 < η) (hr : r ∈ Ioo 0 (reversalRadius η)) :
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
theorem radial_tendsto_zero {η r : ℝ} (hη : 0 < η) (h₂ : η ≤ 2)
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


end

end D5.S3.Geometry.Riemannian.SphericalHeightBasin
