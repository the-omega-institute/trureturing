/- GID: D5/S3/Geometry/SphericalDesigns/ShiftedSphereDirection
   generality: G
   mirror-B: D5/B/S3/Geometry/SphericalDesigns/ShiftedSphereDirection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Constructions.HaarToSphere]
   utility: none
   digest: The shifted round direction law and its antipodal quadratic weight on the three-sphere. -/

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace Pointwise BigOperators
set_option autoImplicit false

noncomputable section
namespace D5.S3.Geometry.SphericalDesigns.ShiftedSphereDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

omit [InnerProductSpace ℝ E] in
private theorem norm_sphere (x : Sphere E) : ‖(x : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

private def normalize (x : E) (hx : x ≠ 0) : Sphere E :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩

omit [InnerProductSpace ℝ E] in
private theorem add_ne_zero {v : E} (hv : ‖v‖ < 1) (x : Sphere E) : (x : E) + v ≠ 0 := by
  intro h
  have hx : (x : E) = -v := eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm hx
  rw [norm_sphere, norm_neg] at hn
  linarith

/-- The direction obtained by shifting a unit vector by an interior displacement. -/
def shift (v : E) (hv : ‖v‖ < 1) (x : Sphere E) : Sphere E :=
  normalize ((x : E) + v) (add_ne_zero hv x)

private theorem normalize_smul (x : E) (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    normalize (r • x) (smul_ne_zero hr.ne' hx) = normalize x hx := by
  apply Subtype.ext
  change ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x
  rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
  congr 1
  field_simp [hr.ne', norm_ne_zero_iff.mpr hx]

private theorem norm_normalize (x : E) (hx : x ≠ 0) :
    ‖x‖ • (normalize x hx : E) = x := by
  change ‖x‖ • (‖x‖⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private theorem continuous_shift (v : E) (hv : ‖v‖ < 1) : Continuous (shift v hv) := by
  have hvect : Continuous (fun x : Sphere E => (x : E) + v) :=
    continuous_subtype_val.add continuous_const
  exact ((hvect.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (add_ne_zero hv x))).smul
    hvect).subtype_mk _

private def radialShift (v x : E) := x + ‖x‖ • v

private theorem radial_injective {v : E} (hv : ‖v‖ < 1) : Function.Injective (radialShift v) := by
  intro x y he
  have hvec : x - y = (‖y‖ - ‖x‖) • v := by
    unfold radialShift at he
    rw [sub_smul]
    calc
      x - y = (x + ‖x‖ • v) - (y + ‖x‖ • v) := by abel
      _ = ‖y‖ • v - ‖x‖ • v := by rw [he]; abel
  have h := calc
    ‖x - y‖ = |‖y‖ - ‖x‖| * ‖v‖ := by rw [hvec, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [abs_sub_comm] using abs_norm_sub_norm_le x y
  by_contra hxy
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  nlinarith

/-- The positive discriminant square root for the intersection of a ray with the shifted sphere. -/
def root (v : E) (y : Sphere E) : ℝ :=
  √(1 - ‖v‖ ^ 2 + ⟪v, (y : E)⟫ ^ 2)

/-- The positive radial distance to the translated sphere in direction y. -/
def radius (v : E) (y : Sphere E) : ℝ := root v y + ⟪v, (y : E)⟫

private theorem root_sq {v : E} (hv : ‖v‖ < 1) (y : Sphere E) :
    root v y ^ 2 = 1 - ‖v‖ ^ 2 + ⟪v, (y : E)⟫ ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [norm_nonneg v, sq_nonneg ⟪v, (y : E)⟫]

private theorem root_pos {v : E} (hv : ‖v‖ < 1) (y : Sphere E) : 0 < root v y := by
  apply Real.sqrt_pos.2
  nlinarith [norm_nonneg v, sq_nonneg ⟪v, (y : E)⟫]

private theorem radius_pos {v : E} (hv : ‖v‖ < 1) (y : Sphere E) :
    0 < radius v y := by
  have hs := root_sq hv y
  have h := root_pos hv y
  unfold radius
  by_contra! hneg
  nlinarith [norm_nonneg v, mul_nonneg (show 0 ≤ - ⟪v, (y : E)⟫ - root v y by linarith)
    (show 0 ≤ - ⟪v, (y : E)⟫ + root v y by linarith)]

private theorem radius_equation {v : E} (hv : ‖v‖ < 1) (y : Sphere E) :
    radius v y ^ 2 - 2 * radius v y * ⟪v, (y : E)⟫ + ‖v‖ ^ 2 = 1 := by
  unfold radius
  nlinarith only [root_sq hv y]

private theorem norm_ray_sub {v : E} (hv : ‖v‖ < 1) (y : Sphere E) :
    ‖radius v y • (y : E) - v‖ = 1 := by
  have hp := radius_pos hv y
  have hs := norm_sub_sq_real (radius v y • (y : E)) v
  rw [norm_smul, Real.norm_of_nonneg hp.le, norm_sphere, mul_one, real_inner_smul_left,
    show ⟪(y : E), v⟫ = ⟪v, (y : E)⟫ from real_inner_comm _ _] at hs
  have hq := radius_equation hv y
  nlinarith [norm_nonneg (radius v y • (y : E) - v)]

private theorem radius_shift {v : E} (hv : ‖v‖ < 1) (u : Sphere E) :
    radius v (shift v hv u) = ‖(u : E) + v‖ := by
  let y := shift v hv u
  let s := ‖(u : E) + v‖
  have hs : 0 < s := norm_pos_iff.mpr (add_ne_zero hv u)
  have hy : s • (y : E) = (u : E) + v :=
    norm_normalize ((u : E) + v) (add_ne_zero hv u)
  have hc : ‖s • (y : E) - v‖ = 1 := by rw [hy, add_sub_cancel_right, norm_sphere]
  have hq := norm_sub_sq_real (s • (y : E)) v
  rw [hc, norm_smul, Real.norm_of_nonneg hs.le, norm_sphere, mul_one, real_inner_smul_left,
    show ⟪(y : E), v⟫ = ⟪v, (y : E)⟫ from real_inner_comm _ _] at hq
  have hprod : (s - radius v y) * (s + root v y - ⟪v, (y : E)⟫) = 0 := by
    unfold radius
    nlinarith only [hq, root_sq hv y]
  have habs : |⟪v, (y : E)⟫| < root v y := by
    have hpos := root_pos hv y
    rw [abs_lt]
    constructor <;> by_contra! hc <;>
      nlinarith [root_sq hv y, norm_nonneg v,
        mul_nonneg (show 0 ≤ root v y from hpos.le)
          (show 0 ≤ root v y from hpos.le)]
  have hother : 0 < s + root v y - ⟪v, (y : E)⟫ := by linarith [(abs_lt.mp habs).2]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hother.ne')).symm

private theorem derivative_radial (v x : E) (hx : x ≠ 0) :
    HasFDerivAt (radialShift v)
      (ContinuousLinearMap.id ℝ E + ((‖x‖⁻¹) • innerSL ℝ x).smulRight v) x := by
  have hd : HasFDerivAt (fun y : E => ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)) using 1
    · ext y
      exact (Real.sqrt_sq (norm_nonneg y)).symm
    · ext y
      simp [Real.sqrt_sq (norm_nonneg x), div_eq_mul_inv]
      field_simp [norm_ne_zero_iff.mpr hx]
  exact (hasFDerivAt_id x).add (hd.smul_const v)

variable [FiniteDimensional ℝ E]

private theorem abs_det_radial {v x : E} (hv : ‖v‖ < 1) (hx : x ≠ 0) :
    |((ContinuousLinearMap.id ℝ E + ((‖x‖⁻¹) • innerSL ℝ x).smulRight v :
        E →L[ℝ] E) : E →ₗ[ℝ] E).det| =
      1 + ⟪v, (normalize x hx : E)⟫ := by
  change |(LinearMap.transvection (((‖x‖⁻¹) • innerSL ℝ x) : E →L[ℝ] ℝ).toLinearMap v).det| = _
  rw [LinearMap.transvection.det]
  have hs : ((‖x‖⁻¹) • innerSL ℝ x) v = ⟪v, (normalize x hx : E)⟫ := by
    change ‖x‖⁻¹ * ⟪x, v⟫ = ⟪v, ‖x‖⁻¹ • x⟫
    rw [real_inner_smul_right, real_inner_comm x v]
  change |1 + ((‖x‖⁻¹) • innerSL ℝ x) v| = _
  rw [hs, abs_of_pos]
  have h := abs_real_inner_le_norm v (normalize x hx : E)
  rw [norm_sphere, mul_one] at h
  linarith [(abs_le.mp h).1]

section Polar

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private abbrev Punctured (E : Type*) [Zero E] := ({0}ᶜ : Set E)

omit [Nontrivial E] in
private theorem punctured_measurable : MeasurableSet (Punctured E : Set E) :=
  (measurableSet_singleton 0).compl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem polar_direction (x : Punctured E) :
    (homeomorphUnitSphereProd E x).1 = normalize x.1 (mem_compl_singleton_iff.mp x.2) := by
  apply Subtype.ext
  rw [homeomorphUnitSphereProd_apply_fst_coe]
  rfl

private def directionValue (f : Sphere E → ℝ≥0∞) : E → ℝ≥0∞ :=
  Function.extend (Subtype.val : Punctured E → E)
    (fun x => f (homeomorphUnitSphereProd E x).1) (fun _ => 0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem directionValue_apply (f : Sphere E → ℝ≥0∞) {x : E} (hx : x ≠ 0) :
    directionValue f x = f (normalize x hx) := by
  have hs : x ∈ Punctured E := by simpa using hx
  change Function.extend (Subtype.val : Punctured E → E) _ _ (⟨x, hs⟩ : Punctured E).1 = _
  rw [Function.Injective.extend_apply Subtype.val_injective, polar_direction]

private def raySet (R : Sphere E → ℝ) : Set E :=
  Subtype.val '' {x : Punctured E | ‖x.1‖ < R (homeomorphUnitSphereProd E x).1}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem mem_raySet_ne {R : Sphere E → ℝ} {x : E} (hx : x ∈ raySet R) : x ≠ 0 := by
  obtain ⟨y, _, rfl⟩ := hx
  exact mem_compl_singleton_iff.mp y.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem mem_raySet {R : Sphere E → ℝ} {x : E} (hx : x ≠ 0) :
    x ∈ raySet R ↔ ‖x‖ < R (normalize x hx) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (polar_direction y) ▸ hy
  · intro h
    let y : Punctured E := ⟨x, by simpa using hx⟩
    refine ⟨y, ?_, rfl⟩
    change ‖y.1‖ < R (homeomorphUnitSphereProd E y).1
    rw [polar_direction]
    exact h

omit [Nontrivial E] in
private theorem measurable_raySet {R : Sphere E → ℝ} (hR : Measurable R) :
    MeasurableSet (raySet R) :=
  (MeasurableEmbedding.subtype_coe punctured_measurable).measurableSet_image'
    (measurableSet_lt measurable_subtype_coe.norm
      (hR.comp (homeomorphUnitSphereProd E).continuous.measurable.fst))

private theorem radial_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : Sphere E → ℝ} (hR : Measurable R) (hRp : ∀ y, 0 < R y)
    {f : Sphere E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in raySet R, directionValue f x ∂μ) =
      ∫⁻ y, f y * ENNReal.ofReal ((R y) ^ Module.finrank ℝ E / Module.finrank ℝ E) ∂μ.toSphere := by
  let H := homeomorphUnitSphereProd E
  let B : Set (Sphere E × Ioi (0 : ℝ)) := {p | p.2.1 < R p.1}
  have hB : MeasurableSet B := measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
    (hR.comp measurable_fst)
  let F : Sphere E × Ioi (0 : ℝ) → ℝ≥0∞ := B.indicator (fun p => f p.1)
  have hF : Measurable F := (hf.comp measurable_fst).indicator hB
  let S : Set (Punctured E) := {x | ‖x.1‖ < R (H x).1}
  have hS : MeasurableSet S := measurableSet_lt measurable_subtype_coe.norm
    (hR.comp H.continuous.measurable.fst)
  rw [raySet, ← setLIntegral_subtype punctured_measurable S, ← lintegral_indicator hS]
  have hpre (x : Punctured E) : S.indicator (fun z : Punctured E => directionValue f z.1) x = F (H x) := by
    have he : x ∈ S ↔ H x ∈ B := by
      change ‖x.1‖ < R (H x).1 ↔ (H x).2.1 < R (H x).1
      rw [homeomorphUnitSphereProd_apply_snd_coe]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, show F (H x) = f (H x).1 from indicator_of_mem (he.mp hx) _,
        directionValue_apply f (mem_compl_singleton_iff.mp x.2), polar_direction]
    · rw [indicator_of_notMem hx, show F (H x) = 0 from indicator_of_notMem (mt he.mpr hx) _]
  simp_rw [hpre]
  rw [μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp hF,
    lintegral_prod _ hF.aemeasurable]
  congr 1
  funext y
  have he (r : Ioi (0 : ℝ)) :
      F (y, r) = (Iio (⟨R y, hRp y⟩ : Ioi (0 : ℝ))).indicator (fun _ => f y) r := rfl
  simp_rw [he]
  have hn := Nat.sub_add_cancel
    (Nat.succ_le_iff.mpr (Module.finrank_pos (R := ℝ) (M := E)))
  rw [lintegral_indicator_const measurableSet_Iio, Measure.volumeIoiPow_apply_Iio, hn]
  have hcast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = Module.finrank ℝ E := by
    exact_mod_cast hn
  rw [hcast]

end Polar

omit [FiniteDimensional ℝ E] in
private theorem radial_eq_smul (v : E) {x : E} (hx : x ≠ 0) :
    radialShift v x = ‖x‖ • ((normalize x hx : E) + v) := by
  rw [smul_add, norm_normalize]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem radial_ne_zero {v x : E} (hv : ‖v‖ < 1) (hx : x ≠ 0) :
    radialShift v x ≠ 0 := by
  rw [radial_eq_smul v hx]
  exact smul_ne_zero (norm_ne_zero_iff.mpr hx) (add_ne_zero hv _)

omit [FiniteDimensional ℝ E] in
private theorem normalize_radial {v x : E} (hv : ‖v‖ < 1) (hx : x ≠ 0) :
    normalize (radialShift v x) (radial_ne_zero hv hx) = shift v hv (normalize x hx) := by
  apply Subtype.ext
  change ‖radialShift v x‖⁻¹ • radialShift v x =
    (shift v hv (normalize x hx) : E)
  rw [radial_eq_smul v hx]
  exact congrArg Subtype.val (normalize_smul _ (add_ne_zero hv _) (norm_pos_iff.mpr hx))

section
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem image_raySet {v : E} (hv : ‖v‖ < 1) :
    radialShift v '' raySet (fun _ => 1) = raySet (radius v) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 := mem_raySet_ne hx
    have hx1 := (mem_raySet hx0).mp hx
    apply (mem_raySet (radial_ne_zero hv hx0)).mpr
    rw [normalize_radial hv hx0, radius_shift hv, radial_eq_smul v hx0, norm_smul,
      Real.norm_of_nonneg (norm_nonneg x)]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (add_ne_zero hv _)) hx1
  · intro hz
    have h0 := mem_raySet_ne hz
    let y := normalize z h0
    let u := radius v y • (y : E) - v
    let r := ‖z‖ / radius v y
    have hu : ‖u‖ = 1 := norm_ray_sub hv y
    have hr : 0 < r := div_pos (norm_pos_iff.mpr h0) (radius_pos hv y)
    have hru : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
    have hn : r • u ≠ 0 := norm_ne_zero_iff.mp (by rw [hru]; exact hr.ne')
    refine ⟨r • u, (mem_raySet hn).mpr ?_, ?_⟩
    · rw [hru]
      exact (div_lt_one (radius_pos hv y)).mpr ((mem_raySet h0).mp hz)
    · unfold radialShift
      rw [hru, ← smul_add]
      change r • (radius v y • (y : E) - v + v) = z
      rw [sub_add_cancel, smul_smul, div_mul_cancel₀ _ (radius_pos hv y).ne']
      exact norm_normalize z h0

end

omit [FiniteDimensional ℝ E] in
private theorem continuous_root (v : E) : Continuous (root v) := by
  unfold root
  fun_prop

omit [FiniteDimensional ℝ E] in
private theorem continuous_radius (v : E) : Continuous (radius v) :=
  (continuous_root v).add (by fun_prop)

omit [FiniteDimensional ℝ E] in
private theorem jacobian_shift {v : E} (hv : ‖v‖ < 1) (u : Sphere E) :
    1 + ⟪v, (u : E)⟫ = radius v (shift v hv u) * root v (shift v hv u) := by
  let y := shift v hv u
  have he : radius v y • (y : E) = (u : E) + v := by
    rw [radius_shift hv]
    exact norm_normalize ((u : E) + v) (add_ne_zero hv u)
  have hi := congrArg (fun z : E => ⟪v, z⟫) he
  rw [real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq] at hi
  change 1 + ⟪v, (u : E)⟫ = radius v y * root v y
  have hx : root v y = radius v y - ⟪v, (y : E)⟫ := by unfold radius; ring
  rw [hx]
  nlinarith only [hi, radius_equation hv y]

section Law

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The density relative to round measure after shifting and normalizing. -/
def directionDensity (v : E) (y : Sphere E) : ℝ :=
  radius v y ^ (Module.finrank ℝ E - 1) / root v y

omit [MeasurableSpace E] [BorelSpace E] in
private theorem density_eq_radius {v : E} (hv : ‖v‖ < 1) (y : Sphere E) :
    directionDensity v y = radius v y ^ Module.finrank ℝ E / (radius v y * root v y) := by
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  unfold directionDensity
  conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  field_simp [(radius_pos hv y).ne', (root_pos hv y).ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem continuous_density (v : E) (hv : ‖v‖ < 1) :
    Continuous (directionDensity v) :=
  ((continuous_radius v).pow _).div (continuous_root v) (fun y => (root_pos hv y).ne')

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem density_pos {v : E} (hv : ‖v‖ < 1) (y : Sphere E) :
    0 < directionDensity v y := div_pos (pow_pos (radius_pos hv y) _) (root_pos hv y)

private theorem polar_change (μ : Measure E) [μ.IsAddHaarMeasure]
    (v : E) (hv : ‖v‖ < 1) {g : Sphere E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u, g (shift v hv u) * ENNReal.ofReal (1 + ⟪v, (u : E)⟫) ∂μ.toSphere) =
      ∫⁻ y, g y * ENNReal.ofReal (radius v y ^ Module.finrank ℝ E) ∂μ.toSphere := by
  let f : Sphere E → ℝ≥0∞ := fun u => g (shift v hv u) * ENNReal.ofReal (1 + ⟪v, (u : E)⟫)
  have hf : Measurable f := (hg.comp (continuous_shift v hv).measurable).mul
    ((continuous_const.add (show Continuous (fun u : Sphere E => ⟪v, (u : E)⟫) by fun_prop)).measurable.ennreal_ofReal)
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    (measurable_raySet (R := fun _ : Sphere E => 1) measurable_const)
    (fun x hx => (derivative_radial v x (mem_raySet_ne hx)).hasFDerivWithinAt)
    (radial_injective hv).injOn (directionValue g)
  rw [image_raySet hv] at hchange
  have he : (∫⁻ x in raySet (fun _ : Sphere E => 1), directionValue f x ∂μ) =
      ∫⁻ x in raySet (fun _ : Sphere E => 1),
        ENNReal.ofReal
          |((ContinuousLinearMap.id ℝ E + ((‖x‖⁻¹) • innerSL ℝ x).smulRight v :
              E →L[ℝ] E) : E →ₗ[ℝ] E).det| * directionValue g (radialShift v x) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurable_raySet (R := fun _ : Sphere E => 1) measurable_const)] with x hx
    have hx0 := mem_raySet_ne hx
    rw [directionValue_apply f hx0, abs_det_radial hv hx0,
      directionValue_apply g (radial_ne_zero hv hx0), normalize_radial hv hx0]
    exact mul_comm _ _
  rw [← he, radial_integral μ measurable_const (fun _ => zero_lt_one) hf,
    radial_integral μ (continuous_radius v).measurable (radius_pos hv) hg] at hchange
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / (Module.finrank ℝ E : ℝ))
  have hc : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hc)).ne'
  have hcT : c ≠ ∞ := ENNReal.ofReal_ne_top
  have heq (y : Sphere E) :
      ENNReal.ofReal (radius v y ^ Module.finrank ℝ E / (Module.finrank ℝ E : ℝ)) =
        ENNReal.ofReal (radius v y ^ Module.finrank ℝ E) * c := by
    unfold c
    rw [← ENNReal.ofReal_mul (pow_nonneg (radius_pos hv y).le _)]
    congr 1
    ring
  simp_rw [heq, ← mul_assoc, one_pow, ← show (ENNReal.ofReal (1 / (Module.finrank ℝ E : ℝ))) = c from rfl] at hchange
  rw [lintegral_mul_const' _ _ hcT, lintegral_mul_const' _ _ hcT] at hchange
  exact (ENNReal.mul_left_inj hc0 hcT).mp hchange.symm

private theorem sphere_lintegral_change (μ : Measure E) [μ.IsAddHaarMeasure]
    (v : E) (hv : ‖v‖ < 1) {f : Sphere E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f (shift v hv u) ∂μ.toSphere) =
      ∫⁻ y, f y * ENNReal.ofReal (directionDensity v y) ∂μ.toSphere := by
  let g : Sphere E → ℝ≥0∞ := fun y => f y *
    ENNReal.ofReal ((radius v y * root v y)⁻¹)
  have hpos (y : Sphere E) : 0 < radius v y * root v y :=
    mul_pos (radius_pos hv y) (root_pos hv y)
  have hg : Measurable g := hf.mul
    ((((continuous_radius v).mul (continuous_root v)).inv₀
      (fun y => (hpos y).ne')).measurable.ennreal_ofReal)
  have h := polar_change μ v hv hg
  have hl (u : Sphere E) :
      g (shift v hv u) * ENNReal.ofReal (1 + ⟪v, (u : E)⟫) = f (shift v hv u) := by
    rw [jacobian_shift hv]
    unfold g
    rw [mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hpos _).le),
      inv_mul_cancel₀ (hpos _).ne', ENNReal.ofReal_one, mul_one]
  have hr (y : Sphere E) :
      g y * ENNReal.ofReal (radius v y ^ Module.finrank ℝ E) =
        f y * ENNReal.ofReal (directionDensity v y) := by
    unfold g
    rw [mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hpos _).le), density_eq_radius hv]
    congr 2
    ring
  simpa only [hl, hr] using h

/-- The change of direction for the unnormalized Haar sphere measure. -/
private theorem map_shift_surface (μ : Measure E) [μ.IsAddHaarMeasure] (v : E) (hv : ‖v‖ < 1) :
    Measure.map (shift v hv) μ.toSphere =
      μ.toSphere.withDensity (fun y => ENNReal.ofReal (directionDensity v y)) := by
  ext s hs
  have hm := (continuous_shift v hv).measurable
  have h := sphere_lintegral_change μ v hv (f := s.indicator fun _ => 1)
    (measurable_const.indicator hs)
  rw [lintegral_indicator_const_comp hm hs, one_mul] at h
  rw [Measure.map_apply hm hs, withDensity_apply _ hs, h]
  rw [← lintegral_indicator hs]
  congr 1
  funext y
  by_cases hy : y ∈ s <;> simp [indicator, hy]

/-- The unit sphere's normalized round probability measure. -/
def roundMeasure : Measure (Sphere E) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

/-- Translation and radial projection give the stated density under normalized round measure. -/
theorem map_shift (v : E) (hv : ‖v‖ < 1) :
    Measure.map (shift v hv) (roundMeasure (E := E)) =
      (roundMeasure (E := E)).withDensity (fun y => ENNReal.ofReal (directionDensity v y)) := by
  unfold roundMeasure
  rw [Measure.map_smul _ (continuous_shift v hv).measurable.aemeasurable, map_shift_surface,
    withDensity_smul_measure]

end Law

section Four

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The antipodal measurable equivalence of the unit sphere. -/
def antipode : Sphere E ≃ᵐ Sphere E :=
  { toEquiv := {
      toFun := fun x => ⟨-(x : E), mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_sphere])⟩
      invFun := fun x => ⟨-(x : E), mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_sphere])⟩
      left_inv := fun x => Subtype.ext (neg_neg (x : E))
      right_inv := fun x => Subtype.ext (neg_neg (x : E)) }
    measurable_toFun := measurable_subtype_coe.neg.subtype_mk
    measurable_invFun := measurable_subtype_coe.neg.subtype_mk }

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem coe_antipode (u : Sphere E) : (antipode u : E) = -(u : E) := rfl

omit [Nontrivial E] in
private theorem round_antipode : MeasurePreserving (antipode (E := E)) roundMeasure roundMeasure := by
  let μ : Measure E := volume
  have hmap : Measure.map (antipode (E := E)) μ.toSphere = μ.toSphere := by
    ext s hs
    rw [Measure.map_apply antipode.measurable hs,
      μ.toSphere_apply' (antipode.measurable hs), μ.toSphere_apply' hs]
    have hcone :
        Ioo (0 : ℝ) 1 • (Subtype.val '' (antipode ⁻¹' s)) =
          (fun x : E => -x) ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      constructor
      · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨t, ht, _, ⟨antipode u, hu, rfl⟩, smul_neg t (u : E)⟩
      · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, htu⟩
        refine ⟨t, ht, _, ⟨antipode u, ?_, rfl⟩, ?_⟩
        · change antipode (antipode u) ∈ s
          have he : antipode (antipode u) = u := Subtype.ext (neg_neg (u : E))
          rwa [he]
        · change t • -(u : E) = x
          change t • (u : E) = -x at htu
          rw [smul_neg, htu, neg_neg]
    let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    rw [hcone]
    congr 1
    exact e.measurePreserving.measure_preimage_equiv
      (f := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv) _
  refine ⟨antipode.measurable, ?_⟩
  unfold roundMeasure
  rw [Measure.map_smul _ antipode.measurable.aemeasurable, hmap]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem average_density_four (hd : Module.finrank ℝ E = 4)
    {v : E} (hv : ‖v‖ < 1) (u : Sphere E) :
    (directionDensity v u + directionDensity v (antipode u)) / 2 =
      1 - ‖v‖ ^ 2 + 4 * ⟪v, (u : E)⟫ ^ 2 := by
  have hn : Module.finrank ℝ E - 1 = 3 := by simp [hd]
  have hr : root v (antipode u) = root v u := by
    unfold root
    rw [coe_antipode, inner_neg_right, neg_sq]
  have hi : ⟪v, (antipode u : E)⟫ = - ⟪v, (u : E)⟫ := by
    rw [coe_antipode, inner_neg_right]
  unfold directionDensity radius
  rw [hn, hr, hi]
  field_simp [(root_pos hv u).ne']
  nlinarith only [congrArg (fun a : ℝ => root v u * a) (root_sq hv u)]

omit [Nontrivial E] in
/-- For even integrable observables on the three-sphere, the shift law has a quadratic weight. -/
theorem integral_shift_even (hd : Module.finrank ℝ E = 4) (v : E) (hv : ‖v‖ < 1)
    {f : Sphere E → ℝ} (hf : Integrable f roundMeasure)
    (he : ∀ᵐ u ∂roundMeasure, f (antipode u) = f u) :
    (∫ u, f (shift v hv u) ∂roundMeasure) =
      ∫ u, (1 - ‖v‖ ^ 2 + 4 * ⟪v, (u : E)⟫ ^ 2) * f u ∂roundMeasure := by
  let : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hd]; decide)
  let μ := roundMeasure (E := E)
  let w := directionDensity v
  have hw : Continuous w := continuous_density v hv
  have hD : Measure.map (shift v hv) μ = μ.withDensity (fun y => ENNReal.ofReal (w y)) :=
    map_shift v hv
  have hmeas : AEStronglyMeasurable f (Measure.map (shift v hv) μ) := by
    rw [hD]
    exact hf.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hI : (∫ u, f (shift v hv u) ∂μ) = ∫ u, w u * f u ∂μ := by
    rw [← integral_map (continuous_shift v hv).measurable.aemeasurable hmeas, hD,
      integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      change (ENNReal.ofReal (w u)).toReal • f u = w u * f u
      rw [ENNReal.toReal_ofReal (density_pos hv u).le, smul_eq_mul]
  have hanti : MeasurePreserving antipode μ μ :=
    round_antipode
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hbound (u : Sphere E) : ‖w u‖ ≤ C := hC u (mem_univ u)
  have hL : Integrable (fun u => w u * f u) μ :=
    hf.bdd_mul hw.measurable.aestronglyMeasurable (ae_of_all _ hbound)
  have hR : Integrable (fun u => w (antipode u) * f u) μ :=
    hf.bdd_mul (hw.measurable.comp antipode.measurable).aestronglyMeasurable
      (ae_of_all _ fun u => hbound (antipode u))
  have hflip : (∫ u, w (antipode u) * f u ∂μ) = ∫ u, w u * f u ∂μ := by
    calc
      _ = ∫ u, (fun y => w y * f y) (antipode u) ∂μ := by
        apply integral_congr_ae
        filter_upwards [he] with u hu
        rw [hu]
      _ = _ := hanti.integral_comp' (fun y => w y * f y)
  change _ = ∫ u, _ ∂μ
  simp_rw [← average_density_four hd hv]
  change (∫ u, f (shift v hv u) ∂μ) =
    ∫ u, ((w u + w (antipode u)) / 2) * f u ∂μ
  rw [hI]
  have hsplit (u : Sphere E) :
      ((w u + w (antipode u)) / 2) * f u =
        (1 / 2 : ℝ) * (w u * f u + w (antipode u) * f u) := by ring
  simp_rw [hsplit]
  rw [integral_const_mul, integral_add hL hR, hflip]
  ring

end Four

end D5.S3.Geometry.SphericalDesigns.ShiftedSphereDirection
