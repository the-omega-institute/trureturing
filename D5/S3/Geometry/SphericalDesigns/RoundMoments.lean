/- GID: D5/S3/Geometry/SphericalDesigns/RoundMoments
   generality: G
   mirror-B: D5/B/S3/Geometry/SphericalDesigns/RoundMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Orthogonal invariance and the first four directional moments of normalized round measure. -/

import D5.S3.Geometry.SphericalDesigns.PolynomialMoments
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace D5.S3.Geometry.SphericalDesigns.RoundMoments

open PolynomialMoments MeasureTheory
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Restrict an ambient linear isometry equivalence to the unit sphere. -/
def sphereEquiv (e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    UnitSphere ι ≃ᵐ UnitSphere ι :=
  (e.toContinuousLinearEquiv.toHomeomorph.subtype (fun x ↦ by
    simp only [Metric.mem_sphere, dist_zero_right]
    change ‖x‖ = 1 ↔ ‖e x‖ = 1
    rw [e.norm_map])).toMeasurableEquiv

@[simp] private theorem coe_sphereEquiv_apply
    (e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (x : UnitSphere ι) :
    ((sphereEquiv e x : UnitSphere ι) : EuclideanSpace ℝ ι) = e x :=
  rfl

/-- Normalized round measure is invariant under every ambient linear isometry equivalence. -/
theorem roundMeasure_measurePreserving
    (e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    MeasurePreserving (sphereEquiv e) (roundMeasure ι) (roundMeasure ι) := by
  let μ : Measure (EuclideanSpace ℝ ι) := volume
  have hsurface : Measure.map (sphereEquiv e) μ.toSphere = μ.toSphere := by
    ext s hs
    rw [Measure.map_apply (sphereEquiv e).measurable hs,
      μ.toSphere_apply' ((sphereEquiv e).measurable hs), μ.toSphere_apply' hs]
    congr 1
    have hcone :
        Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ((sphereEquiv e) ⁻¹' s)) =
          e ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      constructor
      · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
        change e (r • (y : EuclideanSpace ℝ ι)) ∈
          Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)
        exact ⟨r, hr, _, ⟨sphereEquiv e y, hy, rfl⟩, (e.map_smul r _).symm⟩
      · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hx⟩
        let z := (sphereEquiv e).symm y
        have hz : sphereEquiv e z = y := (sphereEquiv e).apply_symm_apply y
        refine ⟨r, hr, _, ⟨z, ?_, rfl⟩, e.injective ?_⟩
        · simpa only [Set.mem_preimage, hz] using hy
        rw [e.map_smul, ← coe_sphereEquiv_apply, hz]
        exact hx
    rw [hcone]
    exact e.measurePreserving.measure_preimage_equiv
      (f := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv) _
  refine ⟨(sphereEquiv e).measurable, ?_⟩
  change Measure.map (sphereEquiv e) ((μ.toSphere Set.univ)⁻¹ • μ.toSphere) =
    (μ.toSphere Set.univ)⁻¹ • μ.toSphere
  rw [Measure.map_smul (hf := (sphereEquiv e).measurable.aemeasurable), hsurface]

/-- Directional moment of degree `k` for the normalized round measure. -/
private def roundMoment (u : EuclideanSpace ℝ ι) (k : ℕ) : ℝ :=
  ∫ x : UnitSphere ι, (inner ℝ u (x : EuclideanSpace ℝ ι)) ^ k ∂roundMeasure ι

private theorem roundMoment_isometry (e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) (k : ℕ) : roundMoment (e u) k = roundMoment u k := by
  simpa only [roundMoment, coe_sphereEquiv_apply, e.inner_map_map] using
    ((roundMeasure_measurePreserving e).integral_comp'
      (fun x : UnitSphere ι ↦ (inner ℝ (e u) (x : EuclideanSpace ℝ ι)) ^ k)).symm

private theorem roundMoment_eq_of_norm_eq {u v : EuclideanSpace ℝ ι}
    (h : ‖u‖ = ‖v‖) (k : ℕ) : roundMoment u k = roundMoment v k := by
  have hr := Submodule.reflection_sub h
  simpa only [hr] using
    (roundMoment_isometry (Submodule.reflection (ℝ ∙ (u - v))ᗮ) u k).symm

private theorem roundMoment_smul (a : ℝ) (u : EuclideanSpace ℝ ι) (k : ℕ) :
    roundMoment (a • u) k = a ^ k * roundMoment u k := by
  simp only [roundMoment, real_inner_smul_left, mul_pow, integral_const_mul]

private theorem roundMoment_eq_norm_pow_mul (u v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) (k : ℕ) :
    roundMoment u k = ‖u‖ ^ k * roundMoment v k := by
  rw [← roundMoment_smul]
  apply roundMoment_eq_of_norm_eq
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg u), hv, mul_one]

private theorem roundMoment_odd (u : EuclideanSpace ℝ ι) {k : ℕ} (hk : Odd k) :
    roundMoment u k = 0 := by
  have h := roundMoment_eq_of_norm_eq (norm_neg u) k
  rw [← neg_one_smul ℝ u, roundMoment_smul, hk.neg_one_pow, neg_one_mul] at h
  linarith

private theorem continuous_coord (i : ι) :
    Continuous (fun x : UnitSphere ι ↦ (x : EuclideanSpace ℝ ι) i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (i := i)).continuous.comp continuous_subtype_val

private theorem sphere_sum_coord_sq (x : UnitSphere ι) :
    ∑ i, ((x : EuclideanSpace ℝ ι) i) ^ 2 = 1 := by
  have hx : ‖(x : EuclideanSpace ℝ ι)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]

section Coordinates

variable [DecidableEq ι]

private abbrev coordVector (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i 1

@[simp] private theorem norm_coordVector (i : ι) : ‖coordVector i‖ = 1 := by
  simp [coordVector, PiLp.norm_single]

@[simp] private theorem inner_coordVector (i : ι) (x : EuclideanSpace ℝ ι) :
    inner ℝ (coordVector i) x = x i := by
  simp [coordVector, EuclideanSpace.inner_single_left]

private theorem roundMoment_coord (i : ι) (k : ℕ) :
    roundMoment (coordVector i) k =
      ∫ x : UnitSphere ι, ((x : EuclideanSpace ℝ ι) i) ^ k ∂roundMeasure ι := by
  simp only [roundMoment, inner_coordVector]

variable [Nonempty ι]

omit [DecidableEq ι] in
private theorem integrable_round_of_continuous {f : UnitSphere ι → ℝ} (hf : Continuous f) :
    Integrable f (roundMeasure ι) := by
  let : IsProbabilityMeasure (roundMeasure ι) := roundMeasure_isProbabilityMeasure
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [DecidableEq ι] in
private theorem roundMoment_two (u : EuclideanSpace ℝ ι) :
    roundMoment u 2 = ‖u‖ ^ 2 / (Fintype.card ι : ℝ) := by
  classical
  let : IsProbabilityMeasure (roundMeasure ι) := roundMeasure_isProbabilityMeasure
  let a : ι := Classical.choice inferInstance
  let c := roundMoment (coordVector a) 2
  have hc (i : ι) :
      (∫ x : UnitSphere ι, ((x : EuclideanSpace ℝ ι) i) ^ 2 ∂roundMeasure ι) = c := by
    rw [← roundMoment_coord]
    exact roundMoment_eq_of_norm_eq (by simp) _
  have hsum : 1 = (Fintype.card ι : ℝ) * c := calc
    1 = ∫ _x : UnitSphere ι, (1 : ℝ) ∂roundMeasure ι := by simp
    _ = ∫ x : UnitSphere ι, (∑ i, ((x : EuclideanSpace ℝ ι) i) ^ 2) ∂roundMeasure ι := by
      simp only [sphere_sum_coord_sq]
    _ = ∑ i, (∫ x : UnitSphere ι, ((x : EuclideanSpace ℝ ι) i) ^ 2 ∂roundMeasure ι) :=
      integral_finsetSum _ (fun i _ ↦ integrable_round_of_continuous ((continuous_coord i).pow 2))
    _ = (Fintype.card ι : ℝ) * c := by simp [hc]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc' : c = 1 / (Fintype.card ι : ℝ) :=
    (eq_div_iff hd).2 (by rw [mul_comm, ← hsum])
  rw [roundMoment_eq_norm_pow_mul u (coordVector a) (norm_coordVector a)]
  change ‖u‖ ^ 2 * c = _
  rw [hc', ← mul_div_assoc, mul_one]

private theorem integrate_coord_sq_mul_sq (a i j : ι) (hij : i ≠ j) :
    (∫ x : UnitSphere ι, ((x : EuclideanSpace ℝ ι) i) ^ 2 *
      ((x : EuclideanSpace ℝ ι) j) ^ 2 ∂roundMeasure ι) =
      roundMoment (coordVector a) 4 / 3 := by
  let c := roundMoment (coordVector a) 4
  have hpure (k : ι) : roundMoment (coordVector k) 4 = c :=
    roundMoment_eq_of_norm_eq (by simp) _
  have horth : inner ℝ (coordVector i) (coordVector j) = 0 := by
    simp [coordVector, Ne.symm hij]
  have hplus : ‖coordVector i + coordVector j‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, horth]
    norm_num
  have hminus : ‖coordVector i - coordVector j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, horth]
    norm_num
  have hplusMom :
      (∫ x : UnitSphere ι, ((x : EuclideanSpace ℝ ι) i + (x : EuclideanSpace ℝ ι) j) ^ 4
        ∂roundMeasure ι) = 4 * c := by
    calc
      _ = roundMoment (coordVector i + coordVector j) 4 := by
        simp only [roundMoment, inner_add_left, inner_coordVector]
      _ = 4 * c := by
        rw [roundMoment_eq_norm_pow_mul _ (coordVector a) (norm_coordVector a),
          show (4 : ℕ) = 2 * 2 by decide, pow_mul, hplus]
        norm_num [c]
  have hminusMom :
      (∫ x : UnitSphere ι, ((x : EuclideanSpace ℝ ι) i - (x : EuclideanSpace ℝ ι) j) ^ 4
        ∂roundMeasure ι) = 4 * c := by
    calc
      _ = roundMoment (coordVector i - coordVector j) 4 := by
        simp only [roundMoment, inner_sub_left, inner_coordVector]
      _ = 4 * c := by
        rw [roundMoment_eq_norm_pow_mul _ (coordVector a) (norm_coordVector a),
          show (4 : ℕ) = 2 * 2 by decide, pow_mul, hminus]
        norm_num [c]
  let f (x : UnitSphere ι) := (x : EuclideanSpace ℝ ι) i
  let g (x : UnitSphere ι) := (x : EuclideanSpace ℝ ι) j
  have hf : Continuous f := continuous_coord i
  have hg : Continuous g := continuous_coord j
  have hpoly (x : UnitSphere ι) :
      (f x + g x) ^ 4 + (f x - g x) ^ 4 =
        (2 * f x ^ 4 + 2 * g x ^ 4) + 12 * (f x ^ 2 * g x ^ 2) := by
    ring
  have h := congrArg (fun q : UnitSphere ι → ℝ ↦ ∫ x, q x ∂roundMeasure ι) (funext hpoly)
  change (∫ x, ((f x + g x) ^ 4 + (f x - g x) ^ 4) ∂roundMeasure ι) =
    (∫ x, ((2 * f x ^ 4 + 2 * g x ^ 4) + 12 * (f x ^ 2 * g x ^ 2)) ∂roundMeasure ι) at h
  have hplusInt : Integrable (fun x ↦ (f x + g x) ^ 4) (roundMeasure ι) :=
    integrable_round_of_continuous ((hf.add hg).pow 4)
  have hminusInt : Integrable (fun x ↦ (f x - g x) ^ 4) (roundMeasure ι) :=
    integrable_round_of_continuous ((hf.sub hg).pow 4)
  have hf4 : Integrable (fun x ↦ 2 * f x ^ 4) (roundMeasure ι) :=
    integrable_round_of_continuous (continuous_const.mul (hf.pow 4))
  have hg4 : Integrable (fun x ↦ 2 * g x ^ 4) (roundMeasure ι) :=
    integrable_round_of_continuous (continuous_const.mul (hg.pow 4))
  have hmix : Integrable (fun x ↦ 12 * (f x ^ 2 * g x ^ 2)) (roundMeasure ι) :=
    integrable_round_of_continuous (continuous_const.mul ((hf.pow 2).mul (hg.pow 2)))
  have hfg4 : Integrable (fun x ↦ 2 * f x ^ 4 + 2 * g x ^ 4) (roundMeasure ι) :=
    hf4.add hg4
  rw [integral_add hplusInt hminusInt, integral_add hfg4 hmix,
    integral_add hf4 hg4, integral_const_mul, integral_const_mul, integral_const_mul] at h
  dsimp only [f, g] at h
  rw [hplusMom, hminusMom, ← roundMoment_coord, ← roundMoment_coord, hpure, hpure] at h
  change _ = c / 3
  linarith only [h]

omit [DecidableEq ι] in
private theorem roundMoment_four (u : EuclideanSpace ℝ ι) :
    roundMoment u 4 = 3 * ‖u‖ ^ 4 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 2)) := by
  classical
  let a : ι := Classical.choice inferInstance
  let c := roundMoment (coordVector a) 4
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hint (i j : ι) :
      (∫ x : UnitSphere ι, ((x : EuclideanSpace ℝ ι) i) ^ 2 *
        ((x : EuclideanSpace ℝ ι) j) ^ 2 ∂roundMeasure ι) =
        c / 3 + (if j = i then 2 * c / 3 else 0) := by
    by_cases h : j = i
    · subst j
      simp only [ite_true]
      have hpow (x : UnitSphere ι) : ((x : EuclideanSpace ℝ ι) i) ^ 2 *
          ((x : EuclideanSpace ℝ ι) i) ^ 2 = ((x : EuclideanSpace ℝ ι) i) ^ 4 := by ring
      simp only [hpow, ← roundMoment_coord]
      have hi : roundMoment (coordVector i) 4 = c :=
        roundMoment_eq_of_norm_eq (by simp) _
      rw [hi]
      ring
    · rw [integrate_coord_sq_mul_sq a i j (Ne.symm h), ite_eq_right h, add_zero]
  have hsum (i : ι) :
      (∫ x : UnitSphere ι, ((x : EuclideanSpace ℝ ι) i) ^ 2 ∂roundMeasure ι) =
        (d + 2) * c / 3 := calc
    _ = ∫ x : UnitSphere ι, (∑ j, ((x : EuclideanSpace ℝ ι) i) ^ 2 *
        ((x : EuclideanSpace ℝ ι) j) ^ 2) ∂roundMeasure ι := by
      simp only [← Finset.mul_sum, sphere_sum_coord_sq, mul_one]
    _ = ∑ j, (∫ x : UnitSphere ι, ((x : EuclideanSpace ℝ ι) i) ^ 2 *
        ((x : EuclideanSpace ℝ ι) j) ^ 2 ∂roundMeasure ι) :=
      integral_finsetSum _ (fun j _ ↦ integrable_round_of_continuous
        (((continuous_coord i).pow 2).mul ((continuous_coord j).pow 2)))
    _ = (d + 2) * c / 3 := by
      simp only [hint, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, show (Fintype.card ι : ℝ) = d from rfl]
      ring
  have hc : c = 3 / (d * (d + 2)) := by
    have ha := hsum a
    rw [← roundMoment_coord, roundMoment_two, norm_coordVector, one_pow] at ha
    change 1 / d = (d + 2) * c / 3 at ha
    field_simp at ha ⊢
    nlinarith only [ha]
  rw [roundMoment_eq_norm_pow_mul u (coordVector a) (norm_coordVector a)]
  change ‖u‖ ^ 4 * c = 3 * ‖u‖ ^ 4 / (d * (d + 2))
  rw [hc, ← mul_div_assoc, mul_comm (‖u‖ ^ 4)]

end Coordinates

/-- The first four directional moments of normalized round measure in positive dimension. -/
theorem round_directional_moments_four [Nonempty ι] (u : EuclideanSpace ℝ ι) :
    (∫ x : UnitSphere ι, ⟪u, (x : EuclideanSpace ℝ ι)⟫ ∂roundMeasure ι) = 0 ∧
    (∫ x : UnitSphere ι, ⟪u, (x : EuclideanSpace ℝ ι)⟫ ^ 2 ∂roundMeasure ι) =
      ‖u‖ ^ 2 / (Fintype.card ι : ℝ) ∧
    (∫ x : UnitSphere ι, ⟪u, (x : EuclideanSpace ℝ ι)⟫ ^ 3 ∂roundMeasure ι) = 0 ∧
    (∫ x : UnitSphere ι, ⟪u, (x : EuclideanSpace ℝ ι)⟫ ^ 4 ∂roundMeasure ι) =
      3 * ‖u‖ ^ 4 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 2)) := by
  refine ⟨?_, roundMoment_two u, roundMoment_odd u (by decide), roundMoment_four u⟩
  simpa only [roundMoment, pow_one] using roundMoment_odd u (k := 1) (by decide)

end

end D5.S3.Geometry.SphericalDesigns.RoundMoments
