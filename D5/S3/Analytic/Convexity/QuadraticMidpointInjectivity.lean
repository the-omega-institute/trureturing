/- GID: D5/S3/Analytic/Convexity/QuadraticMidpointInjectivity
   generality: G
   mirror-B: D5/B/S3/Analytic/Convexity/QuadraticMidpointInjectivity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quadratic injectivity on open convex sets and at finite-dimensional points. -/

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.MetricSpace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

namespace D5.S3.Analytic.Convexity.QuadraticMidpointInjectivity

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A vector-valued quadratic with its affine terms. -/
def quad (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (c : F) (x : E) : F :=
  B x x + A x + c

private noncomputable def slope (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (x : E) : E →L[ℝ] F :=
  B x + B.flip x + A

private theorem slope_apply (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (x v : E) :
    slope B A x v = B x v + B v x + A v := rfl

private theorem fderiv_eq (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (c : F) (x : E) :
    fderiv ℝ (quad B A c) x = slope B A x := by
  have h := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  have he : B.precompR E x (ContinuousLinearMap.id ℝ E) +
      B.precompL E (ContinuousLinearMap.id ℝ E) x = B x + B.flip x := by
    ext v
    rfl
  simp only [id_eq] at h
  rw [he] at h
  exact ((h.add A.hasFDerivAt).add_const c).fderiv

private theorem secant (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (c : F) (u v : E) :
    quad B A c u - quad B A c v =
      slope B A (midpoint ℝ u v) (u - v) := by
  simp only [quad, slope_apply, midpoint, AffineMap.lineMap_apply_module', invOf_eq_inv,
    ContinuousLinearMap.map_sub, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    sub_apply, add_apply, smul_apply]
  module

private theorem center_forces_inj (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (c : F)
    {x : E} {U : Set E} (hU : U ∈ 𝓝 x) (hQ : InjOn (quad B A c) U) :
    Function.Injective (slope B A x) := by
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  by_contra hne
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hU
  have vn : 0 < ‖v‖ := norm_pos_iff.mpr hne
  let t : ℝ := r / (2 * ‖v‖)
  let z : E := t • v
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) vn)
  have nz : z ≠ 0 := smul_ne_zero ht.ne' hne
  have small : ‖z‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * ‖v‖)]
    nlinarith [mul_pos hr vn]
  have hp : x + z ∈ U := hb (by simpa [Metric.mem_ball, dist_eq_norm] using small)
  have hm : x - z ∈ U := hb (by simpa [Metric.mem_ball, dist_eq_norm] using small)
  have mid : midpoint ℝ (x + z) (x - z) = x := by
    simp only [midpoint, AffineMap.lineMap_apply_module', invOf_eq_inv]
    module
  have step : (x + z) - (x - z) = (2 : ℝ) • z := by module
  have hs := secant B A c (x + z) (x - z)
  rw [mid, step, map_smul, map_smul, hv, smul_zero, smul_zero] at hs
  have same := hQ hp hm (sub_eq_zero.mp hs)
  exact nz (by have eq : (2 : ℝ) • z = 0 := by rw [← step, same, sub_self]
               exact (smul_eq_zero.mp eq).resolve_left (by norm_num))

/-- On an open convex set, a quadratic is injective precisely when every derivative is injective. -/
theorem open_convex_injective_iff (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (c : F)
    (U : Set E) (ho : IsOpen U) (hc : Convex ℝ U) :
    InjOn (quad B A c) U ↔ ∀ x ∈ U, Function.Injective (fderiv ℝ (quad B A c) x) := by
  constructor
  · intro h x hx
    rw [fderiv_eq]
    exact center_forces_inj B A c (ho.mem_nhds hx) h
  · intro h u hu v hv huv
    have hmid := h (midpoint ℝ u v) (hc.midpoint_mem hu hv)
    rw [fderiv_eq] at hmid
    apply sub_eq_zero.mp
    apply (injective_iff_map_eq_zero _).mp hmid
    rw [← secant B A c u v, huv, sub_self]

/-- At a point of a finite-dimensional domain, a quadratic is injective on some neighborhood
precisely when its derivative at that point is injective. -/
theorem locally_injective_iff [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (c : F) (x : E) :
    (∃ U ∈ 𝓝 x, InjOn (quad B A c) U) ↔
      Function.Injective (fderiv ℝ (quad B A c) x) := by
  constructor
  · rintro ⟨U, hU, hi⟩
    rw [fderiv_eq]
    exact center_forces_inj B A c hU hi
  · intro h
    rw [fderiv_eq] at h
    have hd : Continuous (slope B A) :=
      (B.continuous.add B.flip.continuous).add continuous_const
    let V := {z : E | Function.Injective (slope B A z)}
    have hv : IsOpen V := ContinuousLinearMap.isOpen_injective.preimage hd
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (show x ∈ V from h))
    refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
    apply (open_convex_injective_iff B A c _ Metric.isOpen_ball (convex_ball x r)).2
    intro z hz
    rw [fderiv_eq]
    exact hsub hz

end D5.S3.Analytic.Convexity.QuadraticMidpointInjectivity
