/- GID: D5/S3/Analysis/DeletedRowReadout
   generality: G
   mirror-B: none(waiver:covered-by-deleted-row-readout-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A deleted-row residual determines an eigenvector observation. -/

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import OmegaBuild.Commands

/-!
Omega original.

Transfer of a deleted-row residual to an eigenvector observation.
-/

compile_only_with_mathlib

namespace Omega.Analysis.DeletedRowReadout

open Filter Asymptotics ContinuousLinearMap InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An exact observation identity from the residual at a fixed trial vector. The operator
`A` is shifted by the reference energy, and `R` is a left inverse of
`A + rankOne ℂ u u`. -/
theorem readout_mul_overlap
    {A R : E →L[ℂ] E} {u v e : E} {a : ℝ} {p : ℂ}
    (hA : A.toLinearMap.IsSymmetric) (hu : ‖u‖ = 1)
    (he : inner ℂ e v = 0) (hAu : A u = (a : ℂ) • u)
    (hAv : A v = p • e)
    (hR : Function.LeftInverse R (A + rankOne ℂ u u)) :
    inner ℂ u v * inner ℂ e u =
      -p * inner ℂ e (R (e - rankOne ℂ u u e)) := by
  have huu : inner ℂ u u = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hshift : (a : ℂ) * inner ℂ u v = p * inner ℂ u e := by
    have h := hA u v
    change inner ℂ (A u) v = inner ℂ u (A v) at h
    rw [hAu, hAv, inner_smul_left, inner_smul_right] at h
    simpa only [Complex.star_def, Complex.conj_ofReal] using h
  have hP : rankOne ℂ u u (v - inner ℂ u v • u) = 0 := by
    simp only [rankOne_apply, inner_sub_right, inner_smul_right, huu, mul_one, sub_self,
      zero_smul]
  have hres :
      (A + rankOne ℂ u u) (v - inner ℂ u v • u) =
        p • (e - rankOne ℂ u u e) := by
    rw [add_apply, hP, add_zero, map_sub, map_smul, hAu, hAv,
      smul_sub, rankOne_apply, smul_smul, smul_smul, mul_comm (inner ℂ u v), hshift]
  have hvec : v - inner ℂ u v • u = p • R (e - rankOne ℂ u u e) := by
    have h := congrArg R hres
    calc
      _ = R ((A + rankOne ℂ u u) (v - inner ℂ u v • u)) := (hR _).symm
      _ = _ := h.trans (map_smul R _ _)
  have h := congrArg (inner ℂ e) hvec
  simp only [inner_sub_right, inner_smul_right, he, zero_sub] at h
  linear_combination -h

private theorem hasFDerivAt_mul_of_eq_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}
    {b p : X → ℂ} {D : X →L[ℝ] ℂ}
    (hb : ContinuousAt b z) (hp : HasFDerivAt p D z) (hpz : p z = 0) :
    HasFDerivAt (fun x => b x * p x) (b z • D) z := by
  have hsmall : (fun x => b x - b z) =o[𝓝 z] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (by
      simpa only [sub_self] using hb.tendsto.sub (tendsto_const_nhds (x := b z)))
  have hbig : p =O[𝓝 z] (fun x => x - z) := by
    simpa [hpz] using hp.isBigO_sub
  have herror : (fun x => (b x - b z) * p x) =o[𝓝 z] (fun x => x - z) := by
    simpa only [smul_eq_mul, one_smul] using hsmall.smul_isBigO hbig
  have hlinear : (fun x => b z * (p x - D (x - z))) =o[𝓝 z] (fun x => x - z) := by
    simpa only [hpz, sub_zero] using hp.isLittleO.const_mul_left (b z)
  apply HasFDerivAt.of_isLittleO
  refine (herror.add hlinear).congr_left fun x => ?_
  simp only [hpz, mul_zero, sub_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- At a blind point where the eigenvector equals the trial vector, continuity of the
normalization and inverse suffices to differentiate the observed coefficient. -/
theorem hasFDerivAt_readout
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}
    {A R : X → E →L[ℂ] E} {u : X → E} {v e : E}
    {a : X → ℝ} {p : X → ℂ} {D : X →L[ℝ] ℂ}
    (hA : ∀ᶠ x in 𝓝 z, (A x).toLinearMap.IsSymmetric)
    (hu : ∀ᶠ x in 𝓝 z, ‖u x‖ = 1) (he : inner ℂ e v = 0)
    (hAu : ∀ᶠ x in 𝓝 z, A x (u x) = (a x : ℂ) • u x)
    (hAv : ∀ᶠ x in 𝓝 z, A x v = p x • e)
    (hR : ∀ᶠ x in 𝓝 z, Function.LeftInverse (R x) (A x + rankOne ℂ (u x) (u x)))
    (huz : u z = v) (hne : e ≠ 0) (hcu : ContinuousAt u z) (hcR : ContinuousAt R z)
    (hp : HasFDerivAt p D z) :
    HasFDerivAt (fun x => inner ℂ e (u x)) (-inner ℂ e (R z e) • D) z := by
  let c (x : X) := inner ℂ (u x) v
  let g (x : X) := inner ℂ e (R x (e - rankOne ℂ (u x) (u x) e))
  have huv : inner ℂ v e = 0 := by
    rw [← inner_conj_symm, he, map_zero]
  have hcz : c z = 1 := by
    have hv : ‖v‖ = 1 := huz ▸ hu.self_of_nhds
    simp [c, huz, inner_self_eq_norm_sq_to_K, hv]
  have hgz : g z = inner ℂ e (R z e) := by simp [g, huz, huv, rankOne_apply]
  have hpz : p z = 0 := by
    have h1 := hAu.self_of_nhds
    have h2 := hAv.self_of_nhds
    rw [huz, h2] at h1
    have h := congrArg (inner ℂ e) h1
    have hee : inner ℂ e e ≠ 0 := inner_self_ne_zero.mpr hne
    simp only [inner_smul_right, he, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hee
  have hcc : ContinuousAt c z := hcu.inner continuousAt_const
  have hcg : ContinuousAt g z := by
    have hproj : ContinuousAt (fun x => e - inner ℂ (u x) e • u x) z :=
      continuousAt_const.sub ((hcu.inner continuousAt_const).smul hcu)
    simpa only [g, rankOne_apply] using continuousAt_const.inner (hcR.clm_apply hproj)
  have hcn : c z ≠ 0 := by rw [hcz]; exact one_ne_zero
  have hb : ContinuousAt (fun x => -(g x / c x)) z := (hcg.div hcc hcn).neg
  have hmult := hasFDerivAt_mul_of_eq_zero hb hp hpz
  rw [hcz, div_one, hgz] at hmult
  apply hmult.congr_of_eventuallyEq
  filter_upwards [hA, hu, hAu, hAv, hR, hcc.eventually_ne hcn] with x hxA hxu hxAu hxAv hxR hxcn
  have h := readout_mul_overlap hxA hxu he hxAu hxAv hxR
  change c x * inner ℂ e (u x) = -p x * g x at h
  have hdiv : inner ℂ e (u x) = (-p x * g x) / c x :=
    (eq_div_iff hxcn).2 (by simpa only [mul_comm (inner ℂ e (u x))] using h)
  rw [hdiv]
  ring

/-- At a blind point with a positive shifted operator, the boundary Green coefficient
is positive. With the parameter plane represented by ℂ, the absolute real determinant
of the observation derivative is its square times the residual determinant. -/
theorem hasFDerivAt_readout_with_positive_det_factor
    {z : ℂ} {A R : ℂ → E →L[ℂ] E} {u : ℂ → E} {v e : E}
    {a : ℂ → ℝ} {p : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ}
    (hA : ∀ᶠ x in 𝓝 z, (A x).toLinearMap.IsSymmetric)
    (hu : ∀ᶠ x in 𝓝 z, ‖u x‖ = 1) (he : inner ℂ e v = 0)
    (hAu : ∀ᶠ x in 𝓝 z, A x (u x) = (a x : ℂ) • u x)
    (hAv : ∀ᶠ x in 𝓝 z, A x v = p x • e)
    (hR : ∀ᶠ x in 𝓝 z, Function.LeftInverse (R x) (A x + rankOne ℂ (u x) (u x)))
    (huz : u z = v) (hne : e ≠ 0) (hcu : ContinuousAt u z) (hcR : ContinuousAt R z)
    (hp : HasFDerivAt p D z)
    (hRright : Function.RightInverse (R z) (A z + rankOne ℂ (u z) (u z)))
    (hpos : ∀ w ≠ 0, 0 < (inner ℂ ((A z + rankOne ℂ (u z) (u z)) w) w).re) :
    let G := (inner ℂ e (R z e)).re
    0 < G ∧ inner ℂ e (R z e) = (G : ℂ) ∧
      HasFDerivAt (fun x => inner ℂ e (u x)) (-G • D) z ∧
      |LinearMap.det (fderiv ℝ (fun x => inner ℂ e (u x)) z).toLinearMap| =
        G ^ 2 * |LinearMap.det D.toLinearMap| := by
  let B := A z + rankOne ℂ (u z) (u z)
  let G := (inner ℂ e (R z e)).re
  have hright : B (R z e) = e := hRright e
  have hRe : R z e ≠ 0 := by
    intro h
    exact hne (by simpa [h] using hright.symm)
  have hG : 0 < G := by
    have h := hpos (R z e) hRe
    change 0 < (inner ℂ (B (R z e)) (R z e)).re at h
    rwa [hright] at h
  have hP : (rankOne ℂ (u z) (u z)).toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (rankOne ℂ (u z) (u z) x) y =
      inner ℂ x (rankOne ℂ (u z) (u z) y)
    rw [rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right, inner_conj_symm,
      mul_comm]
  have hB : B.toLinearMap.IsSymmetric := hA.self_of_nhds.add hP
  have hcast : inner ℂ e (R z e) = (G : ℂ) := by
    have h := (hB.coe_re_inner_apply_self (R z e)).symm
    change inner ℂ (B (R z e)) (R z e) =
      ((inner ℂ (B (R z e)) (R z e)).re : ℂ) at h
    simpa only [hright] using h
  have hf : HasFDerivAt (fun x => inner ℂ e (u x)) (-G • D) z := by
    have h := hasFDerivAt_readout hA hu he hAu hAv hR huz hne hcu hcR hp
    rw [hcast] at h
    convert h using 1
    ext x
    simp [Complex.real_smul]
  refine ⟨hG, hcast, hf, ?_⟩
  rw [hf.fderiv, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    Complex.finrank_real_complex, neg_sq, abs_mul, abs_of_nonneg (sq_nonneg G)]

end Omega.Analysis.DeletedRowReadout
