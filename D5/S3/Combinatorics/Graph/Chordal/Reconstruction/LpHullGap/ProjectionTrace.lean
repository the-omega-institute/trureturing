/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionTrace
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite dual norming family gives a trace lower bound for projections. -/

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Positivity

/-! # Trace bounds from a finite family of dual functionals -/

namespace SimpleGraph.LpHullGap

open scoped BigOperators ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} [Fintype ι]

private theorem dual_coefficients (ξ : ι → StrongDual ℝ X) {c : ℝ} (hc : 0 < c)
    (hn : ∀ x, c * ‖x‖ ≤ ∑ i, ‖ξ i x‖) (φ : StrongDual ℝ X)
    (hφ : ‖φ‖ ≤ 1) :
    ∃ a : ι → ℝ, (∀ i, ‖a i‖ ≤ 1) ∧ ∀ x, c * φ x = ∑ i, ξ i x * a i := by
  classical
  let F : X →ₗ[ℝ] PiLp 1 (fun _ : ι => ℝ) :=
    (WithLp.linearEquiv 1 ℝ (ι → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun i => (ξ i).toLinearMap)
  have hF (x : X) : c * ‖x‖ ≤ ‖F x‖ := by
    rw [PiLp.norm_eq_of_L1]
    exact hn x
  have hFi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h := hF x
    rw [hx, norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hc) (norm_nonneg _))
  let e := LinearEquiv.ofInjective F hFi
  let L := (c • φ.toLinearMap).comp e.symm.toLinearMap
  have hL (y : LinearMap.range F) : ‖L y‖ ≤ 1 * ‖y‖ := by
    change ‖c * φ (e.symm y)‖ ≤ 1 * ‖y‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hc, one_mul]
    have h := φ.le_opNorm (e.symm y)
    have he : F (e.symm y) = (y : PiLp 1 (fun _ : ι => ℝ)) :=
      LinearEquiv.ofInjective_symm_apply F y
    calc
      c * ‖φ (e.symm y)‖ ≤ c * (‖φ‖ * ‖e.symm y‖) :=
        mul_le_mul_of_nonneg_left h hc.le
      _ ≤ c * ‖e.symm y‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_right hφ (norm_nonneg _)).trans_eq (one_mul _)
      _ ≤ ‖y‖ := by
        change c * ‖e.symm y‖ ≤ ‖(y : PiLp 1 (fun _ : ι => ℝ))‖
        simpa only [he] using hF (e.symm y)
  let Lc := L.mkContinuous 1 hL
  obtain ⟨G, hG, hGn⟩ := exists_extension_norm_eq (LinearMap.range F) Lc
  have hGn' : ‖G‖ ≤ 1 := hGn.le.trans (Lc.opNorm_le_bound zero_le_one hL)
  let unit (i : ι) : PiLp 1 (fun _ : ι => ℝ) := PiLp.single 1 i 1
  refine ⟨fun i => G (unit i), fun i => ?_, fun x => ?_⟩
  · have hu : ‖unit i‖ = 1 := by
      simp [unit, PiLp.norm_single]
    simpa only [hu, mul_one] using (G.le_opNorm (unit i)).trans
      (mul_le_mul_of_nonneg_right hGn' (norm_nonneg _))
  · have hsum : F x = ∑ i, ξ i x • unit i := by
      ext j
      simp [F, unit, PiLp.single, -PiLp.toLp_single, PiLp.toLp_apply, Pi.single_apply]
    calc
      c * φ x = G (F x) := by simpa [Lc, L, e] using (hG (e x)).symm
      _ = ∑ i, ξ i x * G (unit i) := by rw [hsum]; simp

/-- A finite family of contractive dual functionals whose summed evaluations
dominate `c` yields the trace bound `finrank * c ≤ card * ‖Q‖` for a left
inverse of the dual evaluation embedding. -/
theorem finite_dual_trace_bound [FiniteDimensional ℝ X] {J : Type*}
    (φ : J → StrongDual ℝ X) (hφ : ∀ j, ‖φ j‖ ≤ 1)
    (e : X →ₗ[ℝ] lp (fun _ : J => ℝ) ∞) (he : ∀ x j, e x j = φ j x)
    (Q : lp (fun _ : J => ℝ) ∞ →L[ℝ] X) (hQ : ∀ x, Q (e x) = x)
    (ξ : ι → StrongDual ℝ X) (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) (hn : ∀ x, c * ‖x‖ ≤ ∑ i, ‖ξ i x‖) :
    (Module.finrank ℝ X : ℝ) * c ≤ (Fintype.card ι : ℝ) * ‖Q‖ := by
  classical
  choose a ha ha' using fun j => dual_coefficients ξ hc hn (φ j) (hφ j)
  let v (i : ι) : lp (fun _ : J => ℝ) ∞ :=
    ⟨fun j => a j i, memℓp_infty ⟨1, by
      rintro _ ⟨j, rfl⟩
      exact ha j i⟩⟩
  have hv (i : ι) : ‖v i‖ ≤ 1 :=
    lp.norm_le_of_forall_le zero_le_one fun j => ha j i
  have hvsum (x : X) : c • e x = ∑ i, ξ i x • v i := by
    apply Subtype.ext
    funext j
    change (c • e x) j = (∑ i, ξ i x • v i) j
    rw [lp.coeFn_smul, lp.coeFn_sum, Finset.sum_apply]
    change c * e x j = ∑ i, ξ i x * a j i
    rw [he]
    exact ha' j x
  have hEnd : c • (LinearMap.id : X →ₗ[ℝ] X) =
      ∑ i, (ξ i).toLinearMap.smulRight (Q (v i)) := by
    ext x
    calc
      (c • (LinearMap.id : X →ₗ[ℝ] X)) x = Q (c • e x) := by simp [hQ]
      _ = (∑ i, (ξ i).toLinearMap.smulRight (Q (v i))) x := by
        rw [hvsum]
        simp
  have ht := congrArg (LinearMap.trace ℝ X) hEnd
  simp only [map_smul, LinearMap.trace_id, smul_eq_mul, map_sum,
    LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe] at ht
  calc
    (Module.finrank ℝ X : ℝ) * c = ∑ i, ξ i (Q (v i)) := (mul_comm _ _).trans ht
    _ ≤ ∑ _i : ι, ‖Q‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ξ i (Q (v i)) ≤ ‖ξ i (Q (v i))‖ := le_abs_self _
        _ ≤ ‖ξ i‖ * ‖Q (v i)‖ := (ξ i).le_opNorm _
        _ ≤ 1 * (‖Q‖ * 1) :=
          mul_le_mul (hξ i) (Q.le_opNorm_of_le (hv i)) (norm_nonneg _) zero_le_one
        _ = ‖Q‖ := by simp
    _ = (Fintype.card ι : ℝ) * ‖Q‖ := by simp

end SimpleGraph.LpHullGap
