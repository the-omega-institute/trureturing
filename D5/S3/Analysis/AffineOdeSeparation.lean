/- GID: D5/S3/Analysis/AffineOdeSeparation
   generality: G
   mirror-B: D5/B/S3/Analysis/AffineOdeSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Vandermonde]
   utility: none
   digest: Weighted decay and a Vandermonde induction separate an affine differential pencil. -/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Separation of finite families in an affine differential pencil on an open half-ray. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped BigOperators Topology Matrix

namespace D5.S3.Analysis.AffineOdeSeparation

private theorem derivative_zero_on_ray {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a t : ℝ} (ht : t ∈ Ioi a) {f : ℝ → F} {z : F}
    (hf : HasDerivAt f z t) (hz : EqOn f 0 (Ioi a)) : z = 0 := by
  have he : f =ᶠ[𝓝 t] 0 :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun _ hs => hz hs
  simpa using (hf.congr_of_eventuallyEq he.symm).deriv.symm

/-- If a finite sum of solutions with distinct parameters is zero on a half-ray, then each
solution is zero there. All weighted solutions must decay, and both common scalar factors
must be nonzero on the ray. -/
theorem separate {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    (a : ℝ) (parameter : Fin n → 𝕜) (hinj : Function.Injective parameter)
    (B p : ℝ → 𝕜) (hB : ∀ t ∈ Ioi a, B t ≠ 0) (hp : ∀ t ∈ Ioi a, p t ≠ 0)
    (coef : Fin (r + 1) → ℝ → 𝕜)
    (jet : Fin n → Fin (r + 1) → ℝ → 𝕜) (weightedDeriv : Fin n → ℝ → 𝕜)
    (hjet : ∀ i (j : Fin r) t, t ∈ Ioi a →
      HasDerivAt (jet i j.castSucc) (jet i j.succ t) t)
    (hweighted : ∀ i t, t ∈ Ioi a →
      HasDerivAt (fun t => B t * jet i 0 t) (weightedDeriv i t) t)
    (hode : ∀ i t, t ∈ Ioi a →
      (∑ j, coef j t * jet i j t) + parameter i * p t * weightedDeriv i t = 0)
    (hdecay : ∀ i, Tendsto (fun t => B t * jet i 0 t) atTop (𝓝 0))
    (hvanish : ∀ t ∈ Ioi a, ∑ i, jet i 0 t = 0) :
    ∀ i t, t ∈ Ioi a → jet i 0 t = 0 := by
  let moment (m : ℕ) (j : Fin (r + 1)) (t : ℝ) := ∑ i, parameter i ^ m * jet i j t
  -- A vanishing moment annihilates the common differential expression.
  have hmoment (m : ℕ) : EqOn (moment m 0) 0 (Ioi a) := by
    induction m with
    | zero =>
        intro t ht
        simpa only [moment, pow_zero, one_mul, Pi.zero_apply] using hvanish t ht
    | succ m ih =>
        have hj (j : Fin (r + 1)) : EqOn (moment m j) 0 (Ioi a) := by
          induction j using Fin.induction with
          | zero => exact ih
          | succ j hj =>
              intro t ht
              apply derivative_zero_on_ray ht _ hj
              exact HasDerivAt.fun_sum fun i _ => (hjet i j t ht).const_mul _
        have hd (t : ℝ) (ht : t ∈ Ioi a) :
            HasDerivAt (fun s => B s * moment (m + 1) 0 s) 0 t := by
          have hcoef : (∑ j, coef j t * moment m j t) = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hj j ht, Pi.zero_apply, mul_zero]
          have hparam : p t * (∑ i, parameter i ^ (m + 1) * weightedDeriv i t) =
              ∑ i, parameter i ^ m * (parameter i * p t * weightedDeriv i t) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [pow_succ]
            ring
          have hcommon : (∑ j, coef j t * moment m j t) =
              ∑ i, parameter i ^ m * (∑ j, coef j t * jet i j t) := by
            simp only [moment, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
          have hs : (∑ i, parameter i ^ m *
              ((∑ j, coef j t * jet i j t) + parameter i * p t * weightedDeriv i t)) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hode i t ht, mul_zero]
          simp only [mul_add, Finset.sum_add_distrib, ← hparam, ← hcommon,
            hcoef, zero_add] at hs
          have hz : p t * (∑ i, parameter i ^ (m + 1) * weightedDeriv i t) = 0 := hs
          have hzero := (mul_eq_zero.mp hz).resolve_left (hp t ht)
          rw [← hzero]
          have hh := HasDerivAt.fun_sum (u := Finset.univ)
            fun i _ => (hweighted i t ht).const_mul (parameter i ^ (m + 1))
          convert hh using 1
          funext s
          simp only [moment, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        -- Decay fixes the constant of the next weighted moment.
        have hlim : Tendsto (fun s => B s * moment (m + 1) 0 s) atTop (𝓝 0) := by
          simp only [moment, Finset.mul_sum]
          have hl (i : Fin n) :
              Tendsto (fun t => parameter i ^ (m + 1) * (B t * jet i 0 t)) atTop (𝓝 0) := by
            have hconst : Tendsto (fun _ : ℝ => parameter i ^ (m + 1)) atTop
                (𝓝 (parameter i ^ (m + 1))) := tendsto_const_nhds
            simpa using hconst.mul (hdecay i)
          convert tendsto_finsetSum Finset.univ (fun i _ => hl i) using 1
          · funext t
            exact Finset.sum_congr rfl fun _ _ => by ring
          · simp
        intro t ht
        have hc : (fun s => B s * moment (m + 1) 0 s) =ᶠ[atTop]
            fun _ => B t * moment (m + 1) 0 t :=
          (eventually_gt_atTop a).mono fun s hs =>
            isOpen_Ioi.is_const_of_deriv_eq_zero
              ((convex_Ioi a).isPreconnected)
              (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
              (fun z hz => (hd z hz).deriv) hs ht
        simpa using (mul_eq_zero.mp (tendsto_nhds_unique hc.tendsto hlim)).resolve_left (hB t ht)
  intro i t ht
  -- The first n parameter moments are the rows of the transposed Vandermonde system.
  let A := (Matrix.vandermonde parameter).transpose
  have hA : A.det ≠ 0 := by
    rw [show A = (Matrix.vandermonde parameter).transpose from rfl, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hvec : A *ᵥ (fun i => jet i 0 t) = A *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    funext m
    simpa [A, Matrix.mulVec, dotProduct, moment, Matrix.vandermonde] using hmoment (m : ℕ) ht
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero hA hvec) i

end D5.S3.Analysis.AffineOdeSeparation
