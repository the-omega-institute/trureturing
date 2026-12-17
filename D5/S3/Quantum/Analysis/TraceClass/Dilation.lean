/- GID: D5/S3/Quantum/Analysis/TraceClass/Dilation
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/TraceClass/Dilation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The self-adjoint dilation of a trace-class operator has twice its trace norm. -/

import D5.S3.Quantum.Analysis.NullConeGravity.CCRAbsoluteValueHS
import D5.S3.Quantum.Analysis.TraceClass.FiniteBlocks
import D5.S3.Quantum.Analysis.TraceClass.IdealNorm
/-! Trace-class membership and trace norm for the self-adjoint dilation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Analysis.TraceClass.Dilation

open NullConeGravity.CCRAbsoluteValueHS
open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Taking the adjoint is trace-norm contractive by the polar factorization and the ideal bound. -/
private theorem traceNorm_star_le {Y : H →L[ℂ] H} (hY : IsTraceClass Y) :
    traceNorm (star Y) (isTraceClass_star hY) ≤ traceNorm Y hY := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  let A := CFC.abs Y
  have hpos : 0 ≤ A := CFC.abs_nonneg Y
  have hA : IsTraceClass A := by
    exact ⟨w, b, by
      simpa only [CFC.abs_of_nonneg A hpos] using summable_inner_abs_of_hilbertBasis hY b⟩
  have hnorm : traceNorm A hA = traceNorm Y hY := by
    simp only [traceNorm_eq_of_hilbertBasis hA b, traceNorm_eq_of_hilbertBasis hY b,
      CFC.abs_of_nonneg A hpos, A]
  let U := Polar.polarFactor Y
  have heq : 1 * A * star U = star Y := by
    rw [one_mul, ← Polar.polarFactor_mul_absOperator Y, star_mul]
    exact congrArg (· * star U) hpos.isSelfAdjoint.star_eq.symm
  have hAU : IsTraceClass (1 * A * star U) := isTraceClass_mul_mul hA
  have hU : ‖star U‖ ≤ 1 := by simpa only [norm_star] using Polar.polarFactor_opNorm_le Y
  rw [← traceNorm_transport heq hAU]
  calc
    _ ≤ ‖(1 : H →L[ℂ] H)‖ * traceNorm A hA * ‖star U‖ :=
      traceNorm_mul_mul_le hA hAU
    _ ≤ 1 * traceNorm A hA * 1 := by
      have h₁ : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
      have hn := traceNorm_nonneg A hA
      exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hn) hU (norm_nonneg _) (by simpa using hn)
    _ = traceNorm Y hY := by rw [one_mul, mul_one, hnorm]

/-- The adjoint preserves the trace norm. -/
theorem traceNorm_star_eq {Y : H →L[ℂ] H} (hY : IsTraceClass Y) :
    traceNorm (star Y) (isTraceClass_star hY) = traceNorm Y hY := by
  apply le_antisymm (traceNorm_star_le hY)
  simpa only [star_star] using traceNorm_star_le (isTraceClass_star hY)

/-- Taking the adjoint is a continuous real-linear map on trace-class operators. -/
def traceClassAdjoint : TraceClass H →L[ℝ] TraceClass H :=
  let L : TraceClass H →ₗ[ℝ] TraceClass H :=
    { toFun := fun T => TraceClass.ofOperator (star T.1) (isTraceClass_star T.2)
      map_add' := fun S T => Subtype.ext (star_add S.1 T.1)
      map_smul' := fun c T => Subtype.ext (by
        change star (c • T.1) = c • star T.1
        simp) }
  L.mkContinuous 1 (fun T => by
    rw [one_mul, TraceClass.norm_eq_traceNorm, TraceClass.norm_eq_traceNorm]
    exact (traceNorm_star_eq T.2).le)

/-- The trace-class adjoint preserves the norm on the trace-class carrier. -/
@[simp] theorem traceClassAdjoint_norm (T : TraceClass H) :
    ‖traceClassAdjoint T‖ = ‖T‖ :=
  traceNorm_star_eq T.2

/-- The self-adjoint dilation on the Hilbert sum of two copies of the space is trace class
and its trace norm counts both diagonal blocks of its absolute value. -/
theorem traceClass_dilation {Y : H →L[ℂ] H} (hY : IsTraceClass Y) :
    ∃ hD : IsTraceClass (dilation Y), traceNorm (dilation Y) hD = 2 * traceNorm Y hY := by
  classical
  have hYstar : IsTraceClass Y.adjoint := isTraceClass_star hY
  have hstarNorm : traceNorm Y.adjoint hYstar = traceNorm Y hY := traceNorm_star_eq hY
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  let v : w ⊕ w → WithLp 2 (H × H) :=
    Sum.elim (fun i => WithLp.toLp 2 (b i, 0)) (fun i => WithLp.toLp 2 (0, b i))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i <;> cases j <;>
      simp [v, WithLp.prod_inner_apply, orthonormal_iff_ite.mp b.orthonormal]
  have htotal : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h (i : w ⊕ w) := (Submodule.mem_orthogonal _ _).mp hx (v i)
      (Submodule.subset_span (Set.mem_range_self _))
    have hzero (y : H) (hy : ∀ i, ⟪b i, y⟫_ℂ = 0) : y = 0 := by
      apply b.repr.injective
      ext i
      simp [b.repr_apply_apply, hy]
    have hf : x.fst = 0 := hzero _ fun i => by
      simpa [v, WithLp.prod_inner_apply] using h (.inl i)
    have hs : x.snd = 0 := hzero _ fun i => by
      simpa [v, WithLp.prod_inner_apply] using h (.inr i)
    rw [Submodule.mem_bot]
    exact (WithLp.equiv 2 (H × H)).injective (Prod.ext hf hs)
  let c := HilbertBasis.mkOfOrthogonalEqBot hv htotal
  let d := TraceClassFiniteBlocks.setBasis c
  let e := Equiv.ofInjective c c.orthonormal.linearIndependent.injective
  have hde (i : w ⊕ w) : d (e i) = v i := by
    rw [TraceClassFiniteBlocks.setBasis_apply]
    exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv htotal) i
  let f (i : Set.range c) := (⟪d i, CFC.abs (dilation Y) (d i)⟫_ℂ).re
  have habs (x : WithLp 2 (H × H)) :
      CFC.abs (dilation Y) x = WithLp.toLp 2 (CFC.abs Y x.fst, CFC.abs Y.adjoint x.snd) :=
    opAbs_dilation_apply Y x
  have hleft : (f ∘ e) ∘ Sum.inl = fun i => (⟪b i, CFC.abs Y (b i)⟫_ℂ).re := by
    funext i
    simp [f, Function.comp_def, hde, habs, v, WithLp.prod_inner_apply]
  have hright : (f ∘ e) ∘ Sum.inr = fun i => (⟪b i, CFC.abs Y.adjoint (b i)⟫_ℂ).re := by
    funext i
    simp [f, Function.comp_def, hde, habs, v, WithLp.prod_inner_apply]
  have hsumLeft : HasSum ((f ∘ e) ∘ Sum.inl) (traceNorm Y hY) := by
    rw [hleft, traceNorm_eq_of_hilbertBasis hY b]
    exact (summable_inner_abs_of_hilbertBasis hY b).hasSum
  have hsumRight : HasSum ((f ∘ e) ∘ Sum.inr) (traceNorm Y.adjoint hYstar) := by
    rw [hright, traceNorm_eq_of_hilbertBasis hYstar b]
    exact (summable_inner_abs_of_hilbertBasis hYstar b).hasSum
  have hsum := e.hasSum_iff.mp (hsumLeft.sum hsumRight)
  have hD : IsTraceClass (dilation Y) := ⟨_, d, hsum.summable⟩
  refine ⟨hD, ?_⟩
  rw [traceNorm_eq_of_hilbertBasis hD d]
  change (∑' i, f i) = _
  rw [hsum.tsum_eq, hstarNorm, two_mul]

end D5.S3.Quantum.Analysis.TraceClass.Dilation
